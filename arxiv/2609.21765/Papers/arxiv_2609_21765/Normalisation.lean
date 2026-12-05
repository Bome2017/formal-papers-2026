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

public import Papers.arxiv_2609_21765.LeftmostInnermost

/-!
# Confluence and Leftmost-Innermost Uniform Normalisation

Formalizes Lemma `lem:li-normalisation` of Takuma Imamura, *Bluebirds and mockingbirds cannot
produce a fixed-point combinator* (`arXiv:2609.21765`), proving confluence of weak reduction
and Church's uniform normalisation theorem for all combinator bases $\mathcal{B} \subseteq
\{B, C, I, M, W\}$, and concluding that $t \to_w^\ast N \iff t \to_{\mathrm{li}}^\ast N$ for
every normal form $N$.

## Main declarations

- `ParDev`: weighted parallel development relation witnessing simultaneous non-erasing redex
  contractions.
- `completeDev`: Takahashi complete development map on combinatory terms.
- `weakRed_isConfluent`, `weakRed_isChurchRosser`: confluence and Church–Rosser property of
  `WeakRed ℬ` for any basis $\mathcal{B} \subseteq \mathcal{C}$.
- `acc_of_reflTransGen_weakRed`, `hasNormalForm_imp_acc`: Church's uniform normalisation theorem
  (`HasNormalForm (WeakRed ℬ) t N → Acc (flip (WeakRed ℬ)) t`).
- `liSeq`, `liSeqOpt`: the deterministic leftmost-innermost reduction sequence starting from a
  term.
- `weakRed_reflTransGen_iff_leftmostInnermost`, `liSeqOpt_terminates_iff_exists_hasNormalForm`:
  formalization of `lem:li-normalisation` (`t →_w^* N ↔ t →_li^* N` and termination equivalence).

## Source correspondence

- `main.tex` (Section 1.2,
  lines 226--244):
  `weakRed_isConfluent`, `weakRed_reflTransGen_iff_leftmostInnermost`,
  `liSeqOpt_terminates_iff_exists_hasNormalForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe u v

section WeightedParallelDevelopment

/-- Weighted parallel development `ParDev ℬ k t s`, where `k` bounds the development weight
(with `0 < k` iff at least one redex is contracted). -/
inductive ParDev (ℬ : Set CombConst) {V : Type v} :
    ℕ → CombTerm ↥ℬ V → CombTerm ↥ℬ V → Prop
  /-- Constant identity. -/
  | const (c : ↥ℬ) : ParDev ℬ 0 (.const c) (.const c)
  /-- Variable identity. -/
  | var (x : V) : ParDev ℬ 0 (.var x) (.var x)
  /-- Parallel development inside both subterms of an application. -/
  | app {k₁ k₂ : ℕ} {u u' v v' : CombTerm ↥ℬ V} :
      ParDev ℬ k₁ u u' → ParDev ℬ k₂ v v' →
      ParDev ℬ (k₁ + k₂) (.app u v) (.app u' v')
  /-- Parallel contraction of a $B$-redex. -/
  | b (hB : CombConst.B ∈ ℬ) {k₁ k₂ k₃ : ℕ} {u u' v v' w w' : CombTerm ↥ℬ V} :
      ParDev ℬ k₁ u u' → ParDev ℬ k₂ v v' → ParDev ℬ k₃ w w' →
      ParDev ℬ (k₁ + k₂ + k₃ + 1)
        ((((CombTerm.const ⟨.B, hB⟩).app u).app v).app w) (u'.app (v'.app w'))
  /-- Parallel contraction of a $C$-redex. -/
  | c (hC : CombConst.C ∈ ℬ) {k₁ k₂ k₃ : ℕ} {u u' v v' w w' : CombTerm ↥ℬ V} :
      ParDev ℬ k₁ u u' → ParDev ℬ k₂ v v' → ParDev ℬ k₃ w w' →
      ParDev ℬ (k₁ + k₂ + k₃ + 1)
        ((((CombTerm.const ⟨.C, hC⟩).app u).app v).app w) ((u'.app w').app v')
  /-- Parallel contraction of an $I$-redex. -/
  | i (hI : CombConst.I ∈ ℬ) {k : ℕ} {u u' : CombTerm ↥ℬ V} :
      ParDev ℬ k u u' →
      ParDev ℬ (k + 1) ((CombTerm.const ⟨.I, hI⟩).app u) u'
  /-- Parallel contraction of an $M$-redex (argument weight doubled). -/
  | m (hM : CombConst.M ∈ ℬ) {k : ℕ} {u u' : CombTerm ↥ℬ V} :
      ParDev ℬ k u u' →
      ParDev ℬ (2 * k + 1) ((CombTerm.const ⟨.M, hM⟩).app u) (u'.app u')
  /-- Parallel contraction of a $W$-redex (second argument weight doubled). -/
  | w (hW : CombConst.W ∈ ℬ) {k₁ k₂ : ℕ} {u u' v v' : CombTerm ↥ℬ V} :
      ParDev ℬ k₁ u u' → ParDev ℬ k₂ v v' →
      ParDev ℬ (k₁ + 2 * k₂ + 1)
        (((CombTerm.const ⟨.W, hW⟩).app u).app v) ((u'.app v').app v')

namespace ParDev

/-- Zero-weight parallel development is reflexive on every term. -/
lemma refl {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    ParDev ℬ 0 t t := by
  induction t with
  | const c => exact .const c
  | var x => exact .var x
  | app u v ihu ihv => exact .app ihu ihv

private lemma reflTransGen_app {ℬ : Set CombConst} {V : Type v} {u u' v v' : CombTerm ↥ℬ V}
    (hu : Relation.ReflTransGen (WeakRed ℬ) u u')
    (hv : Relation.ReflTransGen (WeakRed ℬ) v v') :
    Relation.ReflTransGen (WeakRed ℬ) (.app u v) (.app u' v') :=
  (WeakRed.reflTransGen_appLeft hu).trans (WeakRed.reflTransGen_appRight hv)

/-- Parallel development implies multi-step weak reduction. -/
theorem to_reflTransGen_weakRed {ℬ : Set CombConst} {V : Type v}
    {k : ℕ} {u v : CombTerm ↥ℬ V} (h : ParDev ℬ k u v) :
    Relation.ReflTransGen (WeakRed ℬ) u v := by
  induction h with
  | const _ | var _ => exact .refl
  | app _ _ ih₁ ih₂ => exact reflTransGen_app ih₁ ih₂
  | @b hB _ _ _ u u' v v' w w' _ _ _ ih₁ ih₂ ih₃ =>
    have hpre := reflTransGen_app (reflTransGen_app
      (reflTransGen_app (u := CombTerm.const ⟨.B, hB⟩) .refl ih₁) ih₂) ih₃
    have hroot : WeakRed ℬ ((((CombTerm.const ⟨.B, hB⟩).app u').app v').app w')
        (u'.app (v'.app w')) := by
      simpa only [CombTerm.bconst_def] using WeakRed.b hB u' v' w'
    exact hpre.tail hroot
  | @c hC _ _ _ u u' v v' w w' _ _ _ ih₁ ih₂ ih₃ =>
    have hpre := reflTransGen_app (reflTransGen_app
      (reflTransGen_app (u := CombTerm.const ⟨.C, hC⟩) .refl ih₁) ih₂) ih₃
    have hroot : WeakRed ℬ ((((CombTerm.const ⟨.C, hC⟩).app u').app v').app w')
        ((u'.app w').app v') := by
      simpa only [CombTerm.bconst_def] using WeakRed.c hC u' v' w'
    exact hpre.tail hroot
  | @i hI _ u u' _ ih =>
    have hroot : WeakRed ℬ ((CombTerm.const ⟨.I, hI⟩).app u') u' := by
      simpa only [CombTerm.bconst_def] using WeakRed.i hI u'
    exact (WeakRed.reflTransGen_appRight ih).tail hroot
  | @m hM _ u u' _ ih =>
    have hroot : WeakRed ℬ ((CombTerm.const ⟨.M, hM⟩).app u') (u'.app u') := by
      simpa only [CombTerm.bconst_def] using WeakRed.m hM u'
    exact (WeakRed.reflTransGen_appRight ih).tail hroot
  | @w hW _ _ u u' v v' _ _ ih₁ ih₂ =>
    have hpre := reflTransGen_app
      (reflTransGen_app (u := CombTerm.const ⟨.W, hW⟩) .refl ih₁) ih₂
    have hroot : WeakRed ℬ (((CombTerm.const ⟨.W, hW⟩).app u').app v')
        ((u'.app v').app v') := by
      simpa only [CombTerm.bconst_def] using WeakRed.w hW u' v'
    exact hpre.tail hroot

private lemma transGen_appLeft {ℬ : Set CombConst} {V : Type v} {u u' v : CombTerm ↥ℬ V}
    (h : Relation.TransGen (WeakRed ℬ) u u') :
    Relation.TransGen (WeakRed ℬ) (.app u v) (.app u' v) :=
  h.lift (fun t ↦ CombTerm.app t v) fun _ _ hr ↦ WeakRed.appLeft hr

private lemma transGen_appRight {ℬ : Set CombConst} {V : Type v} {u v v' : CombTerm ↥ℬ V}
    (h : Relation.TransGen (WeakRed ℬ) v v') :
    Relation.TransGen (WeakRed ℬ) (.app u v) (.app u v') :=
  h.lift (fun t ↦ CombTerm.app u t) fun _ _ hr ↦ WeakRed.appRight hr

/-- Positive-weight parallel development gives at least one weak reduction step. -/
theorem to_transGen_weakRed {ℬ : Set CombConst} {V : Type v}
    {k : ℕ} {u v : CombTerm ↥ℬ V} (hk : 0 < k) (h : ParDev ℬ k u v) :
    Relation.TransGen (WeakRed ℬ) u v := by
  induction h with
  | const _ | var _ => omega
  | @app k₁ k₂ a a' b b' ha hb iha ihb =>
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · have hk₂ : 0 < k₂ := by omega
      exact Relation.TransGen.trans_right
        (WeakRed.reflTransGen_appLeft (v := b) ha.to_reflTransGen_weakRed)
        (transGen_appRight (u := a') (ihb hk₂))
    · exact Relation.TransGen.trans_left
        (transGen_appLeft (v := b) (iha hk₁))
        (WeakRed.reflTransGen_appRight (u := a') hb.to_reflTransGen_weakRed)
  | @b hB _ _ _ u u' v v' w w' du dv dw _ _ _ =>
    have hpre := reflTransGen_app (reflTransGen_app
      (reflTransGen_app (u := CombTerm.const ⟨.B, hB⟩) .refl
        du.to_reflTransGen_weakRed) dv.to_reflTransGen_weakRed) dw.to_reflTransGen_weakRed
    have hroot : WeakRed ℬ ((((CombTerm.const ⟨.B, hB⟩).app u').app v').app w')
        (u'.app (v'.app w')) := by
      simpa only [CombTerm.bconst_def] using WeakRed.b hB u' v' w'
    exact Relation.TransGen.tail' hpre hroot
  | @c hC _ _ _ u u' v v' w w' du dv dw _ _ _ =>
    have hpre := reflTransGen_app (reflTransGen_app
      (reflTransGen_app (u := CombTerm.const ⟨.C, hC⟩) .refl
        du.to_reflTransGen_weakRed) dv.to_reflTransGen_weakRed) dw.to_reflTransGen_weakRed
    have hroot : WeakRed ℬ ((((CombTerm.const ⟨.C, hC⟩).app u').app v').app w')
        ((u'.app w').app v') := by
      simpa only [CombTerm.bconst_def] using WeakRed.c hC u' v' w'
    exact Relation.TransGen.tail' hpre hroot
  | @i hI _ u u' du _ =>
    have hroot : WeakRed ℬ ((CombTerm.const ⟨.I, hI⟩).app u') u' := by
      simpa only [CombTerm.bconst_def] using WeakRed.i hI u'
    exact Relation.TransGen.tail'
      (WeakRed.reflTransGen_appRight (u := CombTerm.const ⟨.I, hI⟩) du.to_reflTransGen_weakRed)
      hroot
  | @m hM _ u u' du _ =>
    have hroot : WeakRed ℬ ((CombTerm.const ⟨.M, hM⟩).app u') (u'.app u') := by
      simpa only [CombTerm.bconst_def] using WeakRed.m hM u'
    exact Relation.TransGen.tail'
      (WeakRed.reflTransGen_appRight (u := CombTerm.const ⟨.M, hM⟩) du.to_reflTransGen_weakRed)
      hroot
  | @w hW _ _ u u' v v' du dv _ _ =>
    have hpre := reflTransGen_app
      (reflTransGen_app (u := CombTerm.const ⟨.W, hW⟩) .refl du.to_reflTransGen_weakRed)
      dv.to_reflTransGen_weakRed
    have hroot : WeakRed ℬ (((CombTerm.const ⟨.W, hW⟩).app u').app v')
        ((u'.app v').app v') := by
      simpa only [CombTerm.bconst_def] using WeakRed.w hW u' v'
    exact Relation.TransGen.tail' hpre hroot

end ParDev

/-- Every single weak reduction step is a positive-weight parallel development. -/
theorem weakRed_to_parDev {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (h : WeakRed ℬ u v) : ∃ k, 0 < k ∧ ParDev ℬ k u v := by
  induction h with
  | @root u₀ v₀ hc =>
    generalize hy : v₀.mapConst Subtype.val = y at hc
    cases u₀ with
    | const _ | var _ =>
      simp only [CombTerm.mapConst_const, CombTerm.mapConst_var] at hc
      cases hc
    | app a b =>
      cases a with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | I =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
          cases hc with | i =>
          have hv : v₀ = b := CombTerm.mapConst_injective Subtype.val_injective hy
          subst hv
          exact ⟨1, Nat.one_pos, ParDev.i hcB (ParDev.refl _)⟩
        | M =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
          cases hc with | m =>
          simp only [← CombTerm.mapConst_app] at hy
          have hv : v₀ = b.app b := CombTerm.mapConst_injective Subtype.val_injective hy
          subst hv
          exact ⟨1, Nat.one_pos, ParDev.m hcB (ParDev.refl _)⟩
        | B | C | W =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
          cases hc
      | var _ =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc
        cases hc
      | app a₁ a₂ =>
        cases a₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | W =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
            cases hc with | w =>
            simp only [← CombTerm.mapConst_app] at hy
            have hv : v₀ = (a₂.app b).app b :=
              CombTerm.mapConst_injective Subtype.val_injective hy
            subst hv
            exact ⟨1, Nat.one_pos, ParDev.w hcB (ParDev.refl _) (ParDev.refl _)⟩
          | B | C | I | M =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
            cases hc
        | var _ =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc
          cases hc
        | app a₁₁ a₁₂ =>
          cases a₁₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | B =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
              cases hc with | b =>
              simp only [← CombTerm.mapConst_app] at hy
              have hv : v₀ = a₁₂.app (a₂.app b) :=
                CombTerm.mapConst_injective Subtype.val_injective hy
              subst hv
              exact ⟨1, Nat.one_pos, ParDev.b hcB (ParDev.refl _) (ParDev.refl _) (ParDev.refl _)⟩
            | C =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
              cases hc with | c =>
              simp only [← CombTerm.mapConst_app] at hy
              have hv : v₀ = (a₁₂.app b).app a₂ :=
                CombTerm.mapConst_injective Subtype.val_injective hy
              subst hv
              exact ⟨1, Nat.one_pos, ParDev.c hcB (ParDev.refl _) (ParDev.refl _) (ParDev.refl _)⟩
            | I | M | W =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
              cases hc
          | var _ | app _ _ =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc
            cases hc
  | @appLeft u u' v _ ih =>
    rcases ih with ⟨k, hk, hd⟩
    exact ⟨k + 0, hk, ParDev.app hd (ParDev.refl v)⟩
  | @appRight u v v' _ ih =>
    rcases ih with ⟨k, hk, hd⟩
    exact ⟨0 + k, by omega, ParDev.app (ParDev.refl u) hd⟩

end WeightedParallelDevelopment

section Confluence

/-- Takahashi complete development map: contracts all redexes originally present in `t`. -/
def completeDev {ℬ : Set CombConst} {V : Type v} : CombTerm ↥ℬ V → CombTerm ↥ℬ V
  | .app (.app (.app (.const ⟨.B, _⟩) u) v) w =>
    (completeDev u).app ((completeDev v).app (completeDev w))
  | .app (.app (.app (.const ⟨.C, _⟩) u) v) w =>
    ((completeDev u).app (completeDev w)).app (completeDev v)
  | .app (.const ⟨.I, _⟩) u => completeDev u
  | .app (.const ⟨.M, _⟩) u => (completeDev u).app (completeDev u)
  | .app (.app (.const ⟨.W, _⟩) u) v =>
    ((completeDev u).app (completeDev v)).app (completeDev v)
  | .app u v => (completeDev u).app (completeDev v)
  | .const c => .const c
  | .var x => .var x

private lemma parDev_const_inv {ℬ : Set CombConst} {V : Type v} {k : ℕ} {c : ↥ℬ}
    {s : CombTerm ↥ℬ V} (h : ParDev ℬ k (.const c) s) : s = .const c := by
  cases h; rfl

private lemma parDev_app_const_inv {ℬ : Set CombConst} {V : Type v} {k : ℕ}
    {c : CombConst} (hc : c ∈ ℬ) (hcB : c ≠ .I ∧ c ≠ .M)
    {u s : CombTerm ↥ℬ V} (h : ParDev ℬ k ((CombTerm.const ⟨c, hc⟩).app u) s) :
    ∃ u' ku, ParDev ℬ ku u u' ∧ s = (CombTerm.const ⟨c, hc⟩).app u' := by
  cases h with
  | app ha hu =>
    have ha' := parDev_const_inv ha
    subst ha'
    exact ⟨_, _, hu, rfl⟩
  | i => exact False.elim (hcB.1 rfl)
  | m => exact False.elim (hcB.2 rfl)

private lemma parDev_app_app_const_inv {ℬ : Set CombConst} {V : Type v} {k : ℕ}
    {c : CombConst} (hc : c ∈ ℬ) (hcB : c = .B ∨ c = .C)
    {u v s : CombTerm ↥ℬ V} (h : ParDev ℬ k (((CombTerm.const ⟨c, hc⟩).app u).app v) s) :
    ∃ u' v' ku kv, ParDev ℬ ku u u' ∧ ParDev ℬ kv v v' ∧
      s = ((CombTerm.const ⟨c, hc⟩).app u').app v' := by
  cases h with
  | app ha hv =>
    have hne : c ≠ .I ∧ c ≠ .M := by
      rcases hcB with rfl | rfl <;> exact ⟨by decide, by decide⟩
    rcases parDev_app_const_inv hc hne ha with ⟨u', ku, hu, rfl⟩
    exact ⟨u', _, ku, _, hu, hv, rfl⟩
  | w => rcases hcB with h | h <;> cases h

/-- Takahashi triangle property: every parallel development of `t` further develops to
`completeDev t`. -/
theorem parDev_completeDev {ℬ : Set CombConst} {V : Type v} {k : ℕ} {t s : CombTerm ↥ℬ V}
    (h : ParDev ℬ k t s) : ∃ k', ParDev ℬ k' s (completeDev t) := by
  induction h with
  | const c => exact ⟨0, ParDev.refl (.const c)⟩
  | var x => exact ⟨0, ParDev.refl (.var x)⟩
  | @app k₁ k₂ a a' b b' ha hb iha ihb =>
    rcases iha with ⟨k₁', h₁⟩
    rcases ihb with ⟨k₂', h₂⟩
    cases a with
    | const c =>
      rcases c with ⟨c, hc⟩
      cases c with
      | I =>
        have ha' := parDev_const_inv ha; subst ha'
        exact ⟨_, ParDev.i hc h₂⟩
      | M =>
        have ha' := parDev_const_inv ha; subst ha'
        exact ⟨_, ParDev.m hc h₂⟩
      | B | C | W =>
        have ha' := parDev_const_inv ha; subst ha'
        exact ⟨_, ParDev.app (.const _) h₂⟩
    | var _ => exact ⟨_, ParDev.app h₁ h₂⟩
    | app a₁ a₂ =>
      cases a₁ with
      | const c =>
        rcases c with ⟨c, hc⟩
        cases c with
        | W =>
          rcases parDev_app_const_inv hc ⟨by decide, by decide⟩ ha with ⟨u', ku, hu, rfl⟩
          have hu' : ∃ k'', ParDev ℬ k'' u' (completeDev a₂) := by
            cases h₁ with
            | app hfl hfr => exact ⟨_, hfr⟩
          rcases hu' with ⟨ku', hku'⟩
          exact ⟨_, ParDev.w hc hku' h₂⟩
        | B | C | I | M =>
          exact ⟨_, ParDev.app h₁ h₂⟩
      | var _ => exact ⟨_, ParDev.app h₁ h₂⟩
      | app a₁₁ a₁₂ =>
        cases a₁₁ with
        | const c =>
          rcases c with ⟨c, hc⟩
          cases c with
          | B =>
            rcases parDev_app_app_const_inv hc (.inl rfl) ha with
              ⟨u', v', ku, kv, hu, hv, rfl⟩
            have h' : ∃ k₁'' k₂'', ParDev ℬ k₁'' u' (completeDev a₁₂) ∧
                ParDev ℬ k₂'' v' (completeDev a₂) := by
              cases h₁ with
              | app h₁₁ h₁₂ =>
                cases h₁₁ with
                | app _ h₁₁₂ => exact ⟨_, _, h₁₁₂, h₁₂⟩
            rcases h' with ⟨ku', kv', hku', hkv'⟩
            exact ⟨_, ParDev.b hc hku' hkv' h₂⟩
          | C =>
            rcases parDev_app_app_const_inv hc (.inr rfl) ha with
              ⟨u', v', ku, kv, hu, hv, rfl⟩
            have h' : ∃ k₁'' k₂'', ParDev ℬ k₁'' u' (completeDev a₁₂) ∧
                ParDev ℬ k₂'' v' (completeDev a₂) := by
              cases h₁ with
              | app h₁₁ h₁₂ =>
                cases h₁₁ with
                | app _ h₁₁₂ => exact ⟨_, _, h₁₁₂, h₁₂⟩
            rcases h' with ⟨ku', kv', hku', hkv'⟩
            exact ⟨_, ParDev.c hc hku' hkv' h₂⟩
          | I | M | W => exact ⟨_, ParDev.app h₁ h₂⟩
        | var _ | app _ _ => exact ⟨_, ParDev.app h₁ h₂⟩
  | b _ _ _ _ ihu ihv ihw =>
    rcases ihu with ⟨_, hu⟩
    rcases ihv with ⟨_, hv⟩
    rcases ihw with ⟨_, hw⟩
    exact ⟨_, ParDev.app hu (ParDev.app hv hw)⟩
  | c _ _ _ _ ihu ihv ihw =>
    rcases ihu with ⟨_, hu⟩
    rcases ihv with ⟨_, hv⟩
    rcases ihw with ⟨_, hw⟩
    exact ⟨_, ParDev.app (ParDev.app hu hw) hv⟩
  | i _ _ ihu => exact ihu
  | m _ _ ihu =>
    rcases ihu with ⟨_, hu⟩
    exact ⟨_, ParDev.app hu hu⟩
  | w _ _ _ ihu ihv =>
    rcases ihu with ⟨_, hu⟩
    rcases ihv with ⟨_, hv⟩
    exact ⟨_, ParDev.app (ParDev.app hu hv) hv⟩

/-- Unindexed parallel development relation for confluence proofs. -/
def ParDevRel (ℬ : Set CombConst) {V : Type v} (u v : CombTerm ↥ℬ V) : Prop :=
  ∃ k, ParDev ℬ k u v

private lemma parDevRel_diamond {ℬ : Set CombConst} {V : Type v} :
    ∀ a b c : CombTerm ↥ℬ V, ParDevRel ℬ a b → ParDevRel ℬ a c →
      ∃ d, Relation.ReflGen (ParDevRel ℬ) b d ∧ Relation.ReflTransGen (ParDevRel ℬ) c d := by
  rintro a b c ⟨kb, hb⟩ ⟨kc, hc⟩
  rcases parDev_completeDev hb with ⟨kb', hb'⟩
  rcases parDev_completeDev hc with ⟨kc', hc'⟩
  exact ⟨completeDev a, .single ⟨kb', hb'⟩, .single ⟨kc', hc'⟩⟩

private lemma reflTransGen_parDevRel_to_weakRed {ℬ : Set CombConst} {V : Type v}
    {a b : CombTerm ↥ℬ V} (h : Relation.ReflTransGen (ParDevRel ℬ) a b) :
    Relation.ReflTransGen (WeakRed ℬ) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, hp⟩
    exact ih.trans hp.to_reflTransGen_weakRed

/-- Weak reduction is confluent (`Relation.IsConfluent`) for every basis $\mathcal{B}$. -/
theorem weakRed_isConfluent (ℬ : Set CombConst) (V : Type v) :
    Relation.IsConfluent (WeakRed ℬ (V := V)) := by
  intro a b c hab hac
  have h1 : Relation.ReflTransGen (ParDevRel ℬ (V := V)) a b :=
    hab.lift id fun _ _ hr ↦ let ⟨k, _, h⟩ := weakRed_to_parDev hr; ⟨k, h⟩
  have h2 : Relation.ReflTransGen (ParDevRel ℬ (V := V)) a c :=
    hac.lift id fun _ _ hr ↦ let ⟨k, _, h⟩ := weakRed_to_parDev hr; ⟨k, h⟩
  rcases Relation.church_rosser parDevRel_diamond h1 h2 with ⟨d, hbd, hcd⟩
  exact ⟨d, reflTransGen_parDevRel_to_weakRed hbd, reflTransGen_parDevRel_to_weakRed hcd⟩

/-- Weak reduction satisfies the Church–Rosser property for every basis $\mathcal{B}$. -/
theorem weakRed_isChurchRosser (ℬ : Set CombConst) (V : Type v) :
    Relation.IsChurchRosser (WeakRed ℬ (V := V)) :=
  (weakRed_isConfluent ℬ V).isChurchRosser

/-- Normal forms are unique up to weak equivalence. -/
theorem eq_of_weakEq_of_isNormalForm {ℬ : Set CombConst} {V : Type v}
    {a b : CombTerm ↥ℬ V} (hab : WeakEq ℬ a b)
    (hna : Relation.IsNormalForm (WeakRed ℬ) a)
    (hnb : Relation.IsNormalForm (WeakRed ℬ) b) : a = b :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent
    (weakRed_isConfluent ℬ V) (weakEq_iff.mp hab) hna hnb

end Confluence

section UniformNormalisation

private lemma not_weakRed_const {ℬ : Set CombConst} {V : Type v} (c : ↥ℬ)
    {t : CombTerm ↥ℬ V} (h : WeakRed ℬ (.const c) t) : False :=
  isNormalForm_weakRed_const c t h

private lemma weakRed_app_const_inv {ℬ : Set CombConst} {V : Type v}
    {c : CombConst} (hc : c ∈ ℬ) (hcB : c ≠ .I ∧ c ≠ .M)
    {u t : CombTerm ↥ℬ V} (h : WeakRed ℬ ((CombTerm.const ⟨c, hc⟩).app u) t) :
    ∃ u', WeakRed ℬ u u' ∧ t = (CombTerm.const ⟨c, hc⟩).app u' := by
  cases h with
  | root hcon =>
    generalize hy : t.mapConst Subtype.val = y at hcon
    simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hcon
    cases hcon with
    | i => exact False.elim (hcB.1 rfl)
    | m => exact False.elim (hcB.2 rfl)
  | appLeft hl => exact False.elim (not_weakRed_const _ hl)
  | appRight hu => exact ⟨_, hu, rfl⟩

private lemma weakRed_app_app_const_inv {ℬ : Set CombConst} {V : Type v}
    {c : CombConst} (hc : c ∈ ℬ) (hcB : c = .B ∨ c = .C)
    {u v t : CombTerm ↥ℬ V} (h : WeakRed ℬ (((CombTerm.const ⟨c, hc⟩).app u).app v) t) :
    (∃ u', WeakRed ℬ u u' ∧ t = ((CombTerm.const ⟨c, hc⟩).app u').app v) ∨
      (∃ v', WeakRed ℬ v v' ∧ t = ((CombTerm.const ⟨c, hc⟩).app u).app v') := by
  have hne : c ≠ .I ∧ c ≠ .M := by
    rcases hcB with rfl | rfl <;> exact ⟨by decide, by decide⟩
  cases h with
  | root hcon =>
    generalize hy : t.mapConst Subtype.val = y at hcon
    simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hcon
    cases hcon with
    | w => rcases hcB with h | h <;> cases h
  | appLeft hl =>
    rcases weakRed_app_const_inv hc hne hl with ⟨u', hu', hu_eq⟩
    exact .inl ⟨u', hu', congrArg (CombTerm.app · v) hu_eq⟩
  | appRight hv => exact .inr ⟨_, hv, rfl⟩

/-- Non-erasing commutation lemma between weighted parallel development and single weak steps:
either the target advances by at least one parallel step to a common reduct of `s` and `t'`,
or `t'` stays directly related to `s` with strictly smaller development weight. -/
theorem parDev_weakRed_commute {ℬ : Set CombConst} {V : Type v} :
    ∀ {k : ℕ} {t s t' : CombTerm ↥ℬ V},
      ParDev ℬ k t s → WeakRed ℬ t t' →
      (∃ u k₁ k₂, 0 < k₁ ∧ ParDev ℬ k₁ s u ∧ ParDev ℬ k₂ t' u) ∨
        (∃ k', k' < k ∧ ParDev ℬ k' t' s) := by
  intro k t s t' hts htt'
  induction hts generalizing t' with
  | const c => exact False.elim (not_weakRed_const c htt')
  | var x => exact False.elim (isNormalForm_weakRed_var x t' htt')
  | @app k₁ k₂ a a' b b' ha hb iha ihb =>
    cases htt' with
    | @root _ _ hc =>
      generalize hy : t'.mapConst Subtype.val = y at hc
      cases a with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | I =>
          have ha' := parDev_const_inv ha; subst ha'
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
          cases hc with | i =>
          have ht' : t' = b := CombTerm.mapConst_injective Subtype.val_injective hy
          subst ht'
          exact .inl ⟨b', 1, k₂, Nat.one_pos, ParDev.i hcB (ParDev.refl b'), hb⟩
        | M =>
          have ha' := parDev_const_inv ha; subst ha'
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
          cases hc with | m =>
          simp only [← CombTerm.mapConst_app] at hy
          have ht' : t' = b.app b := CombTerm.mapConst_injective Subtype.val_injective hy
          subst ht'
          exact .inl ⟨b'.app b', 1, k₂ + k₂, Nat.one_pos,
            ParDev.m hcB (ParDev.refl b'), ParDev.app hb hb⟩
        | B | C | W =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
          cases hc
      | var _ =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc
        cases hc
      | app a₁ a₂ =>
        cases a₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | W =>
            rcases parDev_app_const_inv hcB ⟨by decide, by decide⟩ ha with
              ⟨u', ku, hu, rfl⟩
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
            cases hc with | w =>
            simp only [← CombTerm.mapConst_app] at hy
            have ht' : t' = (a₂.app b).app b :=
              CombTerm.mapConst_injective Subtype.val_injective hy
            subst ht'
            exact .inl ⟨(u'.app b').app b', 1, ku + k₂ + k₂, Nat.one_pos,
              ParDev.w hcB (ParDev.refl u') (ParDev.refl b'),
              ParDev.app (ParDev.app hu hb) hb⟩
          | B | C | I | M =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
            cases hc
        | var _ =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc
          cases hc
        | app a₁₁ a₁₂ =>
          cases a₁₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | B =>
              rcases parDev_app_app_const_inv hcB (.inl rfl) ha with
                ⟨u', v', ku, kv, hu, hv, rfl⟩
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
              cases hc with | b =>
              simp only [← CombTerm.mapConst_app] at hy
              have ht' : t' = a₁₂.app (a₂.app b) :=
                CombTerm.mapConst_injective Subtype.val_injective hy
              subst ht'
              exact .inl ⟨u'.app (v'.app b'), 1, ku + (kv + k₂), Nat.one_pos,
                ParDev.b hcB (ParDev.refl u') (ParDev.refl v') (ParDev.refl b'),
                ParDev.app hu (ParDev.app hv hb)⟩
            | C =>
              rcases parDev_app_app_const_inv hcB (.inr rfl) ha with
                ⟨u', v', ku, kv, hu, hv, rfl⟩
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
              cases hc with | c =>
              simp only [← CombTerm.mapConst_app] at hy
              have ht' : t' = (a₁₂.app b).app a₂ :=
                CombTerm.mapConst_injective Subtype.val_injective hy
              subst ht'
              exact .inl ⟨(u'.app b').app v', 1, ku + k₂ + kv, Nat.one_pos,
                ParDev.c hcB (ParDev.refl u') (ParDev.refl v') (ParDev.refl b'),
                ParDev.app (ParDev.app hu hb) hv⟩
            | I | M | W =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
              cases hc
          | var _ | app _ _ =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc
            cases hc
    | appLeft ha' =>
      rcases iha ha' with ⟨ua, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨ua.app b', m₁ + 0, m₂ + k₂, hm₁,
          ParDev.app hsu (ParDev.refl b'), ParDev.app ht'u hb⟩
      · exact .inr ⟨k' + k₂, by omega, ParDev.app ht's hb⟩
    | appRight hb' =>
      rcases ihb hb' with ⟨ub, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨a'.app ub, 0 + m₁, k₁ + m₂, by omega,
          ParDev.app (ParDev.refl a') hsu, ParDev.app ha ht'u⟩
      · exact .inr ⟨k₁ + k', by omega, ParDev.app ha ht's⟩
  | @b hB k₁ k₂ k₃ u u' v v' w w' du dv dw ihu ihv ihw =>
    cases htt' with
    | root hc =>
      generalize hy : t'.mapConst Subtype.val = y at hc
      simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
      cases hc with | b =>
      simp only [← CombTerm.mapConst_app] at hy
      have ht' : t' = u.app (v.app w) :=
        CombTerm.mapConst_injective Subtype.val_injective hy
      subst ht'
      exact .inr ⟨k₁ + (k₂ + k₃), by omega, ParDev.app du (ParDev.app dv dw)⟩
    | appLeft hl =>
      rcases weakRed_app_app_const_inv hB (.inl rfl) hl with
        ⟨u₁, hu₁, rfl⟩ | ⟨v₁, hv₁, rfl⟩
      · rcases ihu hu₁ with ⟨ua, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
        · exact .inl ⟨ua.app (v'.app w'), m₁ + 0, m₂ + k₂ + k₃ + 1, hm₁,
            ParDev.app hsu (ParDev.refl (v'.app w')), ParDev.b hB ht'u dv dw⟩
        · exact .inr ⟨k' + k₂ + k₃ + 1, by omega, ParDev.b hB ht's dv dw⟩
      · rcases ihv hv₁ with ⟨va, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
        · exact .inl ⟨u'.app (va.app w'), 0 + (m₁ + 0), k₁ + m₂ + k₃ + 1, by omega,
            ParDev.app (ParDev.refl u') (ParDev.app hsu (ParDev.refl w')),
            ParDev.b hB du ht'u dw⟩
        · exact .inr ⟨k₁ + k' + k₃ + 1, by omega, ParDev.b hB du ht's dw⟩
    | appRight hw₁ =>
      rcases ihw hw₁ with ⟨wa, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨u'.app (v'.app wa), 0 + (0 + m₁), k₁ + k₂ + m₂ + 1, by omega,
          ParDev.app (ParDev.refl u') (ParDev.app (ParDev.refl v') hsu),
          ParDev.b hB du dv ht'u⟩
      · exact .inr ⟨k₁ + k₂ + k' + 1, by omega, ParDev.b hB du dv ht's⟩
  | @c hC k₁ k₂ k₃ u u' v v' w w' du dv dw ihu ihv ihw =>
    cases htt' with
    | root hc =>
      generalize hy : t'.mapConst Subtype.val = y at hc
      simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
      cases hc with | c =>
      simp only [← CombTerm.mapConst_app] at hy
      have ht' : t' = (u.app w).app v :=
        CombTerm.mapConst_injective Subtype.val_injective hy
      subst ht'
      exact .inr ⟨k₁ + k₃ + k₂, by omega, ParDev.app (ParDev.app du dw) dv⟩
    | appLeft hl =>
      rcases weakRed_app_app_const_inv hC (.inr rfl) hl with
        ⟨u₁, hu₁, rfl⟩ | ⟨v₁, hv₁, rfl⟩
      · rcases ihu hu₁ with ⟨ua, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
        · exact .inl ⟨(ua.app w').app v', (m₁ + 0) + 0, m₂ + k₂ + k₃ + 1, hm₁,
            ParDev.app (ParDev.app hsu (ParDev.refl w')) (ParDev.refl v'),
            ParDev.c hC ht'u dv dw⟩
        · exact .inr ⟨k' + k₂ + k₃ + 1, by omega, ParDev.c hC ht's dv dw⟩
      · rcases ihv hv₁ with ⟨va, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
        · exact .inl ⟨(u'.app w').app va, 0 + m₁, k₁ + m₂ + k₃ + 1, by omega,
            ParDev.app (ParDev.refl (u'.app w')) hsu, ParDev.c hC du ht'u dw⟩
        · exact .inr ⟨k₁ + k' + k₃ + 1, by omega, ParDev.c hC du ht's dw⟩
    | appRight hw₁ =>
      rcases ihw hw₁ with ⟨wa, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨(u'.app wa).app v', (0 + m₁) + 0, k₁ + k₂ + m₂ + 1, by omega,
          ParDev.app (ParDev.app (ParDev.refl u') hsu) (ParDev.refl v'),
          ParDev.c hC du dv ht'u⟩
      · exact .inr ⟨k₁ + k₂ + k' + 1, by omega, ParDev.c hC du dv ht's⟩
  | @i hI k u u' du ihu =>
    cases htt' with
    | root hc =>
      generalize hy : t'.mapConst Subtype.val = y at hc
      simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
      cases hc with | i =>
      have ht' : t' = u := CombTerm.mapConst_injective Subtype.val_injective hy
      subst ht'
      exact .inr ⟨k, by omega, du⟩
    | appLeft hl => exact False.elim (not_weakRed_const _ hl)
    | appRight hu₁ =>
      rcases ihu hu₁ with ⟨ua, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨ua, m₁, m₂ + 1, hm₁, hsu, ParDev.i hI ht'u⟩
      · exact .inr ⟨k' + 1, by omega, ParDev.i hI ht's⟩
  | @m hM k u u' du ihu =>
    cases htt' with
    | root hc =>
      generalize hy : t'.mapConst Subtype.val = y at hc
      simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
      cases hc with | m =>
      simp only [← CombTerm.mapConst_app] at hy
      have ht' : t' = u.app u := CombTerm.mapConst_injective Subtype.val_injective hy
      subst ht'
      exact .inr ⟨k + k, by omega, ParDev.app du du⟩
    | appLeft hl => exact False.elim (not_weakRed_const _ hl)
    | appRight hu₁ =>
      rcases ihu hu₁ with ⟨ua, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨ua.app ua, m₁ + m₁, 2 * m₂ + 1, by omega,
          ParDev.app hsu hsu, ParDev.m hM ht'u⟩
      · exact .inr ⟨2 * k' + 1, by omega, ParDev.m hM ht's⟩
  | @w hW k₁ k₂ u u' v v' du dv ihu ihv =>
    cases htt' with
    | root hc =>
      generalize hy : t'.mapConst Subtype.val = y at hc
      simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
      cases hc with | w =>
      simp only [← CombTerm.mapConst_app] at hy
      have ht' : t' = (u.app v).app v :=
        CombTerm.mapConst_injective Subtype.val_injective hy
      subst ht'
      exact .inr ⟨k₁ + k₂ + k₂, by omega, ParDev.app (ParDev.app du dv) dv⟩
    | appLeft hl =>
      rcases weakRed_app_const_inv hW ⟨by decide, by decide⟩ hl with ⟨u₁, hu₁, rfl⟩
      rcases ihu hu₁ with ⟨ua, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨(ua.app v').app v', (m₁ + 0) + 0, m₂ + 2 * k₂ + 1, hm₁,
          ParDev.app (ParDev.app hsu (ParDev.refl v')) (ParDev.refl v'),
          ParDev.w hW ht'u dv⟩
      · exact .inr ⟨k' + 2 * k₂ + 1, by omega, ParDev.w hW ht's dv⟩
    | appRight hv₁ =>
      rcases ihv hv₁ with ⟨va, m₁, m₂, hm₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact .inl ⟨(u'.app va).app va, (0 + m₁) + m₁, k₁ + 2 * m₂ + 1, by omega,
          ParDev.app (ParDev.app (ParDev.refl u') hsu) hsu, ParDev.w hW du ht'u⟩
      · exact .inr ⟨k₁ + 2 * k' + 1, by omega, ParDev.w hW du ht's⟩

private lemma transGen_flip_iff {α : Type u} {r : α → α → Prop} {x y : α} :
    Relation.TransGen (fun b a ↦ r a b) x y ↔ Relation.TransGen r y x := by
  constructor <;> intro h <;> induction h with
  | single hr => exact .single hr
  | tail _ hr ih => exact .head hr ih

private theorem acc_of_parDev_aux {ℬ : Set CombConst} {V : Type v}
    {s : CombTerm ↥ℬ V}
    (hs : Acc (Relation.TransGen (fun b a : CombTerm ↥ℬ V ↦ WeakRed ℬ a b)) s) :
    ∀ k (t : CombTerm ↥ℬ V), ParDev ℬ k t s →
      Acc (fun b a : CombTerm ↥ℬ V ↦ WeakRed ℬ a b) t := by
  induction hs with
  | intro s _ ih_s =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_k =>
      intro t hts
      refine Acc.intro t fun t' htt' ↦ ?_
      rcases parDev_weakRed_commute hts htt' with
        ⟨u, k₁, k₂, hk₁, hsu, ht'u⟩ | ⟨k', hk', ht's⟩
      · exact ih_s u (transGen_flip_iff.mpr (hsu.to_transGen_weakRed hk₁)) k₂ t' ht'u
      · exact ih_k k' hk' t' ht's

/-- Backward preservation of strong normalisation along single weak reduction steps. -/
theorem acc_of_weakRed {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (huv : WeakRed ℬ u v) (hv : Acc (fun b a ↦ WeakRed ℬ a b) v) :
    Acc (fun b a ↦ WeakRed ℬ a b) u := by
  rcases weakRed_to_parDev huv with ⟨k, _, hpar⟩
  exact acc_of_parDev_aux hv.transGen k u hpar

/-- Backward preservation of strong normalisation along multi-step weak reduction. -/
theorem acc_of_reflTransGen_weakRed {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (huv : Relation.ReflTransGen (WeakRed ℬ) u v)
    (hv : Acc (fun b a ↦ WeakRed ℬ a b) v) :
    Acc (fun b a ↦ WeakRed ℬ a b) u := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ ih => exact acc_of_weakRed hstep ih

/-- Church's uniform normalisation theorem for every basis $\mathcal{B} \subseteq \mathcal{C}$:
any term weakly reducing to a weak normal form is strongly normalising. -/
theorem hasNormalForm_imp_acc {ℬ : Set CombConst} {V : Type v}
    {t N : CombTerm ↥ℬ V} (h : Relation.HasNormalForm (WeakRed ℬ) t N) :
    Acc (fun b a ↦ WeakRed ℬ a b) t :=
  acc_of_reflTransGen_weakRed h.1 (Acc.intro N fun b hNb ↦ False.elim (h.2 b hNb))

end UniformNormalisation

section LeftmostInnermostNormalisation

/-- The deterministic leftmost-innermost sequence starting at `t`, stuttering once a normal form
is reached. -/
def liSeq {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) : ℕ → CombTerm ↥ℬ V
  | 0 => t
  | n + 1 => match liStep (liSeq t n) with
    | some u => u
    | none => liSeq t n

/-- Definitional expansion of `liSeq`. -/
lemma liSeq_def {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) (n : ℕ) :
    liSeq t n = match n with
      | 0 => t
      | n' + 1 => match liStep (liSeq t n') with
        | some u => u
        | none => liSeq t n' := by
  cases n <;> rfl

@[simp]
lemma liSeq_zero {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    liSeq t 0 = t := by
  rw [liSeq_def]

lemma liSeq_succ {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) (n : ℕ) :
    liSeq t (n + 1) = match liStep (liSeq t n) with
      | some u => u
      | none => liSeq t n := by
  rw [liSeq_def]

lemma liSeq_reflTransGen {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) (n : ℕ) :
    Relation.ReflTransGen (LeftmostInnermost ℬ) t (liSeq t n) := by
  induction n with
  | zero => rw [liSeq_zero]
  | succ n ih =>
    rw [liSeq_succ]
    cases hs : liStep (liSeq t n) with
    | none => exact ih
    | some u => exact ih.tail (liStep_eq_some_iff.mp hs)

/-- Option-valued deterministic leftmost-innermost sequence: `some u` if at least `n`
$\to_{\mathrm{li}}$-steps are taken, and `none` after termination. -/
def liSeqOpt {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    ℕ → Option (CombTerm ↥ℬ V)
  | 0 => some t
  | n + 1 => (liSeqOpt t n).bind liStep

/-- Definitional expansion of `liSeqOpt`. -/
lemma liSeqOpt_def {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) (n : ℕ) :
    liSeqOpt t n = match n with
      | 0 => some t
      | n' + 1 => (liSeqOpt t n').bind liStep := by
  cases n <;> rfl

@[simp]
lemma liSeqOpt_zero {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    liSeqOpt t 0 = some t := by
  rw [liSeqOpt_def]

lemma liSeqOpt_succ {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) (n : ℕ) :
    liSeqOpt t (n + 1) = (liSeqOpt t n).bind liStep := by
  rw [liSeqOpt_def]

lemma liSeqOpt_eq_some_iff_liSeq {ℬ : Set CombConst} {V : Type v}
    (t : CombTerm ↥ℬ V) (n : ℕ) :
    (liSeqOpt t n).isSome → liSeqOpt t n = some (liSeq t n) := by
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [liSeqOpt_succ] at h ⊢
    cases hn : liSeqOpt t n with
    | none => simp [hn] at h
    | some u =>
      have hu := ih (by simp [hn])
      rw [hn, Option.some.injEq] at hu
      subst hu
      rw [hn, Option.bind_some] at h
      rw [liSeq_succ, Option.bind_some]
      cases hs : liStep (liSeq t n) with
      | none => simp [hs] at h
      | some w => rfl

/-- If `liSeqOpt t n = some u`, then `t →_li^* u`. -/
lemma reflTransGen_of_liSeqOpt_eq_some {ℬ : Set CombConst} {V : Type v}
    {t u : CombTerm ↥ℬ V} {n : ℕ} (h : liSeqOpt t n = some u) :
    Relation.ReflTransGen (LeftmostInnermost ℬ) t u := by
  have heq := liSeqOpt_eq_some_iff_liSeq t n (by simp [h])
  rw [h, Option.some.injEq] at heq
  rw [heq]
  exact liSeq_reflTransGen t n

/-- If `t →_li^* N` and `N` is normal, then the `liSeqOpt` sequence hits `N` and terminates. -/
lemma exists_liSeqOpt_eq_some_of_reflTransGen {ℬ : Set CombConst} {V : Type v}
    {t u : CombTerm ↥ℬ V} (h : Relation.ReflTransGen (LeftmostInnermost ℬ) t u) :
    ∃ n, liSeqOpt t n = some u := by
  induction h with
  | refl => exact ⟨0, liSeqOpt_zero t⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [liSeqOpt_succ, hn, Option.bind_some]
    exact liStep_eq_some_iff.mpr hbc

/-- Strongly normalising terms reduce to a normal form along $\to_{\mathrm{li}}$. -/
theorem exists_leftmostInnermost_hasNormalForm_of_acc {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V} (hacc : Acc (fun b a ↦ WeakRed ℬ a b) t) :
    ∃ P, Relation.ReflTransGen (LeftmostInnermost ℬ) t P ∧ Relation.IsNormalForm (WeakRed ℬ) P := by
  induction hacc with
  | intro x _ ih =>
    cases hs : liStep x with
    | none => exact ⟨x, .refl, liStep_eq_none_iff.mp hs⟩
    | some y =>
      have hli := liStep_eq_some_iff.mp hs
      rcases ih y hli.to_weakRed with ⟨P, hP, hnf⟩
      exact ⟨P, .head hli hP, hnf⟩

/-- Lemma `lem:li-normalisation` (`main.tex:226-232`): for every term $t$ and weak normal form
$N$, $t \to_w^{\ast} N \iff t \to_{\mathrm{li}}^{\ast} N$. -/
theorem weakRed_reflTransGen_iff_leftmostInnermost {ℬ : Set CombConst} {V : Type v}
    {t N : CombTerm ↥ℬ V} (hN : Relation.IsNormalForm (WeakRed ℬ) N) :
    Relation.ReflTransGen (WeakRed ℬ) t N ↔
      Relation.ReflTransGen (LeftmostInnermost ℬ) t N := by
  constructor
  · intro hred
    rcases exists_leftmostInnermost_hasNormalForm_of_acc
      (hasNormalForm_imp_acc ⟨hred, hN⟩) with ⟨P, hliP, hnfP⟩
    have hPN : P = N := Relation.normalForm_unique_of_isConfluent (weakRed_isConfluent ℬ V)
      ⟨LeftmostInnermost.to_reflTransGen_weakRed hliP, hnfP⟩ ⟨hred, hN⟩
    subst hPN
    exact hliP
  · exact LeftmostInnermost.to_reflTransGen_weakRed

/-- Lemma `lem:li-normalisation`, termination part: the $\to_{\mathrm{li}}$-sequence of $t$
terminates (`∃ n, liSeqOpt t n = none`) iff $t$ has a weak normal form. -/
theorem liSeqOpt_terminates_iff_exists_hasNormalForm {ℬ : Set CombConst} {V : Type v}
    (t : CombTerm ↥ℬ V) :
    (∃ n, liSeqOpt t n = none) ↔ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N := by
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => simp at hn
    | succ n ih =>
      cases hprev : liSeqOpt t n with
      | none => exact ih hprev
      | some u =>
        rw [liSeqOpt_succ, hprev, Option.bind_some] at hn
        exact ⟨u, LeftmostInnermost.to_reflTransGen_weakRed
            (reflTransGen_of_liSeqOpt_eq_some hprev),
          liStep_eq_none_iff.mp hn⟩
  · rintro ⟨N, hred, hN⟩
    have hli := (weakRed_reflTransGen_iff_leftmostInnermost hN).mp hred
    rcases exists_liSeqOpt_eq_some_of_reflTransGen hli with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [liSeqOpt_succ, hn, Option.bind_some]
    exact liStep_eq_none_iff.mpr hN

/-- An infinite $\to_{\mathrm{li}}$-sequence yields a `LeftmostInnermost` step at every index
of `liSeq`. -/
theorem liSeq_step_of_not_exists_hasNormalForm {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V} (hnf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) (n : ℕ) :
    LeftmostInnermost ℬ (liSeq t n) (liSeq t (n + 1)) := by
  have his : (liSeqOpt t (n + 1)).isSome := by
    by_contra hnone
    cases hopt : liSeqOpt t (n + 1) with
    | some _ => simp [hopt] at hnone
    | none => exact hnf ((liSeqOpt_terminates_iff_exists_hasNormalForm t).mp ⟨n + 1, hopt⟩)
  have heq := liSeqOpt_eq_some_iff_liSeq t (n + 1) his
  rw [liSeqOpt_succ] at heq
  have his_n : (liSeqOpt t n).isSome := by
    cases hopt : liSeqOpt t n with
    | none => simp [hopt] at heq
    | some _ => rfl
  have heq_n := liSeqOpt_eq_some_iff_liSeq t n his_n
  rw [heq_n, Option.bind_some] at heq
  exact liStep_eq_some_iff.mp heq

/-- If a term has no weak normal form, then no term in its `liSeq` sequence has a weak normal
form. -/
theorem liSeq_not_exists_hasNormalForm {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V} (hnf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) (n : ℕ) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) (liSeq t n) N := by
  rintro ⟨N, hred, hN⟩
  exact hnf ⟨N, (LeftmostInnermost.to_reflTransGen_weakRed (liSeq_reflTransGen t n)).trans hred, hN⟩

end LeftmostInnermostNormalisation

end Papers.arxiv_2609_21765
