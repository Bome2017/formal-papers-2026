module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Yordzhev, "On A. V. Anisimov's
   problem for finding a polynomial algorithm checking inclusion of context-free languages in
   group languages", arXiv:2602.18305 (v1), https://arxiv.org/abs/2602.18305, DOI:
   https://doi.org/10.2298/FIL2412157Y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18305.Defs

/-!
# Graph Representation of Context-Free Languages

This module formalizes Theorem 3.3, Example 3.4, and Figure 2 of Section 3 of Krasimir Yordzhev,
*"On A. V. Anisimov's problem for finding a polynomial algorithm checking inclusion of context-free
languages in group languages"*, `arXiv:2602.18305v1` (*Filomat* 38(12), 2024, pp. 4157–4166).

## Main definitions and results

- `derives_imp_exists_walk`, `exists_walk_imp_derives`, `mem_languageAt_iff_exists_walk`:
  $\alpha \in L(\Gamma, A)$ if and only if there exists a walk $\pi$ in $H_\Gamma$ from $A$ to $Z$
  with label $l(\pi) = \langle \alpha, e \rangle$ (Theorem 3.3).
- `example34Grammar`, `example34Grammar_isCNF`, `example34Grammar_isReduced`,
  `example34Diagram_parallel_arcs`, `example34Grammar_language_subset_balanced`,
  `example34Grammar_language_eq`: the concrete 5-nonterminal, 16-arc transition diagram from
  Example 3.4 and Figure 2 generating non-empty words over $\{a, b\}$ with equal numbers of $a$'s
  and $b$'s.
- `theorem33_nonvacuous`: concrete non-vacuity witness for Theorem 3.3 on `example34Grammar`.
-/

public section

namespace Papers.arxiv_2602_18305

open TauCeti
open RestrictedDyckMonoid

/-! ### Theorem 3.3: Graph characterization of derivations in $H_\Gamma$ -/

private lemma forest_size_cast_local {T : Type*} {g : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T g.NT)} {w₁ w₂ : List T}
    (hs : s₁ = s₂) (hw : w₁ = w₂) (f : g.Forest s₁ w₁) :
    (ContextFreeGrammar.Forest.cast hs hw f).size = f.size := by
  subst hs; subst hw; rfl

private lemma forest_nil_eq_local {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {w : List T}, g.Forest [] w → w = []
  | _, .nil => rfl

private lemma forest_singleton_terminal_eq_local {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {a : T} {w : List T}, g.Forest [.terminal a] w → w = [a]
  | _, _, .cons (.leaf _) .nil => rfl

private lemma forest_pair_size_local {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {w : List T} (f : g.Forest [X, Y] w),
      ∃ w₁ w₂, ∃ (t₁ : g.ParseTree X w₁) (t₂ : g.ParseTree Y w₂),
        w = w₁ ++ w₂ ∧ t₁.size + t₂.size = f.size
  | _, _, _, .cons t₁ (.cons t₂ .nil) => ⟨_, _, t₁, t₂, by simp, by simp⟩

/-- Necessity direction of Theorem 3.3: every word derived from $A$ in a weak-CNF (hence any CNF)
grammar $\Gamma$ labels a walk from $A$ to $Z$ in $H_\Gamma$ with trivial $T$-component. -/
theorem derives_imp_exists_walk {T : Type*} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF)
    {A : g.NT} {α : List T} (hα : α ∈ g.languageAt A) :
    ∃ π : ArrowWalk (DiagramArc g) (.some A) .none,
      ArrowWalk.prodLabel (diagramLabel g) π = mkU α 1 := by
  rw [ContextFreeGrammar.mem_languageAt_iff,
    ContextFreeGrammar.derives_singleton_iff_nonempty_parseTree] at hα
  obtain ⟨t⟩ := hα
  have haux : ∀ (n : ℕ) {X : Symbol T g.NT} {w : List T} (t : g.ParseTree X w),
      t.size ≤ n → ∀ B : g.NT, X = .nonterminal B →
      ∃ π : ArrowWalk (DiagramArc g) (.some B) .none,
        ArrowWalk.prodLabel (diagramLabel g) π = mkU w 1 := by
    intro n; induction n with
    | zero => intro _ _ t hsz; have := t.size_pos; omega
    | succ n ih =>
      intro X w t
      rcases t with _ | ⟨r, hr, fs⟩
      · intro _ _ hX; cases hX
      · intro hsz B hX
        injection hX with hB
        subst hB
        have hfsz : fs.size ≤ n := by
          simp only [ContextFreeGrammar.ParseTree.size_node] at hsz; omega
        rcases hweak r hr with hout | ⟨a, hout⟩ | ⟨B₁, C₁, hout⟩
        · obtain rfl := forest_nil_eq_local (ContextFreeGrammar.Forest.cast hout rfl fs)
          refine ⟨(ArrowWalk.nil (Option.some r.input)).cons (DiagramArc.epsArc r hr hout), ?_⟩
          simp
        · have hw : w = [a] :=
            forest_singleton_terminal_eq_local (ContextFreeGrammar.Forest.cast hout rfl fs)
          subst hw
          refine ⟨(ArrowWalk.nil (Option.some r.input)).cons (DiagramArc.termArc r hr a hout), ?_⟩
          simp
        · obtain ⟨w₁, w₂, t₁, t₂, rfl, hsz₁₂⟩ :=
            forest_pair_size_local (ContextFreeGrammar.Forest.cast hout rfl fs)
          rw [forest_size_cast_local] at hsz₁₂
          obtain ⟨π₁, hπ₁⟩ := ih t₁ (by omega) B₁ rfl
          obtain ⟨π₂, hπ₂⟩ := ih t₂ (by omega) C₁ rfl
          let e₁ : DiagramArc g (Option.some r.input) (Option.some B₁) :=
            DiagramArc.binLeftArc r hr B₁ C₁ hout
          let e₂ : DiagramArc g Option.none (Option.some C₁) :=
            DiagramArc.binRightArc r hr B₁ C₁ hout
          refine ⟨(((ArrowWalk.nil (Option.some r.input)).cons e₁).comp π₁).comp
            (((ArrowWalk.nil Option.none).cons e₂).comp π₂), ?_⟩
          dsimp only [e₁, e₂]
          simp [ArrowWalk.prodLabel_comp, hπ₁, hπ₂]
  exact haux t.size t le_rfl A rfl

private lemma reduceStep_inl_cons_inr {α : Type*} [DecidableEq α] (a b : α) (s : List (α ⊕ α)) :
    reduceStep (.inl a) (.inr b :: s) = if a = b then s else .inl a :: .inr b :: s :=
  rfl

private lemma reduceStep_preserves_inl_sub {α : Type*} [DecidableEq α] {C : α} {t : List (α ⊕ α)}
    (z : α ⊕ α) {s : List (α ⊕ α)} (hs : ∃ l₁ l₂, s = l₁ ++ (.inl C :: t) ++ l₂) :
    ∃ l₁' l₂', reduceStep z s = l₁' ++ (.inl C :: t) ++ l₂' := by
  obtain ⟨l₁, l₂, rfl⟩ := hs
  cases l₁ with
  | nil =>
    cases z with
    | inl E => exact ⟨[.inl E], l₂, rfl⟩
    | inr E => exact ⟨[.inr E], l₂, rfl⟩
  | cons u l₁' =>
    cases u with
    | inl E =>
      cases z with
      | inl F => exact ⟨.inl F :: .inl E :: l₁', l₂, rfl⟩
      | inr F => exact ⟨.inr F :: .inl E :: l₁', l₂, rfl⟩
    | inr E =>
      cases z with
      | inr F => exact ⟨.inr F :: .inr E :: l₁', l₂, rfl⟩
      | inl F =>
        rw [List.cons_append, List.cons_append, reduceStep_inl_cons_inr]
        split_ifs with hFE
        · exact ⟨l₁', l₂, rfl⟩
        · exact ⟨.inl F :: .inr E :: l₁', l₂, rfl⟩

private lemma reduceHom_inl_sub_ne_nil {α : Type*} [DecidableEq α] {C : α} {t : List (α ⊕ α)}
    (P : RestrictedDyckMonoid α) {s : List (α ⊕ α)}
    (hs : ∃ l₁ l₂, s = l₁ ++ (.inl C :: t) ++ l₂) :
    reduceHom P s ≠ [] := by
  have hpres : ∃ l₁' l₂', reduceHom P s = l₁' ++ (.inl C :: t) ++ l₂' := by
    induction P with
    | h w =>
      induction w with
      | nil => exact hs
      | cons z ws ih =>
        rw [evalWord_cons, map_mul]
        exact reduceStep_preserves_inl_sub z ih
  obtain ⟨l₁', l₂', heq⟩ := hpres
  rw [heq]; simp

private lemma mul_openGen_ne_one {α : Type*} (P : RestrictedDyckMonoid α) (C : α) :
    P * openGen C ≠ 1 := by
  classical
  intro h
  have hred : reduce (P * openGen C) = [] := eq_one_iff_reduce_eq_nil.mp h
  rw [reduce_def, map_mul] at hred
  change reduceHom P [.inl C] = [] at hred
  exact reduceHom_inl_sub_ne_nil (t := []) P ⟨[], [], rfl⟩ hred

private lemma closeGen_mul_ne_one {α : Type*} (C : α) (P : RestrictedDyckMonoid α) :
    of (.inr C) * P ≠ 1 := by
  classical
  intro h
  obtain ⟨w', hw'⟩ := evalWord_surjective P
  rw [← hw', eq_one_iff_reduce_eq_nil] at h
  have hred : reduce (of (.inr C) * evalWord w') = .inr C :: reduceWord w' := by
    rw [← evalWord_singleton (.inr C), ← evalWord_append, reduce_evalWord]; rfl
  rw [hred] at h
  cases h

/-- Generalized Figure 1 decomposition lemma: if `P * openGen C * evalWord (walkDyckWord σ) = 1`
for a walk `σ` in `H_Γ`, then `σ` splits at the matching closing arc `Z → C` into two balanced
subwalks. -/
private theorem exists_split_of_mul_openGen_mul_eq_one {T : Type*} {g : ContextFreeGrammar T} :
    ∀ (n : ℕ) (P : RestrictedDyckMonoid g.NT) {u v : GraphVertex g.NT}
      (σ : ArrowWalk (DiagramArc g) u v),
      σ.length ≤ n → ∀ C : g.NT, P * openGen C * evalWord (walkDyckWord σ) = 1 →
      ∃ (r₂ : ContextFreeRule T g.NT) (hr₂ : r₂ ∈ g.rules) (B₂ : g.NT)
        (hBC₂ : r₂.output = [.nonterminal B₂, .nonterminal C])
        (π₁ : ArrowWalk (DiagramArc g) u .none)
        (π₂ : ArrowWalk (DiagramArc g) (.some C) v),
        σ = π₁.comp (((ArrowWalk.nil .none).cons
          (DiagramArc.binRightArc r₂ hr₂ B₂ C hBC₂)).comp π₂) ∧
        evalWord (walkDyckWord π₁) = 1 ∧
        P * evalWord (walkDyckWord π₂) = 1 := by
  classical
  intro n; induction n with
  | zero =>
    intro P u v σ hlen C h1
    have h0 : σ.length = 0 := Nat.eq_zero_of_le_zero hlen
    cases σ with
    | nil =>
      rw [walkDyckWord_nil, evalWord_nil, mul_one] at h1
      exact (mul_openGen_ne_one P C h1).elim
    | cons _ _ => simp at h0
  | succ n ih =>
    intro P u v σ hlen C h1
    by_cases hlen0 : σ.length = 0
    · cases σ with
      | nil =>
        rw [walkDyckWord_nil, evalWord_nil, mul_one] at h1
        exact (mul_openGen_ne_one P C h1).elim
      | cons _ _ => simp at hlen0
    · obtain ⟨w, e₁, σ', heq⟩ := head_decomp_of_pos σ (Nat.pos_of_ne_zero hlen0)
      have hlen' : σ'.length ≤ n := by
        have hlen_eq : σ.length = (((ArrowWalk.nil u).cons e₁).comp σ').length :=
          congrArg ArrowWalk.length heq
        simp only [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
          ArrowWalk.arrows_nil, List.nil_append, List.length_append, List.length_singleton]
          at hlen hlen_eq ⊢
        omega
      rw [heq, walkDyckWord_comp, evalWord_append, ← mul_assoc] at h1
      cases e₁ with
      | termArc r hr a ha =>
        simp only [walkDyckWord_cons_termArc, walkDyckWord_nil, evalWord_nil, mul_one] at h1
        obtain ⟨r₂, hr₂, B₂, hBC₂, π₁, π₂, rfl, hπ₁, hπ₂⟩ := ih P σ' hlen' C h1
        refine ⟨r₂, hr₂, B₂, hBC₂,
          ((ArrowWalk.nil (.some r.input)).cons (DiagramArc.termArc r hr a ha)).comp π₁,
          π₂, ?_, ?_, hπ₂⟩
        · rw [heq]; exact (@Quiver.Path.comp_assoc _ ⟨DiagramArc g⟩ _ _ _ _ _ _ _).symm
        · simp [hπ₁]
      | epsArc r hr h0 =>
        simp only [walkDyckWord_cons_epsArc, walkDyckWord_nil, evalWord_nil, mul_one] at h1
        obtain ⟨r₂, hr₂, B₂, hBC₂, π₁, π₂, rfl, hπ₁, hπ₂⟩ := ih P σ' hlen' C h1
        refine ⟨r₂, hr₂, B₂, hBC₂,
          ((ArrowWalk.nil (.some r.input)).cons (DiagramArc.epsArc r hr h0)).comp π₁,
          π₂, ?_, ?_, hπ₂⟩
        · rw [heq]; exact (@Quiver.Path.comp_assoc _ ⟨DiagramArc g⟩ _ _ _ _ _ _ _).symm
        · simp [hπ₁]
      | binRightArc r hr B D hBC =>
        simp only [walkDyckWord_cons_binRightArc, walkDyckWord_nil, List.nil_append,
          evalWord_singleton, ← closeGen_def] at h1
        by_cases hCD : C = D
        · subst hCD
          rw [mul_assoc P (openGen C) (closeGen C), openGen_mul_closeGen, mul_one] at h1
          refine ⟨r, hr, B, hBC, ArrowWalk.nil Option.none, σ', ?_, by simp, h1⟩
          rw [heq]; exact (@Quiver.Path.nil_comp _ ⟨DiagramArc g⟩ _ _ _).symm
        · obtain ⟨w', hw'⟩ := evalWord_surjective (evalWord (walkDyckWord σ'))
          rw [← hw', eq_one_iff_reduce_eq_nil] at h1
          have hred : reduce (P * openGen C * closeGen D * evalWord w') =
              reduceHom P (reduceStep (.inl C) (reduceStep (.inr D) (reduceWord w'))) := by
            rw [reduce_def, mul_assoc P (openGen C), mul_assoc P (openGen C * closeGen D),
              map_mul, map_mul, map_mul]
            change reduceHom P (reduceHom (openGen C) (reduceHom (closeGen D)
              (reduce (evalWord w')))) = _
            rw [reduce_evalWord]
            rfl
          rw [hred] at h1
          refine (reduceHom_inl_sub_ne_nil (C := C) (t := [.inr D]) P ?_ h1).elim
          exact ⟨[], reduceWord w', by rw [reduceStep_inr, reduceStep_inl_cons_inr]; simp [hCD]⟩
      | binLeftArc r hr B D hBC =>
        simp only [walkDyckWord_cons_binLeftArc, walkDyckWord_nil, List.nil_append,
          evalWord_singleton, ← openGen_def] at h1
        have h1' : (P * openGen C) * openGen D * evalWord (walkDyckWord σ') = 1 := by
          simpa [mul_assoc] using h1
        obtain ⟨rD, hrD, BD, hBCD, π₁D, π₂D, hσ'_eq, hπ₁D, hπ₂D⟩ :=
          ih (P * openGen C) σ' hlen' D h1'
        have hlen₂ : π₂D.length ≤ n := by
          have hlen_eq : σ'.length =
              (π₁D.comp (((ArrowWalk.nil .none).cons
                (DiagramArc.binRightArc rD hrD BD D hBCD)).comp π₂D)).length :=
            congrArg ArrowWalk.length hσ'_eq
          simp only [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
            ArrowWalk.arrows_nil, List.nil_append, List.length_append, List.length_singleton]
            at hlen' hlen_eq ⊢
          omega
        have h1'' : P * openGen C * evalWord (walkDyckWord π₂D) = 1 := by
          rw [hσ'_eq, walkDyckWord_comp, walkDyckWord_comp, evalWord_append, evalWord_append,
            hπ₁D] at h1'
          simp only [walkDyckWord_cons_binRightArc, walkDyckWord_nil, List.nil_append,
            evalWord_singleton, ← closeGen_def, one_mul] at h1'
          rw [← mul_assoc (P * openGen C * openGen D) (closeGen D),
            mul_assoc (P * openGen C) (openGen D) (closeGen D), openGen_mul_closeGen,
            mul_one] at h1'
          exact h1'
        obtain ⟨rC, hrC, BC, hBCC, π₁C, π₂C, hπ₂D_eq, hπ₁C, hπ₂C⟩ := ih P π₂D hlen₂ C h1''
        let eL : DiagramArc g (.some r.input) (.some B) :=
          DiagramArc.binLeftArc r hr B D hBC
        let eD : DiagramArc g .none (.some D) :=
          DiagramArc.binRightArc rD hrD BD D hBCD
        refine ⟨rC, hrC, BC, hBCC,
          (((ArrowWalk.nil (.some r.input)).cons eL).comp π₁D).comp
            (((ArrowWalk.nil .none).cons eD).comp π₁C),
          π₂C, ?_, ?_, hπ₂C⟩
        · dsimp only [eL, eD]
          rw [heq, hσ'_eq, hπ₂D_eq]
          simp only [Quiver.Path.comp_assoc]
        · dsimp only [eL, eD]
          simp only [walkDyckWord_comp, walkDyckWord_cons_binLeftArc,
            walkDyckWord_cons_binRightArc, walkDyckWord_nil, List.nil_append, evalWord_append,
            evalWord_singleton, hπ₁D, hπ₁C, mul_one, ← openGen_def, ← closeGen_def,
            openGen_mul_closeGen]

/-- Sufficiency direction of Theorem 3.3: any walk in $H_\Gamma$ from $A$ to $Z$ with label
$\langle \alpha, e \rangle$ yields a derivation of $\alpha$ from $A$ in $\Gamma$. -/
theorem exists_walk_imp_derives {T : Type*} {g : ContextFreeGrammar T}
    {A : g.NT} (π : ArrowWalk (DiagramArc g) (.some A) .none)
    (hdyck : evalWord (walkDyckWord π) = 1) :
    walkTerminalWord π ∈ g.languageAt A := by
  classical
  have haux : ∀ (n : ℕ) {B : g.NT} (π : ArrowWalk (DiagramArc g) (.some B) .none),
      π.length ≤ n → evalWord (walkDyckWord π) = 1 →
      walkTerminalWord π ∈ g.languageAt B := by
    intro n; induction n with
    | zero =>
      intro B π hlen _
      have h0 : π.length = 0 := Nat.eq_zero_of_le_zero hlen
      cases π with
      | cons _ _ => simp at h0
    | succ n ih =>
      intro B π hlen hdyck
      obtain ⟨w, e₁, π', heq⟩ := head_decomp_of_pos π (by cases π; simp)
      have hlen' : π'.length ≤ n := by
        have hlen_eq : π.length = (((ArrowWalk.nil (.some B)).cons e₁).comp π').length :=
          congrArg ArrowWalk.length heq
        simp only [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
          ArrowWalk.arrows_nil, List.nil_append, List.length_append, List.length_singleton]
          at hlen hlen_eq ⊢
        omega
      rw [heq, walkTerminalWord_comp]
      rw [heq, walkDyckWord_comp, evalWord_append] at hdyck
      cases e₁ with
      | termArc r hr a ha =>
        by_cases hlen0 : π'.length = 0
        · cases π' with
          | nil =>
            have hr' : (⟨r.input, [.terminal a]⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
              rw [← ha]; exact hr
            simpa using ContextFreeGrammar.mem_languageAt_of_terminal_rule hr'
          | cons _ _ => simp at hlen0
        · obtain ⟨_, e₂', π''', heq'⟩ := head_decomp_of_pos π' (Nat.pos_of_ne_zero hlen0)
          cases e₂' with
          | binRightArc _ _ _ C₂ _ =>
            rw [heq', walkDyckWord_comp, evalWord_append] at hdyck
            simp only [walkDyckWord_cons_termArc, walkDyckWord_cons_binRightArc,
              walkDyckWord_nil, List.nil_append, evalWord_nil, one_mul,
              evalWord_singleton] at hdyck
            exact (closeGen_mul_ne_one C₂ _ hdyck).elim
      | epsArc r hr h0 =>
        by_cases hlen0 : π'.length = 0
        · cases π' with
          | nil =>
            have hr' : (⟨r.input, []⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
              rw [← h0]; exact hr
            simpa using ContextFreeGrammar.nil_mem_languageAt_of_rule hr'
          | cons _ _ => simp at hlen0
        · obtain ⟨_, e₂', π''', heq'⟩ := head_decomp_of_pos π' (Nat.pos_of_ne_zero hlen0)
          cases e₂' with
          | binRightArc _ _ _ C₂ _ =>
            rw [heq', walkDyckWord_comp, evalWord_append] at hdyck
            simp only [walkDyckWord_cons_epsArc, walkDyckWord_cons_binRightArc,
              walkDyckWord_nil, List.nil_append, evalWord_nil, one_mul,
              evalWord_singleton] at hdyck
            exact (closeGen_mul_ne_one C₂ _ hdyck).elim
      | binLeftArc r hr B₁ C₁ hBC =>
        simp only [walkDyckWord_cons_binLeftArc, walkDyckWord_nil, List.nil_append,
          evalWord_singleton, ← openGen_def] at hdyck
        have hdyck' : 1 * openGen C₁ * evalWord (walkDyckWord π') = 1 := by
          simpa using hdyck
        obtain ⟨r₂, hr₂, B₂, hBC₂, π₁, π₂, hπ'_eq, hπ₁, hπ₂⟩ :=
          exists_split_of_mul_openGen_mul_eq_one n 1 π' hlen' C₁ hdyck'
        rw [one_mul] at hπ₂
        have hlen_eq : π'.length =
            (π₁.comp (((ArrowWalk.nil .none).cons
              (DiagramArc.binRightArc r₂ hr₂ B₂ C₁ hBC₂)).comp π₂)).length :=
          congrArg ArrowWalk.length hπ'_eq
        simp only [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
          ArrowWalk.arrows_nil, List.nil_append, List.length_append, List.length_singleton]
          at hlen' hlen_eq
        have hw₁ := ih π₁ (by simp only [← ArrowWalk.length_arrows]; omega) hπ₁
        have hw₂ := ih π₂ (by simp only [← ArrowWalk.length_arrows]; omega) hπ₂
        have hr' : (⟨r.input, [.nonterminal B₁, .nonterminal C₁]⟩ : ContextFreeRule T g.NT) ∈
            g.rules := by
          rw [← hBC]; exact hr
        rw [hπ'_eq, walkTerminalWord_comp, walkTerminalWord_comp]
        simpa using ContextFreeGrammar.mem_languageAt_of_binary_rule hr' hw₁ hw₂
  exact haux π.length π le_rfl hdyck

/-- **Theorem 3.3**: Let $\Gamma = \langle \mathcal{N}, \Sigma, \Pi \rangle$ be
a grammar in Chomsky normal form (here stated more generally for any weak-CNF grammar) and let
$H_\Gamma$ be its transition diagram. For every $A \in \mathcal{N}$ and $\alpha \in \Sigma^*$,
$\alpha \in L(\Gamma, A)$ if and only if there exists a walk $\pi$ in $H_\Gamma$ from $A$ to $Z$
with label $l(\pi) = \langle \alpha, e \rangle$. -/
theorem mem_languageAt_iff_exists_walk {T : Type*} {g : ContextFreeGrammar T}
    (hweak : g.IsWeakCNF) (A : g.NT) (α : List T) :
    α ∈ g.languageAt A ↔
      ∃ π : ArrowWalk (DiagramArc g) (.some A) .none,
        ArrowWalk.prodLabel (diagramLabel g) π = mkU α 1 := by
  refine ⟨derives_imp_exists_walk hweak, ?_⟩
  rintro ⟨π, hπ⟩
  obtain ⟨rfl, hdyck⟩ := (prodLabel_diagramLabel_eq_mkU_one_iff g π α).mp hπ
  exact exists_walk_imp_derives π hdyck

/-! ### Example 3.4 & Figure 2: Equal-$a$-$b$ grammar and its 16-arc transition diagram -/

/-- Nonterminals `{S, A, B, C, D}` of Example 3.4, represented as `Fin 5` (`0 = S`, `1 = A`,
`2 = B`, `3 = C`, `4 = D`). Terminals `{a, b}` are represented as `Bool` (`false = a`,
`true = b`). -/
@[expose, reducible] def example34Grammar : ContextFreeGrammar Bool where
  NT := Fin 5
  initial := 0
  rules :=
    { ⟨0, [.nonterminal 0, .nonterminal 0]⟩,
      ⟨0, [.nonterminal 1, .nonterminal 2]⟩,
      ⟨0, [.nonterminal 2, .nonterminal 1]⟩,
      ⟨0, [.nonterminal 1, .nonterminal 4]⟩,
      ⟨0, [.nonterminal 2, .nonterminal 3]⟩,
      ⟨3, [.nonterminal 0, .nonterminal 1]⟩,
      ⟨4, [.nonterminal 0, .nonterminal 2]⟩,
      ⟨1, [.terminal false]⟩,
      ⟨2, [.terminal true]⟩ }

/-- `example34Grammar` is in strict Chomsky normal form. -/
theorem example34Grammar_isCNF : example34Grammar.IsCNF := by
  intro r hr
  dsimp only [example34Grammar] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, 0, rfl⟩
  · exact Or.inr ⟨1, 2, rfl⟩
  · exact Or.inr ⟨2, 1, rfl⟩
  · exact Or.inr ⟨1, 4, rfl⟩
  · exact Or.inr ⟨2, 3, rfl⟩
  · exact Or.inr ⟨0, 1, rfl⟩
  · exact Or.inr ⟨0, 2, rfl⟩
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inl ⟨true, rfl⟩

/-- `example34Grammar` is reduced: every nonterminal in `Fin 5` is both essential and reachable
from the initial nonterminal `0`. -/
theorem example34Grammar_isReduced : example34Grammar.IsReduced := by
  have h1 : [false] ∈ example34Grammar.languageAt 1 :=
    ContextFreeGrammar.mem_languageAt_of_terminal_rule (by simp [example34Grammar])
  have h2 : [true] ∈ example34Grammar.languageAt 2 :=
    ContextFreeGrammar.mem_languageAt_of_terminal_rule (by simp [example34Grammar])
  have h0 : [false, true] ∈ example34Grammar.languageAt 0 :=
    ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar]) h1 h2
  have h3 : [false, true, false] ∈ example34Grammar.languageAt 3 :=
    ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar]) h0 h1
  have h4 : [false, true, true] ∈ example34Grammar.languageAt 4 :=
    ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar]) h0 h2
  have hreach0 : example34Grammar.IsReachable 0 :=
    ContextFreeGrammar.isReachable_initial example34Grammar
  have hstep : ∀ {r : ContextFreeRule Bool (Fin 5)}, r ∈ example34Grammar.rules →
      example34Grammar.Derives [.nonterminal r.input] r.output := fun hr =>
    ContextFreeGrammar.Produces.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
  have hreach1 : example34Grammar.IsReachable 1 :=
    ContextFreeGrammar.isReachable_of_derives hreach0
      (hstep (r := ⟨0, [.nonterminal 1, .nonterminal 2]⟩) (by simp [example34Grammar])) (by simp)
  have hreach2 : example34Grammar.IsReachable 2 :=
    ContextFreeGrammar.isReachable_of_derives hreach0
      (hstep (r := ⟨0, [.nonterminal 1, .nonterminal 2]⟩) (by simp [example34Grammar])) (by simp)
  have hreach3 : example34Grammar.IsReachable 3 :=
    ContextFreeGrammar.isReachable_of_derives hreach0
      (hstep (r := ⟨0, [.nonterminal 2, .nonterminal 3]⟩) (by simp [example34Grammar])) (by simp)
  have hreach4 : example34Grammar.IsReachable 4 :=
    ContextFreeGrammar.isReachable_of_derives hreach0
      (hstep (r := ⟨0, [.nonterminal 1, .nonterminal 4]⟩) (by simp [example34Grammar])) (by simp)
  refine ⟨fun A => ?_, fun A => ?_⟩
  · rcases A with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · exact ⟨[false, true], h0⟩
    · exact ⟨[false], h1⟩
    · exact ⟨[true], h2⟩
    · exact ⟨[false, true, false], h3⟩
    · exact ⟨[false, true, true], h4⟩
    · omega
  · rcases A with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · exact hreach0
    · exact hreach1
    · exact hreach2
    · exact hreach3
    · exact hreach4
    · omega

/-- Figure 2 arc inventory: `example34Grammar` has 7 binary productions (yielding 14 arcs) and
2 terminal productions (yielding 2 arcs), including two distinct parallel arcs $Z \to A$ labeled
$\langle \varepsilon, A' \rangle$ (from $S \to BA$ and $C \to SA$) and two distinct parallel
arcs $Z \to B$ labeled $\langle \varepsilon, B' \rangle$ (from $S \to AB$ and $D \to SB$). -/
theorem example34Diagram_parallel_arcs :
    ∃ (e₁ e₂ : DiagramArc example34Grammar .none (.some 1)),
      e₁ ≠ e₂ ∧
      diagramLabel example34Grammar e₁ = mkU [] (closeGen 1) ∧
      diagramLabel example34Grammar e₂ = mkU [] (closeGen 1) := by
  let r₁ : ContextFreeRule Bool (Fin 5) := ⟨0, [.nonterminal 2, .nonterminal 1]⟩
  let r₂ : ContextFreeRule Bool (Fin 5) := ⟨3, [.nonterminal 0, .nonterminal 1]⟩
  refine ⟨DiagramArc.binRightArc (g := example34Grammar) r₁
      (by simp [example34Grammar, r₁]) (2 : Fin 5) (1 : Fin 5) rfl,
    DiagramArc.binRightArc (g := example34Grammar) r₂
      (by simp [example34Grammar, r₂]) (0 : Fin 5) (1 : Fin 5) rfl, ?_, by simp, by simp⟩
  intro h
  injection h with hr
  have := congrArg ContextFreeRule.input hr
  simp [r₁, r₂] at this

/-- Every word generated by `example34Grammar` is non-empty and has equal counts of `false` (`a`)
and `true` (`b`) (Example 3.4). -/
theorem example34Grammar_language_subset_balanced :
    example34Grammar.language ≤
      { w : List Bool | w ≠ [] ∧ w.count false = w.count true } := by
  let wt : Symbol Bool (Fin 5) → ℤ
    | .terminal false => 1
    | .terminal true => -1
    | .nonterminal 0 => 0
    | .nonterminal 1 => 1
    | .nonterminal 2 => -1
    | .nonterminal 3 => 1
    | .nonterminal 4 => -1
  have hinv : ∀ s : List (Symbol Bool (Fin 5)),
      example34Grammar.Derives [.nonterminal 0] s →
      0 < s.length ∧ (s.map wt).sum = 0 := by
    intro s hs
    induction hs with
    | refl => exact ⟨Nat.one_pos, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨r, hr, hrew⟩ := hbc
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      have hrw : 0 < r.output.length ∧ (r.output.map wt).sum = wt (.nonterminal r.input) := by
        dsimp only [example34Grammar] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [wt]
      obtain ⟨hlen, hsum⟩ := ih
      simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hlen hsum ⊢
      omega
  have hcnt : ∀ w : List Bool,
      ((w.map Symbol.terminal).map wt).sum = (w.count false : ℤ) - (w.count true : ℤ) := by
    intro w; induction w with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
      cases b <;> simp [wt] <;> omega
  intro w (hw : w ∈ example34Grammar.language)
  rw [ContextFreeGrammar.mem_language_iff] at hw
  obtain ⟨hlen, hsum⟩ := hinv (w.map .terminal) hw
  rw [List.length_map] at hlen
  rw [hcnt] at hsum
  exact ⟨List.ne_nil_of_length_pos hlen, by omega⟩

/-- **Example 3.4**: $L(\Gamma, S)$ consists of all non-empty words over $\{a, b\}$ with equal
numbers of `false` (`a`) and `true` (`b`). -/
theorem example34Grammar_language_eq :
    example34Grammar.language =
      { w : List Bool | w ≠ [] ∧ w.count false = w.count true } := by
  refine Set.Subset.antisymm example34Grammar_language_subset_balanced ?_
  have hmemA : [false] ∈ example34Grammar.languageAt 1 :=
    ContextFreeGrammar.mem_languageAt_of_terminal_rule (by simp [example34Grammar])
  have hmemB : [true] ∈ example34Grammar.languageAt 2 :=
    ContextFreeGrammar.mem_languageAt_of_terminal_rule (by simp [example34Grammar])
  have hmemAB : [false, true] ∈ example34Grammar.languageAt 0 :=
    ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar]) hmemA hmemB
  have hmemBA : [true, false] ∈ example34Grammar.languageAt 0 :=
    ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar]) hmemB hmemA
  let bal (u : List Bool) : ℤ := (u.count false : ℤ) - (u.count true : ℤ)
  have hbal_append : ∀ u v : List Bool, bal (u ++ v) = bal u + bal v := by
    intro u v; simp only [bal, List.count_append]; omega
  have hbal_step : ∀ (u : List Bool) (b : Bool),
      bal (u ++ [b]) = bal u + if b then -1 else 1 := by
    intro u b; rw [hbal_append]; cases b <;> simp [bal]
  have haux : ∀ (n : ℕ) (w : List Bool),
      w.length ≤ n → w ≠ [] → bal w = 0 → w ∈ example34Grammar.languageAt 0 := by
    intro n; induction n with
    | zero =>
      intro w hlen hne _; cases w with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen hne hbal
      by_cases hsplit : ∃ k : ℕ, 0 < k ∧ k < w.length ∧ bal (w.take k) = 0
      · obtain ⟨k, hk0, hkw, hbal_tk⟩ := hsplit
        have hw_eq : w.take k ++ w.drop k = w := List.take_append_drop k w
        have hbal_dr : bal (w.drop k) = 0 := by
          have := congrArg bal hw_eq; rw [hbal_append, hbal_tk, hbal] at this; omega
        have htk_ne : w.take k ≠ [] := by
          intro h; have := congrArg List.length h; simp [Nat.le_of_lt hkw] at this; omega
        have hdr_ne : w.drop k ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have htk_len : (w.take k).length ≤ n := by simp [Nat.le_of_lt hkw]; omega
        have hdr_len : (w.drop k).length ≤ n := by simp; omega
        rw [← hw_eq]
        exact ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar])
          (ih (w.take k) htk_len htk_ne hbal_tk) (ih (w.drop k) hdr_len hdr_ne hbal_dr)
      · cases w with
        | nil => exact (hne rfl).elim
        | cons x xs =>
          cases xs with
          | nil => cases x <;> simp [bal] at hbal
          | cons y ys =>
            cases ys with
            | nil =>
              cases x <;> cases y
              · simp [bal] at hbal
              · exact hmemAB
              · exact hmemBA
              · simp [bal] at hbal
            | cons z zs =>
              let w0 : List Bool := x :: y :: z :: zs
              have hw0_len : 3 ≤ w0.length := by simp [w0]
              have hdropLast : w0.dropLast ++ [w0.getLast (by simp [w0])] = w0 :=
                List.dropLast_append_getLast (by simp [w0])
              let mid : List Bool := (y :: z :: zs).dropLast
              have hmid_ne : mid ≠ [] := by
                intro h; have := congrArg List.length h; simp [mid] at this
              have hw0_decomp : w0 = [x] ++ mid ++ [w0.getLast (by simp [w0])] := by
                have hdl : w0.dropLast = x :: mid := by
                  simp [w0, mid, List.dropLast_cons_of_ne_nil]
                calc w0 = w0.dropLast ++ [w0.getLast (by simp [w0])] := hdropLast.symm
                  _ = (x :: mid) ++ [w0.getLast (by simp [w0])] := by rw [hdl]
                  _ = [x] ++ mid ++ [w0.getLast (by simp [w0])] := rfl
              have hmid_len : mid.length ≤ n := by
                have h1 := congrArg List.length hw0_decomp
                simp [w0] at h1 hlen; omega
              have hsign_pref : ∀ (s : ℤ), (s = 1 ∨ s = -1) → bal [x] = s →
                  ∀ k : ℕ, 0 < k → k < w0.length → 0 < s * bal (w0.take k) := by
                intro s hs hx k hk0 hkw
                induction k with
                | zero => omega
                | succ k ihk =>
                  have hne0 : bal (w0.take (k + 1)) ≠ 0 := fun h0 => hsplit ⟨k + 1, hk0, hkw, h0⟩
                  by_cases hk0' : k = 0
                  · subst hk0'; rcases hs with rfl | rfl <;> simp [w0, hx]
                  · have hprev := ihk (by omega) (by omega)
                    have htk : w0.take (k + 1) = w0.take k ++ [w0[k]] :=
                      (List.take_concat_get' _ _ _).symm
                    rw [htk, hbal_step] at hne0 ⊢
                    rcases hs with rfl | rfl <;>
                      (cases hwk : w0[k] <;> simp [hwk] at hne0 ⊢ <;> omega)
              have hdl_eq : w0.dropLast = w0.take (w0.length - 1) := List.dropLast_eq_take
              have hlast : w0.getLast (by simp [w0]) = !x := by
                have hb := congrArg bal hdropLast
                rw [hbal_step, hbal] at hb
                rcases Bool.eq_false_or_eq_true x with hx | hx
                · have hdl : 0 < (-1) * bal w0.dropLast := by
                    rw [hdl_eq]; exact hsign_pref (-1) (Or.inr rfl)
                      (by simp [bal, hx]) (w0.length - 1) (by omega) (by omega)
                  rcases Bool.eq_false_or_eq_true (w0.getLast (by simp [w0])) with hgl | hgl
                  · simp [hgl, hx] at hb ⊢; omega
                  · simp [hgl, hx] at hb ⊢
                · have hdl : 0 < bal w0.dropLast := by
                    simpa [hdl_eq] using hsign_pref 1 (Or.inl rfl)
                      (by simp [bal, hx]) (w0.length - 1) (by omega) (by omega)
                  rcases Bool.eq_false_or_eq_true (w0.getLast (by simp [w0])) with hgl | hgl
                  · simp [hgl, hx] at hb ⊢
                  · simp [hgl, hx] at hb ⊢; omega
              have hbal_mid : bal mid = 0 := by
                have hb := congrArg bal hw0_decomp
                rw [hbal, hlast, hbal_append, hbal_append] at hb
                rcases Bool.eq_false_or_eq_true x with hx | hx <;>
                  (dsimp only [bal] at hb ⊢; simp [hx] at hb; omega)
              have hmid_mem : mid ∈ example34Grammar.languageAt 0 :=
                ih mid hmid_len hmid_ne hbal_mid
              change w0 ∈ example34Grammar.languageAt 0
              rw [hw0_decomp, hlast, List.append_assoc]
              rcases Bool.eq_false_or_eq_true x with hx | hx
              · simp only [hx, Bool.not_true]
                have h3 : mid ++ [false] ∈ example34Grammar.languageAt 3 :=
                  ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar])
                    hmid_mem hmemA
                exact ContextFreeGrammar.mem_languageAt_of_binary_rule
                  (g := example34Grammar) (B := 2) (C := 3)
                  (by simp [example34Grammar]) hmemB h3
              · simp only [hx, Bool.not_false]
                have h4 : mid ++ [true] ∈ example34Grammar.languageAt 4 :=
                  ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar])
                    hmid_mem hmemB
                exact ContextFreeGrammar.mem_languageAt_of_binary_rule
                  (g := example34Grammar) (B := 1) (C := 4)
                  (by simp [example34Grammar]) hmemA h4
  intro w ⟨hne, hcnt⟩
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  exact haux w.length w le_rfl hne (by simp [bal, hcnt])

/-- Non-vacuity witness for Theorem 3.3: `example34Grammar` is a reduced CNF grammar deriving
`[false, true]` from its start symbol `0`, together with a matching walk in its transition diagram
$H_\Gamma$ from `0` to `Z` of label $\langle ab, e \rangle$. -/
theorem theorem33_nonvacuous :
    example34Grammar.IsCNF ∧
    example34Grammar.IsReduced ∧
    [false, true] ∈ example34Grammar.languageAt 0 ∧
    ∃ π : ArrowWalk (DiagramArc example34Grammar) (.some 0) .none,
      ArrowWalk.prodLabel (diagramLabel example34Grammar) π = mkU [false, true] 1 := by
  have h1 : [false] ∈ example34Grammar.languageAt 1 :=
    ContextFreeGrammar.mem_languageAt_of_terminal_rule (by simp [example34Grammar])
  have h2 : [true] ∈ example34Grammar.languageAt 2 :=
    ContextFreeGrammar.mem_languageAt_of_terminal_rule (by simp [example34Grammar])
  have hmem : [false, true] ∈ example34Grammar.languageAt 0 :=
    ContextFreeGrammar.mem_languageAt_of_binary_rule (by simp [example34Grammar]) h1 h2
  exact ⟨example34Grammar_isCNF, example34Grammar_isReduced, hmem,
    (mem_languageAt_iff_exists_walk example34Grammar_isCNF.isWeakCNF 0 [false, true]).mp hmem⟩

end Papers.arxiv_2602_18305
