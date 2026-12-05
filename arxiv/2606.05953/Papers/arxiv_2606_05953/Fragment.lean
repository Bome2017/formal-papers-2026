module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joseph Vidal-Rosset,
"A Proof in Coq that Core Logic is not Paraconsistent", arXiv:2606.05953 (2026-07-17),
https://arxiv.org/abs/2606.05953. Original paper copyright (c) 2026 Joseph Vidal-Rosset,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_05953.Defs

/-!
# Fragment $\mathcal{F}$ of Core Logic: Derivations, Strict Witnesses, and Valuation Semantics

Direct sequent derivations in the monotone-pool calculus `CoreDerivable` (including modus ponens,
ex-contradictione conditional in $\mathcal{F}_{\mathbb{C}}$, Belnap's positive paradox,
implication identity, inconsistency, and the derived rules `DNS.1` and `DNS.2`), zero-dilution
positive derivations in Tennant's strict set-based calculus `StrictCoreDerivable` (plus
impossibility of negated succedents in the five-rule strict atomic fragment), and Boolean and
nonlogical-falsum valuation semantics yielding a semantic proof of `DNS.1` invertibility,
underivability of $\lnot A \vdash A \to B$ in $\mathcal{F}_{\mathbf{M}}$ (hence
$\mathbb{C} \not\subseteq \mathbf{M}$), and consistency of $\mathcal{F}_{\mathbf{M}}$ and
$\mathcal{F}_{\mathbb{C}}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05953.modus_ponens_derivable`, `neg_imp_derivable_core`,
  `belnap_paradox_derivable`, `imp_id_derivable`, `absurdity_derivable`, `absurdity_core`, `dns1`,
  `dns1_in_fragment`, `dns2`, `dns2_instantiated`, `dns2_collision_core`,
  `dns2_claim2_collision_core`: monotone-pool derivations in $\mathcal{F}_{\mathbf{M}}$ and
  $\mathcal{F}_{\mathbb{C}}$.
* `Papers.arxiv_2606_05953.strict_modus_ponens`, `strict_belnap_paradox`, `strict_imp_id`,
  `strict_imp_self`, `strict_absurdity`, `strict_neg_imp_core`, `strict_dns1_disjoint_of_id`,
  `strict_dns1_disjoint_var`, `strict_dns2_collision_core`,
  `not_strictCoreDerivable_neg_succedent`: zero-dilution derivations and negated-succedent barrier
  in Tennant's strict calculus.
* `Papers.arxiv_2606_05953.CoreFormula.eval`, `CoreFormula.boolEval`,
  `CoreFormula.SequentValid`, `CoreFormula.boolSequentValid`: parametric negation-value and
  Boolean valuation semantics for sequents in fragment $\mathcal{F}$.
* `Papers.arxiv_2606_05953.CoreDeriv.sound_bool`, `CoreDeriv.sound_minimal_botVal`,
  `CoreDerivable.sound_bool`, `CoreDerivable.sound_minimal_botVal`,
  `StrictCoreDerivable.sound_bool`, `CoreFormula.dns1_sequentValid_iff`,
  `not_coreDerivable_neg_imp_minimal`, `not_strictCoreDerivable_neg_imp_minimal`,
  `not_coreDerivable_nil_none`, `not_coreDerivable_var_ne`: soundness, Quine's semantic
  equivalence for `DNS.1`, separation $\mathbb{C} \not\subseteq \mathbf{M}$, and consistency.

## Source correspondence

* `core_logic_is_not_paraconsistent.tex`: `modus_ponens_derivable`,
  `neg_imp_derivable_core`, `strict_modus_ponens`, `strict_neg_imp_core`,
  `not_coreDerivable_neg_imp_minimal`, `not_strictCoreDerivable_neg_imp_minimal`.
* `core_logic_is_not_paraconsistent.tex`:
  `belnap_paradox_derivable`, `strict_belnap_paradox`.
* `core_logic_is_not_paraconsistent.tex`
  (`\label{sec:rules}`, `\label{app:coq}` Block B): `absurdity_derivable`,
  `absurdity_core`, `dns1`, `dns1_in_fragment`, `dns2`, `dns2_instantiated`,
  `dns2_collision_core`, `strict_dns1_disjoint_of_id`, `strict_dns1_disjoint_var`,
  `strict_dns2_collision_core`.
* `core_logic_is_not_paraconsistent.tex`: `strict_imp_self`, `imp_id_derivable`,
  `strict_imp_id`, `not_strictCoreDerivable_neg_succedent`, `CoreFormula.eval`,
  `CoreFormula.boolEval`, `CoreFormula.SequentValid`, `CoreFormula.boolSequentValid`,
  `CoreDeriv.sound_bool`, `CoreDeriv.sound_minimal_botVal`, `CoreFormula.dns1_sequentValid_iff`.
* `core_logic_is_not_paraconsistent.tex`: `dns2_claim2_collision_core`,
  `not_coreDerivable_nil_none`, `not_coreDerivable_var_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05953

universe u

/-! ### Monotone-Pool Derivations -/

section MonotoneDerivations

variable {α : Type u}

/-- Modus ponens `φ → ψ, φ ⊢ ψ` is derivable in both readings of $\mathcal{F}$. -/
theorem modus_ponens_derivable {r : CoreReading} (φ ψ : CoreFormula α) :
    CoreDerivable r [φ.impl ψ, φ] (some ψ) :=
  .impL φ ψ List.mem_cons_self
    (.ax r (List.mem_cons_of_mem _ List.mem_cons_self))
    (.ax r List.mem_cons_self)

/-- Ex-contradictione conditional `¬φ ⊢ φ → ψ` is derivable in $\mathcal{F}_{\mathbb{C}}$ via
$R\to_{\mathbb{C}}$. -/
theorem neg_imp_derivable_core (φ ψ : CoreFormula α) :
    CoreDerivable .core [φ.neg] (some (φ.impl ψ)) :=
  .impRCore φ ψ
    (.negL φ (List.mem_cons_of_mem _ List.mem_cons_self) (.ax .core List.mem_cons_self))

/-- Positive paradox of relevance `ψ ⊢ φ → ψ` is derivable in both readings of $\mathcal{F}$
by vacuous implication introduction. -/
theorem belnap_paradox_derivable {r : CoreReading} (φ ψ : CoreFormula α) :
    CoreDerivable r [ψ] (some (φ.impl ψ)) :=
  .impR φ ψ (.ax r (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Implication identity `φ → ψ ⊢ φ → ψ` is derivable in both readings of $\mathcal{F}$ via
$L\to$ followed by $R\to$. -/
theorem imp_id_derivable {r : CoreReading} (φ ψ : CoreFormula α) :
    CoreDerivable r [φ.impl ψ] (some (φ.impl ψ)) :=
  .impR φ ψ (.impL φ ψ (List.mem_cons_of_mem _ List.mem_cons_self)
    (.ax r List.mem_cons_self) (.ax r List.mem_cons_self))

/-- Inconsistency sequent `φ, ¬φ ⊢` is derivable in both readings of $\mathcal{F}$. -/
theorem absurdity_derivable {r : CoreReading} (φ : CoreFormula α) :
    CoreDerivable r [φ, φ.neg] none :=
  .negL φ (List.mem_cons_of_mem _ List.mem_cons_self) (.ax r List.mem_cons_self)

/-- Atomic inconsistency sequent `var a, ¬(var a) ⊢` in $\mathcal{F}_{\mathbb{C}}$. -/
theorem absurdity_core (a : α) :
    CoreDerivable .core [.var a, (CoreFormula.var a).neg] none :=
  absurdity_derivable (.var a)

/-- General rule `DNS.1` in fragment $\mathcal{F}$: from `φ :: Δ ⊢ ψ`, derive
`((φ → ψ) → ψ) :: Δ ⊢ ψ` uniformly in reading `r`. -/
theorem dns1 {r : CoreReading} {φ ψ : CoreFormula α} {Δ : List (CoreFormula α)}
    (hd : CoreDerivable r (φ :: Δ) (some ψ)) :
    CoreDerivable r (((φ.impl ψ).impl ψ) :: Δ) (some ψ) :=
  .impL (φ.impl ψ) ψ List.mem_cons_self
    ((CoreDerivable.impR φ ψ hd).mono fun _ hχ ↦ List.mem_cons_of_mem _ hχ)
    (.ax r List.mem_cons_self)

/-- Atomic instance of `DNS.1` certified uniformly across both readings of $\mathcal{F}$. -/
theorem dns1_in_fragment (r : CoreReading) (a b : α)
    (hd : CoreDerivable r [.var a, (CoreFormula.var a).neg] (some (.var b))) :
    CoreDerivable r
      [(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg]
      (some (.var b)) :=
  dns1 hd

/-- General rule `DNS.2` in the Core reading $\mathcal{F}_{\mathbb{C}}$: from `φ :: Δ ⊢`,
derive `((φ → ψ) → ψ) :: Δ ⊢ ψ` via $R\to_{\mathbb{C}}$ and $L\to$. -/
theorem dns2 {φ : CoreFormula α} (ψ : CoreFormula α) {Δ : List (CoreFormula α)}
    (hd : CoreDerivable .core (φ :: Δ) none) :
    CoreDerivable .core (((φ.impl ψ).impl ψ) :: Δ) (some ψ) :=
  .impL (φ.impl ψ) ψ List.mem_cons_self
    ((CoreDerivable.impRCore φ ψ hd).mono fun _ hχ ↦ List.mem_cons_of_mem _ hχ)
    (.ax .core List.mem_cons_self)

/-- Atomic instance of `DNS.2` in $\mathcal{F}_{\mathbb{C}}$. -/
theorem dns2_instantiated (a b : α)
    (hd : CoreDerivable .core [.var a, (CoreFormula.var a).neg] none) :
    CoreDerivable .core
      [(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg]
      (some (.var b)) :=
  dns2 (.var b) hd

/-- Unconditional derivability in $\mathcal{F}_{\mathbb{C}}$ of the collision sequent
`(var a → var b) → var b, ¬(var a) ⊢ var b` via `absurdity_core` and `DNS.2`. -/
theorem dns2_collision_core (a b : α) :
    CoreDerivable .core
      [(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg]
      (some (.var b)) :=
  dns2_instantiated a b (absurdity_core a)

/-- Unconditional derivability in $\mathcal{F}_{\mathbb{C}}$ of the negated-conclusion collision
sequent `(var a → ¬(var b)) → ¬(var b), ¬(var a) ⊢ ¬(var b)` via `absurdity_core` and
`DNS.2`. -/
theorem dns2_claim2_collision_core (a b : α) :
    CoreDerivable .core
      [(((CoreFormula.var a).impl (CoreFormula.var b).neg).impl (CoreFormula.var b).neg),
        (CoreFormula.var a).neg]
      (some (CoreFormula.var b).neg) :=
  dns2 (CoreFormula.var b).neg (absurdity_core a)

end MonotoneDerivations

/-! ### Strict Set-Calculus Zero-Dilution Derivations -/

section StrictDerivations

variable {α : Type u}

private lemma insert_union_sdiff_self (φ ψ χ : CoreFormula α) :
    insert φ (({ψ} : Set (CoreFormula α)) ∪ (({χ} : Set (CoreFormula α)) \ {χ})) =
      {φ, ψ} := by
  simp only [sdiff_self, Set.bot_eq_empty, Set.union_empty]

private lemma pair_sdiff_right {φ ψ : CoreFormula α} (h : φ ≠ ψ) :
    ({φ, ψ} : Set (CoreFormula α)) \ {ψ} = {φ} := by
  ext χ
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hχ, hne⟩ ↦ hχ.resolve_right hne, fun hχ ↦ ⟨Or.inl hχ, hχ ▸ h⟩⟩

/-- Strict zero-dilution derivation of modus ponens `{var a → var b, var a} ⊢ var b` in both
readings of $\mathcal{F}$. -/
theorem strict_modus_ponens {r : CoreReading} (a b : α) :
    StrictCoreDerivable r {(CoreFormula.var a).impl (.var b), .var a} (some (.var b)) :=
  have hb : CoreFormula.var b ∈ ({CoreFormula.var b} : Set (CoreFormula α)) := rfl
  strictCoreDerivable_iff.mpr
    ⟨insert_union_sdiff_self ((CoreFormula.var a).impl (.var b)) (.var a) (.var b) ▸
      .impL hb (.ax r a) (.ax r b)⟩

/-- Strict zero-dilution derivation of `{var b} ⊢ var a → var b` for distinct atoms `a ≠ b` by
vacuous discharge in $R\to$. -/
theorem strict_belnap_paradox {r : CoreReading} {a b : α} (hab : a ≠ b) :
    StrictCoreDerivable r {.var b} (some ((CoreFormula.var a).impl (.var b))) := by
  have hctx : ({CoreFormula.var b} : Set (CoreFormula α)) \ {.var a} = {.var b} := by
    ext χ
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hχ hEq ↦ hab (CoreFormula.var.inj (hEq.symm.trans hχ))
  exact strictCoreDerivable_iff.mpr ⟨hctx ▸ .impR (.var a) (.ax r b)⟩

/-- Strict zero-dilution derivation of implication identity `{var a → var b} ⊢ var a → var b`
from atomic axioms via $L\to$ and effective discharge in $R\to$. -/
theorem strict_imp_id {r : CoreReading} (a b : α) :
    StrictCoreDerivable r {(CoreFormula.var a).impl (.var b)}
      (some ((CoreFormula.var a).impl (.var b))) :=
  let ⟨d⟩ := strictCoreDerivable_iff.mp (strict_modus_ponens (r := r) a b)
  strictCoreDerivable_iff.mpr
    ⟨pair_sdiff_right (φ := (CoreFormula.var a).impl (.var b)) (ψ := .var a) nofun ▸
      .impR (.var a) d⟩

/-- Strict base-case derivation `∅ ⊢ var a → var a` obtained by effective discharge of `var a`
from the atomic axiom `{var a} ⊢ var a`. -/
theorem strict_imp_self {r : CoreReading} (a : α) :
    StrictCoreDerivable r ∅ (some ((CoreFormula.var a).impl (.var a))) :=
  have hctx : ({CoreFormula.var a} : Set (CoreFormula α)) \ {.var a} = ∅ := sdiff_self
  strictCoreDerivable_iff.mpr ⟨hctx ▸ .impR (.var a) (.ax r a)⟩

/-- Strict zero-dilution derivation of `{¬(var a), var a} ⊢` in both readings of
$\mathcal{F}$. -/
theorem strict_absurdity {r : CoreReading} (a : α) :
    StrictCoreDerivable r {(CoreFormula.var a).neg, .var a} none :=
  strictCoreDerivable_iff.mpr ⟨.negL (.ax r a)⟩

/-- Strict zero-dilution derivation of `{¬(var a)} ⊢ var a → var b` in the Core reading
$\mathcal{F}_{\mathbb{C}}$ via $L\lnot$ and effective discharge in $R\to_{\mathbb{C}}$. -/
theorem strict_neg_imp_core (a b : α) :
    StrictCoreDerivable .core {(CoreFormula.var a).neg}
      (some ((CoreFormula.var a).impl (.var b))) :=
  have ha : CoreFormula.var a ∈ ({(CoreFormula.var a).neg, .var a} : Set (CoreFormula α)) :=
    Or.inr rfl
  strictCoreDerivable_iff.mpr
    ⟨pair_sdiff_right (φ := (CoreFormula.var a).neg) (ψ := .var a) nofun ▸
      .impRCore (.var b) ha (.negL (.ax .core a))⟩

/-- Strict `DNS.1` for disjoint contexts assuming the strict identity `{ψ} ⊢ ψ`: whenever
`φ ∉ Δ`, a strict derivation of `insert φ Δ ⊢ ψ` yields `insert ((φ → ψ) → ψ) Δ ⊢ ψ`. -/
theorem strict_dns1_disjoint_of_id {r : CoreReading} {φ ψ : CoreFormula α}
    {Δ : Set (CoreFormula α)} (hdisj : φ ∉ Δ)
    (hid : StrictCoreDerivable r {ψ} (some ψ))
    (hd : StrictCoreDerivable r (insert φ Δ) (some ψ)) :
    StrictCoreDerivable r (insert ((φ.impl ψ).impl ψ) Δ) (some ψ) := by
  rcases strictCoreDerivable_iff.mp hid with ⟨d_id⟩
  rcases strictCoreDerivable_iff.mp hd with ⟨d⟩
  have hψ : ψ ∈ ({ψ} : Set (CoreFormula α)) := Set.mem_singleton ψ
  have hsub : (insert φ Δ) \ {φ} = Δ := by
    ext χ
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hχ, hne⟩ ↦ hχ.resolve_left hne,
      fun hχ ↦ ⟨Or.inr hχ, fun hEq ↦ hdisj (hEq ▸ hχ)⟩⟩
  have hctx :
      insert ((φ.impl ψ).impl ψ)
        (((insert φ Δ) \ {φ}) ∪ (({ψ} : Set (CoreFormula α)) \ {ψ})) =
        insert ((φ.impl ψ).impl ψ) Δ := by
    rw [hsub, sdiff_self, Set.bot_eq_empty, Set.union_empty]
  exact strictCoreDerivable_iff.mpr ⟨hctx ▸ .impL hψ (.impR φ d) d_id⟩

/-- Atomic specialization of strict disjoint `DNS.1`: whenever `φ ∉ Δ`, a strict derivation
of `insert φ Δ ⊢ var b` yields `insert ((φ → var b) → var b) Δ ⊢ var b`. -/
theorem strict_dns1_disjoint_var {r : CoreReading} {φ : CoreFormula α} {b : α}
    {Δ : Set (CoreFormula α)} (hdisj : φ ∉ Δ)
    (hd : StrictCoreDerivable r (insert φ Δ) (some (.var b))) :
    StrictCoreDerivable r (insert ((φ.impl (.var b)).impl (.var b)) Δ) (some (.var b)) :=
  strict_dns1_disjoint_of_id hdisj (strictCoreDerivable_iff.mpr ⟨.ax r b⟩) hd

/-- Strict zero-dilution derivation in $\mathcal{F}_{\mathbb{C}}$ of the `DNS.2` collision
sequent `{(var a → var b) → var b, ¬(var a)} ⊢ var b`. -/
theorem strict_dns2_collision_core (a b : α) :
    StrictCoreDerivable .core
      {(((CoreFormula.var a).impl (.var b)).impl (.var b)), (CoreFormula.var a).neg}
      (some (.var b)) :=
  let ⟨d₁⟩ := strictCoreDerivable_iff.mp (strict_neg_imp_core a b)
  have hb : CoreFormula.var b ∈ ({CoreFormula.var b} : Set (CoreFormula α)) := rfl
  strictCoreDerivable_iff.mpr
    ⟨insert_union_sdiff_self (((CoreFormula.var a).impl (.var b)).impl (.var b))
        (CoreFormula.var a).neg (.var b) ▸
      .impL hb d₁ (.ax .core b)⟩

private lemma strictCoreDeriv_ne_neg {r : CoreReading} {Δ : Set (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : StrictCoreDeriv r Δ C) :
    ∀ χ : CoreFormula α, C ≠ some χ.neg := by
  induction d with
  | ax _ _ | negL _ | impR _ _ | impRCore _ _ _ => intro χ; simp
  | impL _ _ _ _ ih₂ => exact ih₂

/-- No strict derivation in the five-rule atomic calculus has a negated formula `some χ.neg` as
succedent, since axioms are atomic and fragment $\mathcal{F}$ has no right-negation rule. -/
theorem not_strictCoreDerivable_neg_succedent {r : CoreReading} {Δ : Set (CoreFormula α)}
    (χ : CoreFormula α) : ¬ StrictCoreDerivable r Δ (some χ.neg) := by
  intro hd
  rcases strictCoreDerivable_iff.mp hd with ⟨d⟩
  exact strictCoreDeriv_ne_neg d χ rfl

end StrictDerivations

/-! ### Boolean and Nonlogical-Falsum Valuation Semantics -/

namespace CoreFormula

section Semantics

variable {α : Type u}

/-- Parametric truth-value evaluation of a `CoreFormula` relative to an interpretation
`negVal : Bool → Bool` of negation and an atomic valuation `v : α → Bool`. -/
def eval (negVal : Bool → Bool) (v : α → Bool) : CoreFormula α → Bool
  | var a => v a
  | neg φ => negVal (eval negVal v φ)
  | impl φ ψ => !eval negVal v φ || eval negVal v ψ

/-- Definitional expansion of `CoreFormula.eval`. -/
lemma eval_def (negVal : Bool → Bool) (v : α → Bool) (φ : CoreFormula α) :
    φ.eval negVal v = match φ with
      | var a => v a
      | neg ψ => negVal (ψ.eval negVal v)
      | impl φ₁ φ₂ => !φ₁.eval negVal v || φ₂.eval negVal v := by
  cases φ <;> rfl

@[simp, grind =] theorem eval_var (negVal : Bool → Bool) (v : α → Bool) (a : α) :
    (var a).eval negVal v = v a := by rfl

@[simp, grind =] theorem eval_neg (negVal : Bool → Bool) (v : α → Bool) (φ : CoreFormula α) :
    φ.neg.eval negVal v = negVal (φ.eval negVal v) := by rfl

@[simp, grind =] theorem eval_impl (negVal : Bool → Bool) (v : α → Bool) (φ ψ : CoreFormula α) :
    (φ.impl ψ).eval negVal v = (!φ.eval negVal v || ψ.eval negVal v) := by rfl

/-- Classical two-valued Boolean evaluation of a `CoreFormula` under valuation `v`. -/
def boolEval (v : α → Bool) (φ : CoreFormula α) : Bool :=
  φ.eval Bool.not v

/-- Definitional expansion of `CoreFormula.boolEval`. -/
lemma boolEval_def (v : α → Bool) (φ : CoreFormula α) :
    φ.boolEval v = φ.eval Bool.not v := by rfl

@[simp, grind =] theorem boolEval_var (v : α → Bool) (a : α) :
    (var a).boolEval v = v a := by rfl

@[simp, grind =] theorem boolEval_neg (v : α → Bool) (φ : CoreFormula α) :
    φ.neg.boolEval v = !φ.boolEval v := by rfl

@[simp, grind =] theorem boolEval_impl (v : α → Bool) (φ ψ : CoreFormula α) :
    (φ.impl ψ).boolEval v = (!φ.boolEval v || ψ.boolEval v) := by rfl

/-- Sequent validity of `Γ ⊢ C` under parametric negation `negVal` and empty-succedent value
`botVal`: every valuation making all formulas in `Γ` true evaluates `C` (or `botVal` when
`C = none`) to `true`. -/
def SequentValid (negVal : Bool → Bool) (botVal : Bool) (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) : Prop :=
  ∀ v : α → Bool,
    (∀ φ ∈ Γ, φ.eval negVal v = true) → C.elim botVal (fun ψ ↦ ψ.eval negVal v) = true

/-- Definitional expansion of `CoreFormula.SequentValid`. -/
lemma sequentValid_def (negVal : Bool → Bool) (botVal : Bool) (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) :
    SequentValid negVal botVal Γ C =
      (∀ v : α → Bool,
        (∀ φ ∈ Γ, φ.eval negVal v = true) → C.elim botVal (fun ψ ↦ ψ.eval negVal v) = true) :=
  by rfl

@[simp, grind =] theorem sequentValid_iff {negVal : Bool → Bool} {botVal : Bool}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} :
    SequentValid negVal botVal Γ C ↔
      ∀ v : α → Bool,
        (∀ φ ∈ Γ, φ.eval negVal v = true) → C.elim botVal (fun ψ ↦ ψ.eval negVal v) = true := by
  exact Iff.rfl

/-- Classical Boolean validity of the sequent `Γ ⊢ C`, instantiating `negVal = Bool.not` and
`botVal = false`. -/
def boolSequentValid (Γ : List (CoreFormula α)) (C : Option (CoreFormula α)) : Prop :=
  SequentValid Bool.not false Γ C

/-- Definitional expansion of `CoreFormula.boolSequentValid`. -/
lemma boolSequentValid_def (Γ : List (CoreFormula α)) (C : Option (CoreFormula α)) :
    boolSequentValid Γ C = SequentValid Bool.not false Γ C := by rfl

@[simp, grind =] theorem boolSequentValid_iff {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} :
    boolSequentValid Γ C ↔
      ∀ v : α → Bool,
        (∀ φ ∈ Γ, φ.eval Bool.not v = true) →
          C.elim false (fun ψ ↦ ψ.eval Bool.not v) = true := by
  exact Iff.rfl

/-- Semantic truth-table equivalence for `DNS.1` (Quine's truth-value case split): for every
`negVal` and `botVal`, `(φ :: Δ) ⊢ ψ` is valid if and only if `(((φ → ψ) → ψ) :: Δ) ⊢ ψ` is
valid. -/
theorem dns1_sequentValid_iff {negVal : Bool → Bool} {botVal : Bool}
    {φ ψ : CoreFormula α} {Δ : List (CoreFormula α)} :
    SequentValid negVal botVal (φ :: Δ) (some ψ) ↔
      SequentValid negVal botVal (((φ.impl ψ).impl ψ) :: Δ) (some ψ) := by
  simp only [sequentValid_iff, List.mem_cons, forall_eq_or_imp, Option.elim_some, eval_impl]
  constructor <;> intro h v ⟨hprem, hΔ⟩
  · by_cases hb : ψ.eval negVal v = true
    · exact hb
    · apply h v ⟨?_, hΔ⟩
      cases ha : φ.eval negVal v <;> simp_all
  · by_cases hb : ψ.eval negVal v = true
    · exact hb
    · apply h v ⟨?_, hΔ⟩
      cases ha : φ.eval negVal v <;> simp_all

end Semantics

end CoreFormula

/-! ### Soundness, Separation, and Consistency -/

section Soundness

variable {α : Type u}

/-- Soundness of `CoreDeriv` with respect to classical Boolean truth tables across both
readings $\mathcal{F}_{\mathbf{M}}$ and $\mathcal{F}_{\mathbb{C}}$. -/
theorem CoreDeriv.sound_bool {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreDeriv r Γ C) :
    CoreFormula.boolSequentValid Γ C := by
  rw [CoreFormula.boolSequentValid_iff]
  induction d with
  | ax _ h =>
    intro v hv
    exact hv _ h
  | negL φ h _ ih =>
    intro v hv
    have hneg : (!φ.eval Bool.not v) = true := hv _ h
    have hφ : φ.eval Bool.not v = true := ih v hv
    simp only [hφ, Bool.not_true, Bool.false_eq_true] at hneg
  | impR φ ψ _ ih =>
    intro v hv
    simp only [Option.elim_some, CoreFormula.eval_impl]
    by_cases hφ : φ.eval Bool.not v = true
    · have hψ : ψ.eval Bool.not v = true := by
        apply ih v
        intro χ hχ
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · exact hv _ hχ
      simp only [hψ, Bool.or_true]
    · have hfalse : φ.eval Bool.not v = false := Bool.eq_false_iff.mpr hφ
      simp only [hfalse, Bool.not_false, Bool.true_or]
  | impL φ ψ h _ _ ih₁ ih₂ =>
    intro v hv
    have himp : (!φ.eval Bool.not v || ψ.eval Bool.not v) = true := hv _ h
    have hφ : φ.eval Bool.not v = true := ih₁ v hv
    simp only [hφ, Bool.not_true, Bool.false_or] at himp
    apply ih₂ v
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact himp
    · exact hv _ hχ
  | impRCore φ ψ _ ih =>
    intro v hv
    simp only [Option.elim_some, CoreFormula.eval_impl]
    by_cases hφ : φ.eval Bool.not v = true
    · have hbot : false = true := by
        apply ih v
        intro χ hχ
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · exact hv _ hχ
      cases hbot
    · have hfalse : φ.eval Bool.not v = false := Bool.eq_false_iff.mpr hφ
      simp only [hfalse, Bool.not_false, Bool.true_or]

private lemma coreDeriv_sound_minimal_aux {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreDeriv r Γ C) (hr : r = .minimal)
    (botVal : Bool) :
    CoreFormula.SequentValid (fun x ↦ !x || botVal) botVal Γ C := by
  rw [CoreFormula.sequentValid_iff]
  induction d with
  | ax _ h =>
    intro v hv
    exact hv _ h
  | negL φ h _ ih =>
    intro v hv
    have hneg : (!φ.eval (fun x ↦ !x || botVal) v || botVal) = true := hv _ h
    have hφ : φ.eval (fun x ↦ !x || botVal) v = true := ih hr v hv
    simp only [Option.elim_none]
    simp only [hφ, Bool.not_true, Bool.false_or] at hneg
    exact hneg
  | impR φ ψ _ ih =>
    intro v hv
    simp only [Option.elim_some, CoreFormula.eval_impl]
    by_cases hφ : φ.eval (fun x ↦ !x || botVal) v = true
    · have hψ : ψ.eval (fun x ↦ !x || botVal) v = true := by
        apply ih hr v
        intro χ hχ
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · exact hv _ hχ
      simp only [hψ, Bool.or_true]
    · have hfalse : φ.eval (fun x ↦ !x || botVal) v = false := Bool.eq_false_iff.mpr hφ
      simp only [hfalse, Bool.not_false, Bool.true_or]
  | impL φ ψ h _ _ ih₁ ih₂ =>
    intro v hv
    have himp :
        (!φ.eval (fun x ↦ !x || botVal) v || ψ.eval (fun x ↦ !x || botVal) v) = true :=
      hv _ h
    have hφ : φ.eval (fun x ↦ !x || botVal) v = true := ih₁ hr v hv
    simp only [hφ, Bool.not_true, Bool.false_or] at himp
    apply ih₂ hr v
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact himp
    · exact hv _ hχ
  | impRCore _ _ _ => cases hr

/-- Soundness of the minimal reading $\mathcal{F}_{\mathbf{M}}$ with respect to any Boolean
value `botVal : Bool` assigned to falsum (treating $\bot$ as a nonlogical constant). -/
theorem CoreDeriv.sound_minimal_botVal (botVal : Bool) {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreDeriv .minimal Γ C) :
    CoreFormula.SequentValid (fun x ↦ !x || botVal) botVal Γ C :=
  coreDeriv_sound_minimal_aux d rfl botVal

/-- Soundness of `CoreDerivable` with respect to classical Boolean truth tables. -/
theorem CoreDerivable.sound_bool {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : CoreDerivable r Γ C) :
    CoreFormula.boolSequentValid Γ C :=
  let ⟨d⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd
  d.sound_bool

/-- Soundness of `CoreDerivable .minimal` for any nonlogical falsum truth value `botVal`. -/
theorem CoreDerivable.sound_minimal_botVal (botVal : Bool) {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : CoreDerivable .minimal Γ C) :
    CoreFormula.SequentValid (fun x ↦ !x || botVal) botVal Γ C :=
  let ⟨d⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd
  d.sound_minimal_botVal botVal

/-- Soundness of `StrictCoreDerivable` with respect to classical Boolean truth tables. -/
theorem StrictCoreDerivable.sound_bool {r : CoreReading} {Δ : Set (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : StrictCoreDerivable r Δ C) :
    ∀ v : α → Bool,
      (∀ φ ∈ Δ, φ.boolEval v = true) → C.elim false (fun ψ ↦ ψ.boolEval v) = true := by
  rcases strictCoreDerivable_iff.mp hd with ⟨d⟩
  clear hd
  induction d with
  | ax _ a =>
    intro v hv
    exact hv _ rfl
  | @negL _ Δ₀ φ₀ _ ih =>
    intro v hv
    have hneg : φ₀.neg.boolEval v = true := hv _ (Set.mem_insert _ _)
    have hφ : φ₀.boolEval v = true := ih v fun χ hχ ↦ hv _ (Set.mem_insert_of_mem _ hχ)
    rw [CoreFormula.boolEval_neg, hφ] at hneg
    cases hneg
  | @impR _ Δ₀ φ₀ ψ₀ _ ih =>
    intro v hv
    simp only [Option.elim_some, CoreFormula.boolEval_impl]
    by_cases hφ : φ₀.boolEval v = true
    · have hψ : ψ₀.boolEval v = true := by
        apply ih v
        intro χ hχ
        classical
        by_cases hEq : χ = φ₀
        · exact hEq ▸ hφ
        · exact hv _ ⟨hχ, hEq⟩
      simp only [hψ, Bool.or_true]
    · have hfalse : φ₀.boolEval v = false := Bool.eq_false_iff.mpr hφ
      simp only [hfalse, Bool.not_false, Bool.true_or]
  | @impL _ Δ₀ Γ₀ φ₀ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro v hv
    have himp : (φ₀.impl ψ₀).boolEval v = true := hv _ (Set.mem_insert _ _)
    have hφ : φ₀.boolEval v = true :=
      ih₁ v fun χ hχ ↦ hv _ (Set.mem_insert_of_mem _ (Or.inl hχ))
    rw [CoreFormula.boolEval_impl, hφ] at himp
    have hψ : ψ₀.boolEval v = true := by simpa only [Bool.not_true, Bool.false_or] using himp
    apply ih₂ v
    intro χ hχ
    classical
    by_cases hEq : χ = ψ₀
    · exact hEq ▸ hψ
    · exact hv _ (Set.mem_insert_of_mem _ (Or.inr ⟨hχ, hEq⟩))
  | @impRCore Δ₀ φ₀ ψ₀ _ _ ih =>
    intro v hv
    simp only [Option.elim_some, CoreFormula.boolEval_impl]
    by_cases hφ : φ₀.boolEval v = true
    · have hbot : false = true := by
        apply ih v
        intro χ hχ
        classical
        by_cases hEq : χ = φ₀
        · exact hEq ▸ hφ
        · exact hv _ ⟨hχ, hEq⟩
      cases hbot
    · have hfalse : φ₀.boolEval v = false := Bool.eq_false_iff.mpr hφ
      simp only [hfalse, Bool.not_false, Bool.true_or]

/-- Non-derivability of `¬(var a) ⊢ var a → var b` for distinct atoms `a ≠ b` in the minimal
reading $\mathcal{F}_{\mathbf{M}}$, witnessing $\mathbb{C} \not\subseteq \mathbf{M}$ via
`sound_minimal_botVal` at `botVal = true`. -/
theorem not_coreDerivable_neg_imp_minimal {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable .minimal [(CoreFormula.var a).neg]
      (some ((CoreFormula.var a).impl (.var b))) := by
  intro hd
  classical
  let v : α → Bool := fun x ↦ decide (x = a)
  have hsound := (hd.sound_minimal_botVal true) v (fun φ hφ ↦ by
    rcases List.mem_singleton.mp hφ with rfl
    simp only [CoreFormula.eval_neg, Bool.or_true])
  simp only [Option.elim_some, CoreFormula.eval_impl, CoreFormula.eval_var, v,
    decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hsound
  exact hab hsound.symm

/-- Non-derivability of `{¬(var a)} ⊢ var a → var b` for distinct atoms `a ≠ b` in the strict
minimal calculus. -/
theorem not_strictCoreDerivable_neg_imp_minimal {a b : α} (hab : a ≠ b) :
    ¬ StrictCoreDerivable .minimal {(CoreFormula.var a).neg}
      (some ((CoreFormula.var a).impl (.var b))) := by
  intro hd
  exact not_coreDerivable_neg_imp_minimal hab
    (hd.toCoreDerivable [(CoreFormula.var a).neg] fun _ h ↦ List.mem_singleton.mpr h)

/-- Consistency of fragment $\mathcal{F}$: the empty sequent `[] ⊢` is underivable in both
$\mathcal{F}_{\mathbf{M}}$ and $\mathcal{F}_{\mathbb{C}}$. -/
theorem not_coreDerivable_nil_none (r : CoreReading) :
    ¬ CoreDerivable r ([] : List (CoreFormula α)) none := by
  intro hd
  have hsound := hd.sound_bool (fun _ ↦ false) (fun _ h ↦ by cases h)
  cases hsound

/-- No atomic variable `var b` is derivable from a distinct atomic variable `var a` in either
reading of fragment $\mathcal{F}$. -/
theorem not_coreDerivable_var_ne (r : CoreReading) {a b : α} (hab : a ≠ b) :
    ¬ CoreDerivable r [.var a] (some (.var b)) := by
  intro hd
  classical
  let v : α → Bool := fun x ↦ decide (x = a)
  have hsound := hd.sound_bool v (fun φ hφ ↦ by
    rcases List.mem_singleton.mp hφ with rfl
    simp only [CoreFormula.eval_var, v, decide_true])
  simp only [Option.elim_some, CoreFormula.eval_var, v, decide_eq_true_eq] at hsound
  exact hab hsound.symm

end Soundness

end Papers.arxiv_2606_05953
