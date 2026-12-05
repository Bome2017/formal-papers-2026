module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liron Cohen, Tomer Samara,
   "Evidence-Tracked Tape Semantics for Probabilistic Computation", arXiv:2605.07259,
   https://arxiv.org/abs/2605.07259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_07259.Background
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Random-Tape Semantics, Expectation Extraction, and Tape-Map Transport

This module formalizes Sections 3.1, 3.2, and 3.4 of Liron Cohen and Tomer Samara,
*Evidence-Tracked Tape Semantics for Probabilistic Computation* (`arXiv:2605.07259`), together
with the corresponding proofs from the Appendix, under standard Lean axioms.

Probabilistic programs are modeled intensionally via the measurable partial reader monad `TapeM R`
over a measurable space `(R, Σ)` of random tapes, valued in divergence-extended discrete outcome
spaces `WithDiv X`. Quantitative assertions take values in the complete Heyting algebra
`OmegaR R := R → unitInterval` of tape-indexed Gödel truth values, equipped with the weakest
partial-correctness modality `tapeModality`. Restricting to measurable truth values `OmegaMeas R`
supports numeric expectation extraction `expectExtract ρ`, pushforward outcome subdistributions
`tapeLaw ρ m`, and contravariant proof-relevant transport along realizable measurable tape maps.

## Main declarations

* `Papers.«arxiv-2605.07259».TapeM` and `Papers.«arxiv-2605.07259».instCountableMonadTapeM`:
  measurable partial reader monad `M_R(X) = {m : R → X_⊥ | Measurable m}` with unit `TapeM.pure`,
  divergence `TapeM.bot`, functorial `TapeM.map`, and countable-outcome Kleisli `TapeM.bind`.
* `Papers.«arxiv-2605.07259».OmegaR`, `Papers.«arxiv-2605.07259».tapeModality`, and
  `Papers.«arxiv-2605.07259».tapeCountableMModality`: tape-indexed Gödel truth values
  `R → unitInterval` and the weakest partial-correctness `M`-modality.
* `Papers.«arxiv-2605.07259».tapeCore`, `Papers.«arxiv-2605.07259».efTape`,
  `Papers.«arxiv-2605.07259».liftConstOmega`, and `Papers.«arxiv-2605.07259».crispPost`:
  the random-tape monadic core, its induced evidenced frame `EF_tape` (forming a reflexive and
  transitive `IsPreorderEvidencedFrame` for any monadic combinatory algebra over `TapeM R`), and
  tape-invariant / crisp postconditions.
* `Papers.«arxiv-2605.07259».OmegaMeas`, `Papers.«arxiv-2605.07259».measurable_tapeModality`, and
  `Papers.«arxiv-2605.07259».tapeModalityMeas`: measurable tape truth values `Ω_meas ⊆ Ω_R`
  equipped with their pointwise bounded distributive lattice and Gödel `HeytingAlgebra` structure,
  closed under `tapeModality` over countable outcome spaces.
* `Papers.«arxiv-2605.07259».expectExtract`,
  `Papers.«arxiv-2605.07259».expectExtract_le_of_entails_efTape`,
  `Papers.«arxiv-2605.07259».exists_expectExtract_le_not_entails_efTape`, and
  `Papers.«arxiv-2605.07259».tapeLaw`: expectation extraction `E_ρ : Ω_meas → [0, 1]`, soundness
  and strict incompleteness of numeric extraction, pushforward outcome laws `μ_{c', c}`, missing
  divergence mass, and integral/countable-sum/event-probability characterizations.
* `Papers.«arxiv-2605.07259».reindexTapeM`, `Papers.«arxiv-2605.07259».reindexOmega`,
  `Papers.«arxiv-2605.07259».RealizesTapeMap`, `Papers.«arxiv-2605.07259».IsRealizableTapeMap`,
  `Papers.«arxiv-2605.07259».entails_efTape_of_realizesTapeMap`,
  `Papers.«arxiv-2605.07259».pushTapeMeasure`, and
  `Papers.«arxiv-2605.07259».expectExtract_reindexOmegaMeas`: precomposition reindexing along
  measurable tape maps, commutation with `tapeModality`, uniform evidence translation of
  entailments, and pushforward commutation with expectation extraction.

## Source correspondence

* `\label{subsec:random-tape-ef}` — `TapeM`, `OmegaR`, `tapeModality`, `liftConstOmega`,
  `crispPost`, `tapeModality_crispPost_apply`, and `entails_efTape_top_crispPost_iff`.
* `\label{lem:reader-monad}` — `instCountableMonadTapeM` (with Appendix proof of measurability of
  `TapeM.bind` via countable unions).
* `\label{lem:diamop-modality}` — `tapeCountableMModality`.
* `\label{def:ef-tape}` — `tapeCore`, `efTape`, `entails_efTape_iff`, and
  `instIsPreorderEvidencedFrameEfTape`.
* `\label{sec:bridge:extraction}` — `OmegaMeas`, `expectExtract`, `expectExtractPred`,
  `expectExtract_le_of_entails_efTape`, `exists_expectExtract_le_not_entails_efTape`, `tapeLaw`,
  `appLaw`, `tapeLaw_real_range_val_add_bot`, `coe_expectExtract_tapeModalityMeas_liftConst`,
  `coe_expectExtract_tapeModalityMeas_liftConst_eq_tsum`, and
  `coe_expectExtract_tapeModalityMeas_crispPost`.
* `\label{lem:diamond-meas}` — `measurable_tapeModality` and `tapeModalityMeas`.
* `\label{sec:tape:tmap}` — `reindexTapeM`, `reindexOmega`, `reindexOmegaMeas`, `reindexPred`,
  `reindexPredMeas`, `pushTapeMeasure`, and `expectExtract_le_of_entails_of_realizesTapeMap`.
* `\label{lem:kappa-commutes-modality}` — `reindexOmega_tapeModality` and
  `reindexOmegaMeas_tapeModalityMeas`.
* `\label{def:realizable-tapemap}` — `RealizesTapeMap` and `IsRealizableTapeMap`.
* `\label{thm:tapemap-entailment-transport}` — `entails_efTape_of_realizesTapeMap` and
  `IsRealizableTapeMap.exists_entails_efTape`.
* `\label{lem:extract-tape-pullback}` — `expectExtract_reindexOmegaMeas`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07259

open MeasureTheory
open scoped ENNReal

universe u v w z

/-! ### 1. Measurable partial reader monad `TapeM` -/

/-- A measurable partial tape computation consuming a random tape `r : R` and producing a
divergence-extended outcome in `WithDiv X` (`X_⊥ = X ⊎ {⊥}` with the discrete `σ`-algebra). -/
@[ext]
structure TapeM (R : Type u) [MeasurableSpace R] (X : Type v) : Type (max u v) where
  /-- Underlying deterministic evaluation function from tapes to divergence-extended outcomes. -/
  run : R → WithDiv X
  /-- Measurability of `run` from `(R, Σ)` to the discrete measurable space `WithDiv X`. -/
  measurable_run : Measurable run

namespace TapeM

section Basic

variable {R : Type u} [MeasurableSpace R] {X : Type v} {Y : Type w} {Z : Type z}

/-- Coercion of `m : TapeM R X` to its evaluation function `R → WithDiv X`. -/
instance instCoeFun : CoeFun (TapeM R X) (fun _ ↦ R → WithDiv X) := ⟨TapeM.run⟩

/-- Evaluation of `TapeM.mk f hf` at a tape `r`. -/
theorem mk_apply (f : R → WithDiv X) (hf : Measurable f) (r : R) :
    (TapeM.mk f hf : R → WithDiv X) r = f r := rfl

/-- Every `m : TapeM R X` is measurable as a function `R → WithDiv X`. -/
@[fun_prop]
theorem measurable (m : TapeM R X) : Measurable (m : R → WithDiv X) := m.measurable_run

/-- Constant tape computation returning a fixed outcome `z : WithDiv X` on every tape. -/
def ofWithDiv (z : WithDiv X) : TapeM R X where
  run _ := z
  measurable_run := by exact measurable_const

@[simp, grind =]
theorem ofWithDiv_apply (z : WithDiv X) (r : R) : (ofWithDiv z : TapeM R X) r = z := rfl

/-- Monadic unit `η_X(x)` returning the convergent outcome `WithDiv.val x` on every tape. -/
def pure (x : X) : TapeM R X where
  run _ := .val x
  measurable_run := by exact measurable_const

@[simp, grind =]
theorem pure_apply (x : X) (r : R) : (pure x : TapeM R X) r = .val x := rfl

/-- Nowhere-terminating tape computation returning `WithDiv.bot` on every tape. -/
def bot : TapeM R X where
  run _ := .bot
  measurable_run := by exact measurable_const

@[simp, grind =]
theorem bot_apply (r : R) : (bot : TapeM R X) r = .bot := rfl

/-- Default element of `TapeM R X`, given by the divergent computation `TapeM.bot`. -/
instance instInhabited : Inhabited (TapeM R X) := ⟨bot⟩

@[simp, grind =]
theorem default_eq_bot : (default : TapeM R X) = bot := rfl

/-- Functorial action mapping convergent outcomes via `g : X → Y` and preserving divergence. -/
def map (g : X → Y) (m : TapeM R X) : TapeM R Y where
  run r := WithDiv.map g (m r)
  measurable_run := by exact (WithDiv.measurable_map g).comp m.measurable

@[simp, grind =]
theorem map_apply (g : X → Y) (m : TapeM R X) (r : R) : m.map g r = WithDiv.map g (m r) := rfl

@[simp, grind =]
theorem map_id (m : TapeM R X) : m.map (id : X → X) = m := by ext r; simp

/-- Functorial composition law for `TapeM.map`. -/
theorem map_map (h : Y → Z) (g : X → Y) (m : TapeM R X) : (m.map g).map h = m.map (h ∘ g) := by
  ext r; simp

@[simp, grind =]
theorem map_pure (g : X → Y) (x : X) : (pure x : TapeM R X).map g = pure (g x) := by ext r; rfl

@[simp, grind =]
theorem map_bot (g : X → Y) : (bot : TapeM R X).map g = bot := by ext r; rfl

/-- Kleisli sequential composition threading the same random tape `r : R` through `m` and `f`,
over a countable intermediate outcome type `[Countable X]`. -/
def bind [Countable X] (m : TapeM R X) (f : X → TapeM R Y) : TapeM R Y where
  run r := match m r with
    | .bot => .bot
    | .val x => f x r
  measurable_run := by
    classical
    intro S _
    have hpre :
        (fun r : R ↦ match m.run r with | .bot => .bot | .val x => (f x).run r) ⁻¹' S =
          (if (.bot : WithDiv Y) ∈ S then m.run ⁻¹' {.bot} else ∅) ∪
            ⋃ x : X, (m.run ⁻¹' {.val x} ∩ (f x).run ⁻¹' S) := by
      ext r
      change (match m.run r with | .bot => .bot | .val x => (f x).run r) ∈ S ↔ _
      rcases hmr : m.run r with _ | x
      · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        split_ifs with hb
        · exact ⟨fun _ ↦ Or.inl hmr, fun _ ↦ hb⟩
        · refine ⟨fun h ↦ (hb h).elim, ?_⟩
          rintro (h0 | ⟨x, hx, _⟩)
          · exact h0.elim
          · rw [hmr] at hx; cases hx
      · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        refine ⟨fun hfx ↦ Or.inr ⟨x, hmr, hfx⟩, ?_⟩
        rintro (h0 | ⟨x', hx', hfx'⟩)
        · split_ifs at h0 with hb
          · rw [Set.mem_preimage, Set.mem_singleton_iff, hmr] at h0; cases h0
          · exact h0.elim
        · rw [hmr, WithDiv.val.injEq] at hx'
          exact hx' ▸ hfx'
    rw [hpre]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun x ↦ ?_)
    · split_ifs
      · exact m.measurable (trivial : MeasurableSet ({.bot} : Set (WithDiv X)))
      · exact MeasurableSet.empty
    · exact (m.measurable (trivial : MeasurableSet ({.val x} : Set (WithDiv X)))).inter
        ((f x).measurable (trivial : MeasurableSet S))

@[simp, grind =]
theorem bind_apply [Countable X] (m : TapeM R X) (f : X → TapeM R Y) (r : R) :
    m.bind f r = match m r with | .bot => .bot | .val x => f x r := rfl

/-- Evaluation of `TapeM.bind` at a tape where the first computation diverges. -/
theorem bind_of_eq_bot [Countable X] {m : TapeM R X} {r : R} (hr : m r = .bot)
    (f : X → TapeM R Y) : m.bind f r = .bot := by simp [hr]

/-- Evaluation of `TapeM.bind` at a tape where the first computation converges to `x`. -/
theorem bind_of_eq_val [Countable X] {m : TapeM R X} {r : R} {x : X} (hr : m r = .val x)
    (f : X → TapeM R Y) : m.bind f r = f x r := by simp [hr]

/-- Left unit law for `TapeM.bind`. -/
@[simp, grind =]
theorem pure_bind [Countable X] (x : X) (f : X → TapeM R Y) :
    (pure x : TapeM R X).bind f = f x := by ext r; rfl

/-- Left divergence-absorption law for `TapeM.bind`. -/
@[simp, grind =]
theorem bot_bind [Countable X] (f : X → TapeM R Y) : (bot : TapeM R X).bind f = bot := by
  ext r; rfl

/-- Right unit law for `TapeM.bind`. -/
@[simp, grind =]
theorem bind_pure [Countable X] (m : TapeM R X) : m.bind pure = m := by
  ext r; cases hmr : m r <;> simp [hmr]

/-- Associativity law for `TapeM.bind` across countable intermediate outcome types. -/
theorem bind_assoc [Countable X] [Countable Y]
    (m : TapeM R X) (f : X → TapeM R Y) (g : Y → TapeM R Z) :
    (m.bind f).bind g = m.bind (fun x ↦ (f x).bind g) := by
  ext r; cases hmr : m r <;> simp [hmr]

/-- Compatibility of `TapeM.map` with `TapeM.bind` and `TapeM.pure`. -/
theorem map_eq_bind_pure [Countable X] (g : X → Y) (m : TapeM R X) :
    m.map g = m.bind (fun x ↦ pure (g x)) := by
  ext r; cases hmr : m r <;> simp [hmr]

end Basic

/-- Compatibility of `TapeM.ofWithDiv` with `partialBind` on `Id`. -/
theorem ofWithDiv_partialBind {R : Type u} [MeasurableSpace R] {X Y : Type v} [Countable X]
    (z : WithDiv X) (f : X → WithDiv Y) :
    (ofWithDiv (partialBind (M := Id) z f) : TapeM R Y) =
      (ofWithDiv z : TapeM R X).bind (fun x ↦ ofWithDiv (f x)) := by
  ext r; cases z <;> rfl

end TapeM

/-- The measurable partial reader functor `TapeM R` forms a `CountableMonad` over any measurable
tape space `(R, Σ)`. -/
instance instCountableMonadTapeM (R : Type u) [MeasurableSpace R] :
    CountableMonad (TapeM.{u, v} R) where
  pure := TapeM.pure
  bind := TapeM.bind
  map := TapeM.map
  map_eq_bind_pure := by exact fun g m ↦ TapeM.map_eq_bind_pure g m
  pure_bind := by exact fun x f ↦ TapeM.pure_bind x f
  bind_pure := by exact fun m ↦ TapeM.bind_pure m
  bind_assoc := by exact fun m f g ↦ TapeM.bind_assoc m f g

@[simp, grind =]
theorem countableMonad_pure_tapeM {R : Type u} [MeasurableSpace R] {X : Type v} (x : X) :
    (CountableMonad.pure x : TapeM R X) = TapeM.pure x := rfl

@[simp, grind =]
theorem countableMonad_bind_tapeM {R : Type u} [MeasurableSpace R] {X Y : Type v} [Countable X]
    (m : TapeM R X) (f : X → TapeM R Y) : CountableMonad.bind m f = m.bind f := rfl

@[simp, grind =]
theorem countableMonad_map_tapeM {R : Type u} [MeasurableSpace R] {X Y : Type v}
    (g : X → Y) (m : TapeM R X) : CountableMonad.map g m = m.map g := rfl

/-! ### 2. Tape-indexed truth values `OmegaR`, `tapeModality`, and `efTape` -/

/-- The carrier `Ω_R := R → unitInterval` of tape-indexed Gödel quantitative truth values,
inheriting `Order.Frame` and `CompleteHeytingPrealgebra` pointwise from `unitInterval`. -/
abbrev OmegaR (R : Type u) : Type u := R → unitInterval

namespace OmegaR

section Helpers

variable {R : Type u}

/-- Pointwise order characterization on `OmegaR R`. -/
theorem le_iff {α β : OmegaR R} : α ≤ β ↔ ∀ r : R, α r ≤ β r := Pi.le_def

/-- Pointwise evaluation of `⊤` in `OmegaR R`. -/
theorem top_apply (r : R) : (⊤ : OmegaR R) r = 1 := rfl

/-- Pointwise evaluation of `⊥` in `OmegaR R`. -/
theorem bot_apply (r : R) : (⊥ : OmegaR R) r = 0 := rfl

/-- Pointwise evaluation of binary meet `⊓` in `OmegaR R`. -/
theorem inf_apply (α β : OmegaR R) (r : R) : (α ⊓ β) r = min (α r) (β r) := rfl

/-- Pointwise evaluation of binary join `⊔` in `OmegaR R`. -/
theorem sup_apply (α β : OmegaR R) (r : R) : (α ⊔ β) r = max (α r) (β r) := rfl

/-- Pointwise evaluation of Gödel Heyting implication `⇨` in `OmegaR R`. -/
theorem himp_apply (α β : OmegaR R) (r : R) :
    (α ⇨ β) r = if α r ≤ β r then 1 else β r := rfl

end Helpers

end OmegaR

section TapeModalityAndEF

variable {R : Type u} [MeasurableSpace R]

/-- Weakest partial-correctness tape modality `⟨⋄ x ← m⟩ ψ(x)` valued in `OmegaR R`, evaluating
to `0` when `m r = .bot` and to `ψ x r` when `m r = .val x`. -/
noncomputable def tapeModality {X : Type v} (m : TapeM R X) (ψ : X → OmegaR R) : OmegaR R :=
  fun r ↦ WithDiv.liftPred (fun x ↦ ψ x r) (m r)

/-- Defining equation for `tapeModality` via `WithDiv.liftPred`. -/
theorem tapeModality_def {X : Type v} (m : TapeM R X) (ψ : X → OmegaR R) :
    tapeModality m ψ = fun r ↦ WithDiv.liftPred (fun x ↦ ψ x r) (m r) := rfl

@[simp, grind =]
theorem tapeModality_apply {X : Type v} (m : TapeM R X) (ψ : X → OmegaR R) (r : R) :
    tapeModality m ψ r = WithDiv.liftPred (fun x ↦ ψ x r) (m r) := rfl

/-- On a tape `r` where `m r = .bot`, `tapeModality m ψ r` evaluates to `0`. -/
theorem tapeModality_of_eq_bot {X : Type v} {m : TapeM R X} {r : R} (hr : m r = .bot)
    (ψ : X → OmegaR R) : tapeModality m ψ r = 0 := by simp [hr]

/-- On a tape `r` where `m r = .val x`, `tapeModality m ψ r` evaluates to `ψ x r`. -/
theorem tapeModality_of_eq_val {X : Type v} {m : TapeM R X} {r : R} {x : X} (hr : m r = .val x)
    (ψ : X → OmegaR R) : tapeModality m ψ r = ψ x r := by simp [hr]

/-- Exact After-Return identity for `tapeModality` on `TapeM.pure`. -/
@[simp, grind =]
theorem tapeModality_pure {X : Type v} (x : X) (ψ : X → OmegaR R) :
    tapeModality (TapeM.pure x : TapeM R X) ψ = ψ x := by ext r; rfl

/-- Divergence law: `tapeModality` on `TapeM.bot` is identically `⊥`. -/
@[simp, grind =]
theorem tapeModality_bot {X : Type v} (ψ : X → OmegaR R) :
    tapeModality (TapeM.bot : TapeM R X) ψ = ⊥ := by ext r; rfl

/-- Naturality identity for `tapeModality` along `TapeM.map`. -/
@[simp, grind =]
theorem tapeModality_map {X : Type v} {Y : Type w}
    (g : X → Y) (m : TapeM R X) (ψ : Y → OmegaR R) :
    tapeModality (m.map g) ψ = tapeModality m (ψ ∘ g) := by
  ext r; cases hmr : m r <;> simp [hmr]

/-- Exact After-Bind identity for `tapeModality` along `TapeM.bind` over countable outcomes. -/
@[simp, grind =]
theorem tapeModality_bind {X : Type v} {Y : Type w} [Countable X]
    (m : TapeM R X) (f : X → TapeM R Y) (ψ : Y → OmegaR R) :
    tapeModality (m.bind f) ψ = tapeModality m (fun x ↦ tapeModality (f x) ψ) := by
  ext r; cases hmr : m r <;> simp [hmr]

/-- Internal monotonicity of `tapeModality` with respect to pointwise Gödel implication on
`OmegaR R`. -/
theorem tapeModality_internal_mono {X : Type v} (m : TapeM R X) (φ₁ φ₂ : X → OmegaR R) :
    (⨅ x : X, φ₁ x ⇨ φ₂ x) ≤ tapeModality m φ₁ ⇨ tapeModality m φ₂ := by
  intro r
  rw [iInf_apply]
  change ⨅ i, (φ₁ i ⇨ φ₂ i) r ≤ tapeModality m φ₁ r ⇨ tapeModality m φ₂ r
  cases hmr : m r with
  | bot =>
    simp only [tapeModality_apply, hmr, WithDiv.liftPred_bot, himp_self]
    exact le_top
  | val x =>
    simpa [hmr] using iInf_le (fun a : X ↦ (φ₁ a ⇨ φ₂ a) r) x

/-- Pointwise external monotonicity of `tapeModality`. -/
theorem tapeModality_mono {X : Type v} (m : TapeM R X) {φ₁ φ₂ : X → OmegaR R}
    (h : ∀ x : X, φ₁ x ≤ φ₂ x) : tapeModality m φ₁ ≤ tapeModality m φ₂ :=
  fun r ↦ WithDiv.liftPred_mono (fun x ↦ h x r) (m r)

variable (R) in
/-- Bundled `CountableMModality` structure on `tapeModality` for the reader monad `TapeM R`
valued in `OmegaR R`. -/
noncomputable def tapeCountableMModality :
    CountableMModality (TapeM.{u, v} R) (OmegaR R) where
  diamond m ψ := tapeModality m ψ
  diamond_map := by exact fun g m ψ ↦ tapeModality_map g m ψ
  after_return := by exact fun φ a ↦ (tapeModality_pure a φ).ge
  after_bind := by exact fun m f φ ↦ (tapeModality_bind m f φ).ge
  internal_mono m φ₁ φ₂ := by
    let h := @HImp.himp (OmegaR R) CompleteHeytingPrealgebra.toHImp
    intro r
    change @LE.le unitInterval CompleteHeytingPrealgebra.toPreorder.toLE _
      (@HImp.himp unitInterval CompleteHeytingPrealgebra.toHImp
        (tapeModality m φ₁ r) (tapeModality m φ₂ r))
    cases hmr : m r with
    | bot =>
      rw [tapeModality_apply, tapeModality_apply, hmr, WithDiv.liftPred_bot]
      exact (CompleteHeytingPrealgebra.le_top _).trans (CompleteHeytingPrealgebra.himp_self ⊥)
    | val x =>
      rw [tapeModality_apply, tapeModality_apply, hmr, WithDiv.liftPred_val]
      exact CompleteHeytingPrealgebra.sInf_range_le (Ω := OmegaR R)
        (fun a ↦ h (φ₁ a) (φ₂ a)) x r

@[simp, grind =]
theorem tapeCountableMModality_diamond {X : Type v} [Countable X]
    (m : TapeM R X) (ψ : X → OmegaR R) :
    (tapeCountableMModality R).diamond m ψ = tapeModality m ψ := rfl

/-- Random-tape monadic core `(Code, TapeM R Code, OmegaR R, tapeModality)` associated to an
effectful code application `app : Code → Code → TapeM R Code`. -/
noncomputable def tapeCore {Code : Type v} (app : Code → Code → TapeM R Code) :
    MonadicCore Code (TapeM R Code) (OmegaR R) where
  app := app
  afterApp := tapeModality

@[simp, grind =]
theorem tapeCore_app {Code : Type v} (app : Code → Code → TapeM R Code) (e c : Code) :
    (tapeCore app).app e c = app e c := rfl

@[simp, grind =]
theorem tapeCore_afterApp {Code : Type v} (app : Code → Code → TapeM R Code)
    (m : TapeM R Code) (ψ : Code → OmegaR R) :
    (tapeCore app).afterApp m ψ = tapeModality m ψ := rfl

/-- Over a countable code space, `tapeCore app` coincides definitionally with the monadic core
built from `tapeCountableMModality R`. -/
theorem tapeCore_eq_ofCountableMModality {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) :
    tapeCore app = MonadicCore.ofCountableMModality app (tapeCountableMModality R) := rfl

/-- The random-tape evidenced frame `EF_tape` induced by `tapeCore app`, with propositions
`Code → OmegaR R` and evidence codes `Code`. -/
noncomputable def efTape {Code : Type v} (app : Code → Code → TapeM R Code) :
    EvidencedFrame.{max v u, v} :=
  (tapeCore app).toEvidencedFrame

/-- Pointwise characterization of entailment in `efTape app`: `φ -[e]-> ψ` holds if and only if
for every input code `c` and every tape `r`, `φ c r ≤ tapeModality (app e c) ψ r`. -/
@[simp, grind =]
theorem entails_efTape_iff {Code : Type v} (app : Code → Code → TapeM R Code)
    (φ : Code → OmegaR R) (e : Code) (ψ : Code → OmegaR R) :
    (efTape app).Entails φ e ψ ↔ ∀ c : Code, ∀ r : R, φ c r ≤ tapeModality (app e c) ψ r :=
  ⟨fun h c r ↦ h c r, fun h c r ↦ h c r⟩

/-- Whenever `(Code, app)` is a countable-code monadic combinatory algebra over `TapeM R`, the
induced random-tape evidenced frame `efTape app` is reflexive and transitive
(`IsPreorderEvidencedFrame`). -/
instance instIsPreorderEvidencedFrameEfTape {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code)
    [IsCountableMonadicCombinatoryAlgebra Code (TapeM R) app] :
    (efTape app).IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfCountableMModality app (tapeCountableMModality R)

/-- Lift a deterministic partial code application `Code → Code → PartialMonad Id Code` to a
constant measurable tape application over any measurable space `R`. -/
def constTapeApp {Code : Type v} (app₀ : Code → Code → PartialMonad Id Code) (e c : Code) :
    TapeM R Code :=
  TapeM.ofWithDiv (app₀ e c)

@[simp, grind =]
theorem constTapeApp_apply {Code : Type v} (app₀ : Code → Code → PartialMonad Id Code)
    (e c : Code) (r : R) : constTapeApp (R := R) app₀ e c r = app₀ e c := rfl

/-- Any monadic combinatory algebra over `PartialMonad Id` on a countable code space (such as
Kleene's partial recursive algebra `kleenePartialApp` on `ℕ`) lifts to a countable-code monadic
combinatory algebra over `TapeM R` for every measurable tape space `R`. -/
instance instIsCountableMonadicCombinatoryAlgebraConstTapeApp {Code : Type v} [Countable Code]
    (app₀ : Code → Code → PartialMonad Id Code)
    [IsMonadicCombinatoryAlgebra Code (PartialMonad Id) app₀] :
    IsCountableMonadicCombinatoryAlgebra Code (TapeM R) (constTapeApp app₀) where
  exists_k := by
    obtain ⟨kComb, k₁, hk₀, hk₁⟩ :=
      IsMonadicCombinatoryAlgebra.exists_k (M := PartialMonad Id) (app := app₀)
    exact ⟨kComb, k₁, fun a ↦ TapeM.ext (funext fun _ ↦ hk₀ a),
      fun a b ↦ TapeM.ext (funext fun _ ↦ hk₁ a b)⟩
  exists_s := by
    obtain ⟨sComb, s₁, s₂, hs₀, hs₁, hs₂⟩ :=
      IsMonadicCombinatoryAlgebra.exists_s (M := PartialMonad Id) (app := app₀)
    refine ⟨sComb, s₁, s₂, fun a ↦ TapeM.ext (funext fun _ ↦ hs₀ a),
      fun a b ↦ TapeM.ext (funext fun _ ↦ hs₁ a b), fun a b c ↦ ?_⟩
    ext r
    simp only [countableMonad_bind_tapeM, TapeM.bind_apply, constTapeApp_apply]
    rw [hs₂ a b c]
    rcases (app₀ a c : WithDiv Code) with _ | x
    · rfl
    · rcases (app₀ b c : WithDiv Code) with _ | y <;> rfl

end TapeModalityAndEF

/-- Lift a tape-independent numeric postcondition `ψ₀ : X → unitInterval` to a constant
tape-indexed postcondition `X → OmegaR R`. -/
def liftConstOmega {R : Type u} {X : Type v} (ψ₀ : X → unitInterval) : X → OmegaR R :=
  fun a _ ↦ ψ₀ a

@[simp, grind =]
theorem liftConstOmega_apply {R : Type u} {X : Type v}
    (ψ₀ : X → unitInterval) (a : X) (r : R) : liftConstOmega (R := R) ψ₀ a r = ψ₀ a := rfl

/-- Tape-invariant crisp postcondition `ψ_P : X → OmegaR R` associated to a subset `P : Set X`,
sending `(a, r)` to `1` if `a ∈ P` and `0` otherwise. -/
noncomputable def crispPost {R : Type u} {X : Type v} (P : Set X) : X → OmegaR R :=
  liftConstOmega (crispIndicator P)

@[simp, grind =]
theorem crispPost_apply {R : Type u} {X : Type v} (P : Set X) (a : X) (r : R) :
    crispPost (R := R) P a r = crispIndicator P a := rfl

/-- Evaluating `tapeModality m (crispPost P)` at tape `r` yields `1` when `m r` converges to an
element of `P`, and `0` otherwise (including divergence). -/
theorem tapeModality_crispPost_apply {R : Type u} [MeasurableSpace R] {X : Type v}
    (m : TapeM R X) (P : Set X) (r : R) :
    tapeModality m (crispPost P) r =
      have := Classical.propDecidable (∃ a ∈ P, m r = .val a)
      if ∃ a ∈ P, m r = .val a then 1 else 0 := by
  classical
  cases hmr : m r with
  | bot => simp [hmr]
  | val x => by_cases hx : x ∈ P <;> simp [hmr, hx]

/-- Entailment `⊤ -[e]-> crispPost P` in `efTape app` holds if and only if for every input code
`c` and every tape `r`, `app e c r` terminates with an output value in `P`. -/
theorem entails_efTape_top_crispPost_iff {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (e : Code) (P : Set Code) :
    (efTape app).Entails (⊤ : Code → OmegaR R) e (crispPost P) ↔
      ∀ c : Code, ∀ r : R, ∃ a ∈ P, app e c r = .val a := by
  classical
  rw [entails_efTape_iff]
  refine ⟨fun h c r ↦ ?_, fun h c r ↦ ?_⟩
  · have hcr := h c r
    rw [Pi.top_apply, Pi.top_apply, unitInterval_top_eq_one, tapeModality_crispPost_apply] at hcr
    split_ifs at hcr with hex
    · exact hex
    · exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1) (Subtype.mk_le_mk.mp hcr)).elim
  · have := h c r
    rw [Pi.top_apply, Pi.top_apply, unitInterval_top_eq_one, tapeModality_crispPost_apply]
    split_ifs
    exact le_rfl

/-! ### 3. Measurable truth values `OmegaMeas` and numeric expectation extraction -/

/-- A measurable tape-indexed truth value `α : R → unitInterval`, forming the subalgebra
`Ω_meas ⊆ Ω_R` of Borel-measurable `[0, 1]`-valued observables on `(R, Σ)`. -/
@[ext]
structure OmegaMeas (R : Type u) [MeasurableSpace R] : Type u where
  /-- Underlying tape-indexed `[0, 1]`-valued function. -/
  toFun : R → unitInterval
  /-- Borel measurability of `toFun`. -/
  measurable_toFun : Measurable toFun

namespace OmegaMeas

section LatticeAndHeyting

variable {R : Type u} [MeasurableSpace R]

/-- Coercion of `α : OmegaMeas R` to its underlying function `R → unitInterval`. -/
instance instCoeFun : CoeFun (OmegaMeas R) (fun _ ↦ R → unitInterval) := ⟨OmegaMeas.toFun⟩

/-- Evaluation of `OmegaMeas.mk f hf` at a tape `r`. -/
theorem mk_apply (f : OmegaR R) (hf : Measurable f) (r : R) :
    (OmegaMeas.mk f hf : R → unitInterval) r = f r := rfl

/-- Measurability of `α : OmegaMeas R` into `unitInterval`. -/
@[fun_prop]
theorem measurable (α : OmegaMeas R) : Measurable (α : R → unitInterval) := α.measurable_toFun

/-- Measurability of the real-valued coercion `r ↦ (α r : ℝ)` of `α : OmegaMeas R`. -/
@[fun_prop]
theorem measurable_coe_real (α : OmegaMeas R) :
    Measurable (fun r : R ↦ ((α r : unitInterval) : ℝ)) :=
  measurable_subtype_coe.comp α.measurable

/-- Constant measurable truth value on `R` taking a fixed value `c : unitInterval`. -/
def const (c : unitInterval) : OmegaMeas R where
  toFun _ := c
  measurable_toFun := by exact measurable_const

@[simp, grind =]
theorem const_apply (c : unitInterval) (r : R) : (const c : OmegaMeas R) r = c := rfl

private theorem measurableSet_le_omegaMeas (α β : OmegaMeas R) :
    MeasurableSet {r : R | α r ≤ β r} :=
  measurableSet_le α.measurable β.measurable

/-- Pointwise distributive lattice structure on `OmegaMeas R`. -/
instance instDistribLattice : DistribLattice (OmegaMeas R) where
  le α β := α.toFun ≤ β.toFun
  lt α β := α.toFun < β.toFun
  sup α β :=
    ⟨α.toFun ⊔ β.toFun, by
      classical
      have hfun : (α.toFun ⊔ β.toFun) = fun r ↦ if α r ≤ β r then β r else α r :=
        funext fun r ↦ max_def (α r) (β r)
      rw [hfun]
      exact Measurable.ite (measurableSet_le_omegaMeas α β) β.measurable α.measurable⟩
  inf α β :=
    ⟨α.toFun ⊓ β.toFun, by
      classical
      have hfun : (α.toFun ⊓ β.toFun) = fun r ↦ if α r ≤ β r then α r else β r :=
        funext fun r ↦ min_def (α r) (β r)
      rw [hfun]
      exact Measurable.ite (measurableSet_le_omegaMeas α β) α.measurable β.measurable⟩
  le_refl := by exact fun α r ↦ le_refl (α r)
  le_trans := by exact fun _ _ _ h₁ h₂ r ↦ (h₁ r).trans (h₂ r)
  lt_iff_le_not_ge := by exact fun _ _ ↦ Pi.lt_def.trans (by simp [Pi.le_def])
  le_antisymm := by exact fun _ _ h₁ h₂ ↦ OmegaMeas.ext (le_antisymm h₁ h₂)
  le_sup_left := by exact fun α β r ↦ le_max_left (α r) (β r)
  le_sup_right := by exact fun α β r ↦ le_max_right (α r) (β r)
  sup_le := by exact fun _ _ _ h₁ h₂ r ↦ max_le (h₁ r) (h₂ r)
  inf_le_left := by exact fun α β r ↦ min_le_left (α r) (β r)
  inf_le_right := by exact fun α β r ↦ min_le_right (α r) (β r)
  le_inf := by exact fun _ _ _ h₁ h₂ r ↦ le_min (h₁ r) (h₂ r)
  le_sup_inf := by exact fun x y z r ↦ le_sup_inf (x := x r) (y := y r) (z := z r)

/-- Pointwise bounded order structure on `OmegaMeas R` with `⊤ = 1` and `⊥ = 0`. -/
noncomputable instance instBoundedOrder : BoundedOrder (OmegaMeas R) where
  top := ⟨⊤, by exact measurable_const⟩
  bot := ⟨⊥, by exact measurable_const⟩
  le_top := by exact fun α r ↦ unitInterval.le_one (α r)
  bot_le := by exact fun α r ↦ unitInterval.nonneg (α r)

/-- Default element of `OmegaMeas R`, given by `⊥` (`0`). -/
noncomputable instance instInhabited : Inhabited (OmegaMeas R) := ⟨⊥⟩

/-- Pointwise Gödel `HeytingAlgebra` structure on `OmegaMeas R`, where `α ⇨ β` evaluates at `r`
to `1` if `α r ≤ β r` and `β r` otherwise. -/
noncomputable instance instHeytingAlgebra : HeytingAlgebra (OmegaMeas R) :=
  HeytingAlgebra.ofHImp
    (fun α β ↦
      ⟨α.toFun ⇨ β.toFun, by
        classical
        have hfun : (α.toFun ⇨ β.toFun) = fun r ↦ if α r ≤ β r then (1 : unitInterval) else β r :=
          rfl
        rw [hfun]
        exact Measurable.ite (measurableSet_le_omegaMeas α β) measurable_const β.measurable⟩)
    (by
      intro α β γ
      exact ⟨fun h r ↦ le_himp_iff.mp (h r), fun h r ↦ le_himp_iff.mpr (h r)⟩)

/-- Pointwise order characterization on `OmegaMeas R`. -/
theorem le_iff {α β : OmegaMeas R} : α ≤ β ↔ ∀ r : R, α r ≤ β r := Iff.rfl

@[simp, grind =]
theorem top_apply (r : R) : (⊤ : OmegaMeas R) r = 1 := rfl

@[simp, grind =]
theorem bot_apply (r : R) : (⊥ : OmegaMeas R) r = 0 := rfl

@[simp, grind =]
theorem inf_apply (α β : OmegaMeas R) (r : R) : (α ⊓ β) r = min (α r) (β r) := rfl

@[simp, grind =]
theorem sup_apply (α β : OmegaMeas R) (r : R) : (α ⊔ β) r = max (α r) (β r) := rfl

@[simp, grind =]
theorem himp_apply (α β : OmegaMeas R) (r : R) : (α ⇨ β) r = α r ⇨ β r := rfl

/-- Explicit Gödel conditional formula for `(α ⇨ β) r` on `OmegaMeas R`. -/
theorem himp_apply_ite (α β : OmegaMeas R) (r : R) :
    (α ⇨ β) r = if α r ≤ β r then 1 else β r := rfl

@[simp, grind =]
theorem compl_apply (α : OmegaMeas R) (r : R) : αᶜ r = α r ⇨ 0 := rfl

/-- Every `α : OmegaMeas R` is Bochner-integrable over any probability space `(R, ρ)`. -/
theorem integrable (ρ : Measure R) [IsProbabilityMeasure ρ] (α : OmegaMeas R) :
    Integrable (fun r : R ↦ ((α r : unitInterval) : ℝ)) ρ :=
  (integrable_const (1 : ℝ)).mono' α.measurable_coe_real.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (α r).2.1]
      exact (α r).2.2)

end LatticeAndHeyting

end OmegaMeas

section MeasurableModality

variable {R : Type u} [MeasurableSpace R]

/-- Lift a tape-independent `[0, 1]`-valued postcondition `ψ₀ : X → unitInterval` to a family of
constant measurable truth values `X → OmegaMeas R`. -/
def liftConstOmegaMeas {X : Type v} (ψ₀ : X → unitInterval) : X → OmegaMeas R :=
  fun a ↦ OmegaMeas.const (ψ₀ a)

@[simp, grind =]
theorem liftConstOmegaMeas_apply {X : Type v} (ψ₀ : X → unitInterval) (a : X) (r : R) :
    liftConstOmegaMeas (R := R) ψ₀ a r = ψ₀ a := rfl

/-- Underlying `OmegaR R` function of `liftConstOmegaMeas ψ₀ a` is `liftConstOmega ψ₀ a`. -/
theorem toFun_liftConstOmegaMeas {X : Type v} (ψ₀ : X → unitInterval) (a : X) :
    (liftConstOmegaMeas (R := R) ψ₀ a : OmegaR R) = liftConstOmega ψ₀ a := rfl

/-- Measurable tape-invariant crisp postcondition `X → OmegaMeas R` associated to `P : Set X`. -/
noncomputable def crispPostMeas {X : Type v} (P : Set X) : X → OmegaMeas R :=
  liftConstOmegaMeas (crispIndicator P)

@[simp, grind =]
theorem crispPostMeas_apply {X : Type v} (P : Set X) (a : X) (r : R) :
    crispPostMeas (R := R) P a r = crispIndicator P a := rfl

/-- Underlying `OmegaR R` function of `crispPostMeas P a` is `crispPost P a`. -/
theorem toFun_crispPostMeas {X : Type v} (P : Set X) (a : X) :
    (crispPostMeas (R := R) P a : OmegaR R) = crispPost P a := rfl

/-- Closure of measurable truth values under `tapeModality` over countable outcome spaces: if `X`
is countable, `m : TapeM R X`, and each `ψ x` is measurable, then `tapeModality m ψ` is
measurable. -/
theorem measurable_tapeModality {X : Type v} [Countable X]
    (m : TapeM R X) {ψ : X → OmegaR R} (hψ : ∀ x : X, Measurable (ψ x)) :
    Measurable (tapeModality m ψ) := by
  classical
  intro S hS
  have hpre :
      tapeModality m ψ ⁻¹' S =
        (if (0 : unitInterval) ∈ S then m.run ⁻¹' {.bot} else ∅) ∪
          ⋃ x : X, (m.run ⁻¹' {.val x} ∩ ψ x ⁻¹' S) := by
    ext r
    change WithDiv.liftPred (fun x ↦ ψ x r) (m.run r) ∈ S ↔ _
    rcases hmr : m.run r with _ | x
    · simp only [WithDiv.liftPred_bot, unitInterval_bot_eq_zero, Set.mem_union, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs with h0
      · exact ⟨fun _ ↦ Or.inl hmr, fun _ ↦ h0⟩
      · refine ⟨fun h ↦ (h0 h).elim, ?_⟩
        rintro (hemp | ⟨x, hx, _⟩)
        · exact hemp.elim
        · rw [hmr] at hx; cases hx
    · simp only [WithDiv.liftPred_val, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hψx ↦ Or.inr ⟨x, hmr, hψx⟩, ?_⟩
      rintro (h0 | ⟨x', hx', hψx'⟩)
      · split_ifs at h0
        · rw [Set.mem_preimage, Set.mem_singleton_iff, hmr] at h0; cases h0
        · exact h0.elim
      · rw [hmr, WithDiv.val.injEq] at hx'
        exact hx' ▸ hψx'
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun x ↦ ?_)
  · split_ifs
    · exact m.measurable (trivial : MeasurableSet ({.bot} : Set (WithDiv X)))
    · exact MeasurableSet.empty
  · exact (m.measurable (trivial : MeasurableSet ({.val x} : Set (WithDiv X)))).inter (hψ x hS)

/-- Measurable tape modality `⟨⋄ x ← m⟩ ψ(x) ∈ Ω_meas` for countable outcome spaces `X` and
measurable postconditions `ψ : X → OmegaMeas R`. -/
noncomputable def tapeModalityMeas {X : Type v} [Countable X]
    (m : TapeM R X) (ψ : X → OmegaMeas R) : OmegaMeas R where
  toFun := tapeModality m (fun x ↦ ψ x)
  measurable_toFun := by exact measurable_tapeModality m (fun x ↦ (ψ x).measurable)

@[simp, grind =]
theorem tapeModalityMeas_apply {X : Type v} [Countable X]
    (m : TapeM R X) (ψ : X → OmegaMeas R) (r : R) :
    tapeModalityMeas m ψ r = WithDiv.liftPred (fun x ↦ ψ x r) (m r) := rfl

/-- Underlying `OmegaR R` function of `tapeModalityMeas m ψ`. -/
theorem toFun_tapeModalityMeas {X : Type v} [Countable X]
    (m : TapeM R X) (ψ : X → OmegaMeas R) :
    (tapeModalityMeas m ψ : OmegaR R) = tapeModality m (fun x ↦ ψ x) := rfl

@[simp, grind =]
theorem tapeModalityMeas_pure {X : Type v} [Countable X] (x : X) (ψ : X → OmegaMeas R) :
    tapeModalityMeas (TapeM.pure x : TapeM R X) ψ = ψ x :=
  OmegaMeas.ext (tapeModality_pure x (fun y ↦ ψ y))

@[simp, grind =]
theorem tapeModalityMeas_bot {X : Type v} [Countable X] (ψ : X → OmegaMeas R) :
    tapeModalityMeas (TapeM.bot : TapeM R X) ψ = ⊥ :=
  OmegaMeas.ext (tapeModality_bot (fun y ↦ ψ y))

@[simp, grind =]
theorem tapeModalityMeas_map {X : Type v} {Y : Type w} [Countable X] [Countable Y]
    (g : X → Y) (m : TapeM R X) (ψ : Y → OmegaMeas R) :
    tapeModalityMeas (m.map g) ψ = tapeModalityMeas m (ψ ∘ g) :=
  OmegaMeas.ext (tapeModality_map g m (fun y ↦ ψ y))

@[simp, grind =]
theorem tapeModalityMeas_bind {X : Type v} {Y : Type w} [Countable X] [Countable Y]
    (m : TapeM R X) (f : X → TapeM R Y) (ψ : Y → OmegaMeas R) :
    tapeModalityMeas (m.bind f) ψ =
      tapeModalityMeas m (fun x ↦ tapeModalityMeas (f x) ψ) :=
  OmegaMeas.ext (tapeModality_bind m f (fun y ↦ ψ y))

/-- External monotonicity of `tapeModalityMeas`. -/
theorem tapeModalityMeas_mono {X : Type v} [Countable X]
    (m : TapeM R X) {φ₁ φ₂ : X → OmegaMeas R} (h : ∀ x : X, φ₁ x ≤ φ₂ x) :
    tapeModalityMeas m φ₁ ≤ tapeModalityMeas m φ₂ :=
  tapeModality_mono m h

end MeasurableModality

section ExpectationExtraction

variable {R : Type u} [MeasurableSpace R] (ρ : Measure R) [IsProbabilityMeasure ρ]

/-- Numeric expectation extraction `E_ρ(α) := ∫ r, α(r) dρ(r) ∈ [0, 1]` of a measurable
tape-indexed truth value `α : OmegaMeas R` under a probability measure `ρ`. -/
noncomputable def expectExtract (α : OmegaMeas R) : unitInterval :=
  ⟨∫ r : R, ((α r : unitInterval) : ℝ) ∂ρ,
    ⟨integral_nonneg fun r ↦ (α r).2.1,
      (integral_mono (α.integrable ρ) (integrable_const (1 : ℝ))
        fun r ↦ (α r).2.2).trans_eq (by simp)⟩⟩

/-- Real-valued coercion of `expectExtract ρ α`. -/
@[simp, norm_cast, grind =]
theorem coe_expectExtract (α : OmegaMeas R) :
    ((expectExtract ρ α : unitInterval) : ℝ) = ∫ r : R, ((α r : unitInterval) : ℝ) ∂ρ := rfl

/-- Extracted numeric predicate `E_ρ(φ) : Code → unitInterval` obtained by applying
`expectExtract ρ` pointwise across codes. -/
noncomputable def expectExtractPred {Code : Type v}
    (φ : Code → OmegaMeas R) : Code → unitInterval :=
  fun c ↦ expectExtract ρ (φ c)

@[simp, grind =]
theorem expectExtractPred_apply {Code : Type v} (φ : Code → OmegaMeas R) (c : Code) :
    expectExtractPred ρ φ c = expectExtract ρ (φ c) := rfl

@[simp, grind =]
theorem expectExtract_const (c : unitInterval) : expectExtract ρ (OmegaMeas.const c) = c := by
  ext; simp

@[simp, grind =]
theorem expectExtract_bot : expectExtract ρ (⊥ : OmegaMeas R) = 0 := expectExtract_const ρ 0

@[simp, grind =]
theorem expectExtract_top : expectExtract ρ (⊤ : OmegaMeas R) = 1 := expectExtract_const ρ 1

/-- Almost-everywhere monotonicity of `expectExtract ρ`. -/
theorem expectExtract_mono_ae {α β : OmegaMeas R} (h : ∀ᵐ r ∂ρ, α r ≤ β r) :
    expectExtract ρ α ≤ expectExtract ρ β :=
  Subtype.mk_le_mk.mpr (integral_mono_ae (α.integrable ρ) (β.integrable ρ) h)

/-- Pointwise monotonicity of `expectExtract ρ`. -/
theorem expectExtract_mono {α β : OmegaMeas R} (h : ∀ r : R, α r ≤ β r) :
    expectExtract ρ α ≤ expectExtract ρ β :=
  expectExtract_mono_ae ρ (Filter.Eventually.of_forall h)

/-- Almost-everywhere congruence of `expectExtract ρ`: measurable truth values agreeing `ρ`-almost
everywhere have identical extracted expectations. -/
theorem expectExtract_congr_ae {α β : OmegaMeas R} (h : ∀ᵐ r ∂ρ, α r = β r) :
    expectExtract ρ α = expectExtract ρ β := by
  apply Subtype.ext
  exact integral_congr_ae (h.mono fun _ hr ↦ congrArg Subtype.val hr)

/-- Soundness of numeric expectation extraction: any evidenced entailment `φ -[e]-> ψ` in
`efTape app` between measurable predicates yields the extracted numeric inequality
`E_ρ(φ(c)) ≤ E_ρ(⟨⋄ a ← e · c⟩ ψ(a))` for every input code `c`. -/
theorem expectExtract_le_of_entails_efTape {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (φ ψ : Code → OmegaMeas R) (e : Code)
    (hent : (efTape app).Entails (fun c ↦ (φ c : OmegaR R)) e (fun c ↦ (ψ c : OmegaR R)))
    (c : Code) :
    expectExtract ρ (φ c) ≤ expectExtract ρ (tapeModalityMeas (app e c) ψ) :=
  expectExtract_mono ρ (hent c)

end ExpectationExtraction

/-- Fair two-point probability measure `(1 / 2) • (δ_false + δ_true)` on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    rw [fairBoolMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_div, one_add_one_eq_two, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Strict incompleteness of numeric expectation extraction: over `(Bool, fairBoolMeasure)` and a
Turing-complete monadic combinatory algebra on `ℕ`, there exist measurable predicates `φ, ψ` and an
evidence code `e` satisfying the extracted bound `E_ρ(φ(c)) ≤ E_ρ(⟨⋄ a ← e · c⟩ ψ(a))` for all `c`
even though `φ -[e]-> ψ` fails in `efTape app` on a set of tapes of positive measure `1 / 2`. -/
theorem exists_expectExtract_le_not_entails_efTape :
    ∃ (app : ℕ → ℕ → TapeM Bool ℕ) (_ : IsCountableMonadicCombinatoryAlgebra ℕ (TapeM Bool) app)
      (e : ℕ) (φ ψ : ℕ → OmegaMeas Bool),
      (∀ c : ℕ,
        expectExtract fairBoolMeasure (φ c) ≤
          expectExtract fairBoolMeasure (tapeModalityMeas (app e c) ψ)) ∧
      ¬ (efTape app).Entails (fun c ↦ (φ c : OmegaR Bool)) e (fun c ↦ (ψ c : OmegaR Bool)) := by
  let app : ℕ → ℕ → TapeM Bool ℕ := constTapeApp kleenePartialApp
  let e : ℕ := IsCountableMonadicCombinatoryAlgebra.idComb (TapeM Bool) app
  let φ₀ : OmegaMeas Bool := ⟨fun b ↦ if b then 1 else 0, Measurable.of_discrete⟩
  let ψ₀ : OmegaMeas Bool := ⟨fun b ↦ if b then 0 else 1, Measurable.of_discrete⟩
  refine ⟨app, inferInstance, e, fun _ ↦ φ₀, fun _ ↦ ψ₀, fun c ↦ ?_, ?_⟩
  · have heval : app e c = TapeM.pure c :=
      IsCountableMonadicCombinatoryAlgebra.app_idComb (TapeM Bool) app c
    rw [heval, tapeModalityMeas_pure]
    have hf : fairBoolMeasure.real {false} = 1 / 2 := by
      rw [Measure.real, fairBoolMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton false),
        Measure.dirac_apply' _ (MeasurableSet.singleton false)]
      norm_num
    have ht : fairBoolMeasure.real {true} = 1 / 2 := by
      rw [Measure.real, fairBoolMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton true),
        Measure.dirac_apply' _ (MeasurableSet.singleton true)]
      norm_num
    have hint_φ : ((expectExtract fairBoolMeasure φ₀ : unitInterval) : ℝ) = 1 / 2 := by
      rw [coe_expectExtract, integral_fintype (φ₀.integrable fairBoolMeasure), Fintype.sum_bool]
      simp [φ₀, hf, ht]
    have hint_ψ : ((expectExtract fairBoolMeasure ψ₀ : unitInterval) : ℝ) = 1 / 2 := by
      rw [coe_expectExtract, integral_fintype (ψ₀.integrable fairBoolMeasure), Fintype.sum_bool]
      simp [ψ₀, hf, ht]
    change ((expectExtract fairBoolMeasure φ₀ : unitInterval) : ℝ) ≤
      ((expectExtract fairBoolMeasure ψ₀ : unitInterval) : ℝ)
    linarith
  · rw [entails_efTape_iff]
    push Not
    refine ⟨0, true, ?_⟩
    have heval : app e 0 = TapeM.pure 0 :=
      IsCountableMonadicCombinatoryAlgebra.app_idComb (TapeM Bool) app 0
    rw [heval, tapeModality_pure]
    exact Subtype.mk_lt_mk.mpr (by norm_num)

/-! ### 4. Pushforward outcome laws and subdistributions -/

section TapeLaw

variable {R : Type u} [MeasurableSpace R]

/-- Pushforward outcome probability measure `μ_m := m_* ρ` on `WithDiv X` induced by a measurable
tape computation `m : TapeM R X` and tape measure `ρ`. -/
noncomputable def tapeLaw {X : Type v} (ρ : Measure R) (m : TapeM R X) : Measure (WithDiv X) :=
  Measure.map m ρ

/-- Because `WithDiv X` carries the discrete `σ`-algebra, `tapeLaw ρ m B = ρ (m ⁻¹' B)` holds for
every subset `B : Set (WithDiv X)`. -/
@[simp, grind =]
theorem tapeLaw_apply {X : Type v} (ρ : Measure R) (m : TapeM R X) (B : Set (WithDiv X)) :
    tapeLaw ρ m B = ρ (m ⁻¹' B) :=
  Measure.map_apply m.measurable (trivial : MeasurableSet B)

/-- Whenever `ρ` is a probability measure on `R`, `tapeLaw ρ m` is a probability measure on
`WithDiv X`. -/
instance instIsProbabilityMeasureTapeLaw {X : Type v} (ρ : Measure R) [IsProbabilityMeasure ρ]
    (m : TapeM R X) : IsProbabilityMeasure (tapeLaw ρ m) where
  measure_univ := by rw [tapeLaw_apply, Set.preimage_univ, measure_univ]

/-- Pushforward outcome law `μ_{c', c}` on `WithDiv Code` induced by applying `c'` to `c`. -/
noncomputable def appLaw {Code : Type v} (ρ : Measure R) (app : Code → Code → TapeM R Code)
    (c' c : Code) : Measure (WithDiv Code) :=
  tapeLaw ρ (app c' c)

@[simp, grind =]
theorem tapeLaw_real_apply {X : Type v} (ρ : Measure R) (m : TapeM R X) (B : Set (WithDiv X)) :
    (tapeLaw ρ m).real B = ρ.real (m ⁻¹' B) :=
  map_measureReal_apply m.measurable (trivial : MeasurableSet B)

/-- Point mass of `tapeLaw ρ m` at an outcome `a : WithDiv X`. -/
theorem tapeLaw_singleton {X : Type v} (ρ : Measure R) (m : TapeM R X) (a : WithDiv X) :
    tapeLaw ρ m {a} = ρ {r : R | m r = a} :=
  tapeLaw_apply ρ m {a}

@[simp, grind =]
theorem appLaw_apply {Code : Type v} (ρ : Measure R) (app : Code → Code → TapeM R Code)
    (c' c : Code) (B : Set (WithDiv Code)) : appLaw ρ app c' c B = ρ (app c' c ⁻¹' B) :=
  tapeLaw_apply ρ (app c' c) B

/-- Point mass of `appLaw ρ app c' c` at an outcome `a : WithDiv Code`. -/
theorem appLaw_singleton {Code : Type v} (ρ : Measure R) (app : Code → Code → TapeM R Code)
    (c' c : Code) (a : WithDiv Code) : appLaw ρ app c' c {a} = ρ {r : R | app c' c r = a} :=
  tapeLaw_singleton ρ (app c' c) a

/-- Missing-mass identity for outcome subdistributions: under a probability measure `ρ`, the total
convergent mass `(tapeLaw ρ m).real (Set.range WithDiv.val)` plus the divergence probability
`(tapeLaw ρ m).real {.bot}` equals `1`. -/
theorem tapeLaw_real_range_val_add_bot {X : Type v} (ρ : Measure R) [IsProbabilityMeasure ρ]
    (m : TapeM R X) :
    (tapeLaw ρ m).real (Set.range (WithDiv.val : X → WithDiv X)) +
      (tapeLaw ρ m).real {.bot} = 1 := by
  have hcompl : (Set.range (WithDiv.val : X → WithDiv X))ᶜ = ({.bot} : Set (WithDiv X)) := by
    ext z; cases z <;> simp
  rw [← hcompl]
  exact probReal_add_probReal_compl
    (trivial : MeasurableSet (Set.range (WithDiv.val : X → WithDiv X)))

/-- Subdistribution total-mass bound: the convergent mass of `tapeLaw ρ m` on `X` is at most `1`. -/
theorem tapeLaw_real_range_val_le_one {X : Type v} (ρ : Measure R) [IsProbabilityMeasure ρ]
    (m : TapeM R X) : (tapeLaw ρ m).real (Set.range (WithDiv.val : X → WithDiv X)) ≤ 1 := by
  linarith [tapeLaw_real_range_val_add_bot ρ m,
    measureReal_nonneg (μ := tapeLaw ρ m) (s := {.bot})]

/-- Numeric postcondition integral identity: for any `[0, 1]`-valued postcondition `ψ₀` on a
countable outcome space `X`, `E_ρ(⟨⋄ a ← m⟩ ψ₀^♯(a))` equals the Bochner integral of
`WithDiv.liftPred ψ₀` against the pushforward law `tapeLaw ρ m`. -/
theorem coe_expectExtract_tapeModalityMeas_liftConst {X : Type v} [Countable X]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (m : TapeM R X) (ψ₀ : X → unitInterval) :
    ((expectExtract ρ (tapeModalityMeas m (liftConstOmegaMeas ψ₀)) : unitInterval) : ℝ) =
      ∫ z : WithDiv X, ((WithDiv.liftPred ψ₀ z : unitInterval) : ℝ) ∂(tapeLaw ρ m) := by
  rw [coe_expectExtract, tapeLaw,
    integral_map m.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rfl

/-- Summability of the weighted outcome-probability series `a ↦ ψ₀(a) * μ_m({a})` over a countable
outcome space `X`. -/
theorem summable_post_mul_tapeLaw_real {X : Type v} [Countable X]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (m : TapeM R X) (ψ₀ : X → unitInterval) :
    Summable (fun a : X ↦ ((ψ₀ a : unitInterval) : ℝ) * (tapeLaw ρ m).real {.val a}) := by
  let g : WithDiv X → ℝ := fun z ↦ ((WithDiv.liftPred ψ₀ z : unitInterval) : ℝ)
  have hg : Integrable g (tapeLaw ρ m) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (WithDiv.liftPred ψ₀ z).2.1]
        exact (WithDiv.liftPred ψ₀ z).2.2)
  rw [← Measure.sum_smul_dirac (tapeLaw ρ m)] at hg
  refine (hg.summable_of_dirac.comp_injective (fun _ _ h ↦ WithDiv.val.inj h)).congr fun a ↦ ?_
  simp only [Function.comp_apply, g, WithDiv.liftPred_val,
    Real.norm_of_nonneg (ψ₀ a).2.1, ← measureReal_def, mul_comm]

/-- Countable-sum formula for extracted numeric postconditions: over a countable outcome space `X`,
`E_ρ(⟨⋄ a ← m⟩ ψ₀^♯(a)) = ∑' a : X, ψ₀(a) * μ_m({val a})`. -/
theorem coe_expectExtract_tapeModalityMeas_liftConst_eq_tsum {X : Type v} [Countable X]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (m : TapeM R X) (ψ₀ : X → unitInterval) :
    ((expectExtract ρ (tapeModalityMeas m (liftConstOmegaMeas ψ₀)) : unitInterval) : ℝ) =
      ∑' a : X, ((ψ₀ a : unitInterval) : ℝ) * (tapeLaw ρ m).real {.val a} := by
  let g : WithDiv X → ℝ := fun z ↦ ((WithDiv.liftPred ψ₀ z : unitInterval) : ℝ)
  have hg : Integrable g (tapeLaw ρ m) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (WithDiv.liftPred ψ₀ z).2.1]
        exact (WithDiv.liftPred ψ₀ z).2.2)
  rw [coe_expectExtract_tapeModalityMeas_liftConst, integral_countable hg]
  have hinj : Function.Injective (WithDiv.val : X → WithDiv X) := fun _ _ h ↦ WithDiv.val.inj h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun a ↦ ?_
    simp [g, smul_eq_mul, mul_comm]
  · intro z hz
    cases z with
    | bot =>
      exfalso
      apply hz
      change (tapeLaw ρ m).real {.bot} • ((0 : unitInterval) : ℝ) = 0
      simp
    | val a => exact ⟨a, rfl⟩

/-- Crisp event-probability formula: for any subset `P : Set X` of a countable outcome space `X`,
extracting the expectation of `tapeModalityMeas m (crispPostMeas P)` yields the pushforward event
probability `(tapeLaw ρ m).real (WithDiv.val '' P)`. -/
theorem coe_expectExtract_tapeModalityMeas_crispPost {X : Type v} [Countable X]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (m : TapeM R X) (P : Set X) :
    ((expectExtract ρ (tapeModalityMeas m (crispPostMeas P)) : unitInterval) : ℝ) =
      (tapeLaw ρ m).real (WithDiv.val '' P) := by
  rw [crispPostMeas, coe_expectExtract_tapeModalityMeas_liftConst]
  have hind : ∀ z : WithDiv X,
      ((WithDiv.liftPred (crispIndicator P) z : unitInterval) : ℝ) =
        (WithDiv.val '' P).indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    cases z with
    | bot => simp
    | val a => by_cases ha : a ∈ P <;> simp [ha]
  simp_rw [hind]
  have hmeas : MeasurableSet (WithDiv.val '' P) := trivial
  rw [integral_indicator hmeas]
  simp

/-- Preimage event-probability formula: extracting `tapeModalityMeas m (crispPostMeas P)` equals
the `ρ`-probability `ρ.real {r | ∃ a ∈ P, m r = .val a}`. -/
theorem coe_expectExtract_tapeModalityMeas_crispPost_eq_measureReal {X : Type v} [Countable X]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (m : TapeM R X) (P : Set X) :
    ((expectExtract ρ (tapeModalityMeas m (crispPostMeas P)) : unitInterval) : ℝ) =
      ρ.real {r : R | ∃ a ∈ P, m r = .val a} := by
  rw [coe_expectExtract_tapeModalityMeas_crispPost, tapeLaw_real_apply]
  congr 1
  ext r
  simp [eq_comm]

end TapeLaw

/-! ### 5. Tape maps, reindexing, realizable translations, and pushforward extraction -/

section Reindexing

variable {R : Type u} [MeasurableSpace R] {R' : Type v} [MeasurableSpace R']

/-- Precomposition reindexing `κ^M_X : TapeM R' X → TapeM R X` of a measurable tape computation
along a measurable tape map `κ : R → R'`. -/
def reindexTapeM {X : Type w} (κ : R → R') (hκ : Measurable κ) (m : TapeM R' X) : TapeM R X where
  run r := m (κ r)
  measurable_run := by exact m.measurable.comp hκ

@[simp, grind =]
theorem reindexTapeM_apply {X : Type w} (κ : R → R') (hκ : Measurable κ) (m : TapeM R' X) (r : R) :
    reindexTapeM κ hκ m r = m (κ r) := rfl

@[simp, grind =]
theorem reindexTapeM_id {X : Type w} (m : TapeM R X) :
    reindexTapeM (id : R → R) measurable_id m = m := by ext r; rfl

@[simp, grind =]
theorem reindexTapeM_pure {X : Type w} (κ : R → R') (hκ : Measurable κ) (x : X) :
    reindexTapeM κ hκ (TapeM.pure x : TapeM R' X) = TapeM.pure x := by ext r; rfl

@[simp, grind =]
theorem reindexTapeM_bot {X : Type w} (κ : R → R') (hκ : Measurable κ) :
    reindexTapeM κ hκ (TapeM.bot : TapeM R' X) = TapeM.bot := by ext r; rfl

@[simp, grind =]
theorem reindexTapeM_map {X : Type w} {Y : Type z} (κ : R → R') (hκ : Measurable κ)
    (g : X → Y) (m : TapeM R' X) :
    reindexTapeM κ hκ (m.map g) = (reindexTapeM κ hκ m).map g := by ext r; rfl

@[simp, grind =]
theorem reindexTapeM_bind {X : Type w} {Y : Type z} [Countable X] (κ : R → R') (hκ : Measurable κ)
    (m : TapeM R' X) (f : X → TapeM R' Y) :
    reindexTapeM κ hκ (m.bind f) =
      (reindexTapeM κ hκ m).bind (fun x ↦ reindexTapeM κ hκ (f x)) := by
  ext r; cases h : m (κ r) <;> simp [h]

end Reindexing

/-- Contravariant composition law for `reindexTapeM`. -/
theorem reindexTapeM_comp {R₁ : Type u} [MeasurableSpace R₁] {R₂ : Type v} [MeasurableSpace R₂]
    {R₃ : Type w} [MeasurableSpace R₃] {X : Type z}
    {κ₁ : R₁ → R₂} (hκ₁ : Measurable κ₁) {κ₂ : R₂ → R₃} (hκ₂ : Measurable κ₂) (m : TapeM R₃ X) :
    reindexTapeM (κ₂ ∘ κ₁) (hκ₂.comp hκ₁) m =
      reindexTapeM κ₁ hκ₁ (reindexTapeM κ₂ hκ₂ m) := by ext r; rfl

/-- Precomposition reindexing `κ^Ω : OmegaR R' → OmegaR R` of tape-indexed truth values along a
tape map `κ : R → R'`. -/
def reindexOmega {R : Type u} {R' : Type v} (κ : R → R') (α' : OmegaR R') : OmegaR R :=
  fun r ↦ α' (κ r)

@[simp, grind =]
theorem reindexOmega_apply {R : Type u} {R' : Type v} (κ : R → R') (α' : OmegaR R') (r : R) :
    reindexOmega κ α' r = α' (κ r) := rfl

@[simp, grind =]
theorem reindexOmega_id {R : Type u} (α : OmegaR R) : reindexOmega (id : R → R) α = α := rfl

/-- Contravariant composition law for `reindexOmega`. -/
theorem reindexOmega_comp {R₁ : Type u} {R₂ : Type v} {R₃ : Type w}
    (κ₁ : R₁ → R₂) (κ₂ : R₂ → R₃) (α : OmegaR R₃) :
    reindexOmega (κ₂ ∘ κ₁) α = reindexOmega κ₁ (reindexOmega κ₂ α) := rfl

/-- Monotonicity of `reindexOmega κ` with respect to the pointwise order. -/
theorem reindexOmega_mono {R : Type u} {R' : Type v} (κ : R → R')
    {α' β' : OmegaR R'} (h : α' ≤ β') : reindexOmega κ α' ≤ reindexOmega κ β' :=
  fun r ↦ h (κ r)

/-- Pointwise extension `κ^* : (Code → OmegaR R') → (Code → OmegaR R)` of `reindexOmega` to
tape-indexed predicates. -/
def reindexPred {R : Type u} {R' : Type v} {Code : Type w}
    (κ : R → R') (φ' : Code → OmegaR R') : Code → OmegaR R :=
  fun c ↦ reindexOmega κ (φ' c)

@[simp, grind =]
theorem reindexPred_apply {R : Type u} {R' : Type v} {Code : Type w}
    (κ : R → R') (φ' : Code → OmegaR R') (c : Code) (r : R) :
    reindexPred κ φ' c r = φ' c (κ r) := rfl

@[simp, grind =]
theorem reindexPred_id {R : Type u} {Code : Type w} (φ : Code → OmegaR R) :
    reindexPred (id : R → R) φ = φ := rfl

/-- Contravariant composition law for `reindexPred`. -/
theorem reindexPred_comp {R₁ : Type u} {R₂ : Type v} {R₃ : Type w} {Code : Type z}
    (κ₁ : R₁ → R₂) (κ₂ : R₂ → R₃) (φ : Code → OmegaR R₃) :
    reindexPred (κ₂ ∘ κ₁) φ = reindexPred κ₁ (reindexPred κ₂ φ) := rfl

@[simp, grind =]
theorem reindexPred_liftConstOmega {R : Type u} {R' : Type v} {X : Type w}
    (κ : R → R') (ψ₀ : X → unitInterval) :
    reindexPred κ (liftConstOmega (R := R') ψ₀) = liftConstOmega (R := R) ψ₀ := rfl

@[simp, grind =]
theorem reindexPred_crispPost {R : Type u} {R' : Type v} {X : Type w}
    (κ : R → R') (P : Set X) :
    reindexPred κ (crispPost (R := R') P) = crispPost (R := R) P := rfl

/-- Monotonicity of `reindexPred κ` with respect to the pointwise order. -/
theorem reindexPred_mono {R : Type u} {R' : Type v} {Code : Type w} (κ : R → R')
    {φ' ψ' : Code → OmegaR R'} (h : φ' ≤ ψ') : reindexPred κ φ' ≤ reindexPred κ ψ' :=
  fun c r ↦ h c (κ r)

section ReindexMeasAndTransport

variable {R : Type u} [MeasurableSpace R] {R' : Type v} [MeasurableSpace R']

/-- Precomposition reindexing `OmegaMeas R' → OmegaMeas R` of measurable tape truth values along a
measurable tape map `κ : R → R'`. -/
def reindexOmegaMeas (κ : R → R') (hκ : Measurable κ) (α' : OmegaMeas R') : OmegaMeas R where
  toFun := reindexOmega κ α'
  measurable_toFun := by exact α'.measurable.comp hκ

@[simp, grind =]
theorem reindexOmegaMeas_apply (κ : R → R') (hκ : Measurable κ) (α' : OmegaMeas R') (r : R) :
    reindexOmegaMeas κ hκ α' r = α' (κ r) := rfl

/-- Underlying `OmegaR R` function of `reindexOmegaMeas κ hκ α'`. -/
theorem toFun_reindexOmegaMeas (κ : R → R') (hκ : Measurable κ) (α' : OmegaMeas R') :
    (reindexOmegaMeas κ hκ α' : OmegaR R) = reindexOmega κ α' := rfl

@[simp, grind =]
theorem reindexOmegaMeas_id (α : OmegaMeas R) :
    reindexOmegaMeas (id : R → R) measurable_id α = α := OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexOmegaMeas_top (κ : R → R') (hκ : Measurable κ) :
    reindexOmegaMeas κ hκ (⊤ : OmegaMeas R') = ⊤ := OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexOmegaMeas_bot (κ : R → R') (hκ : Measurable κ) :
    reindexOmegaMeas κ hκ (⊥ : OmegaMeas R') = ⊥ := OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexOmegaMeas_inf (κ : R → R') (hκ : Measurable κ) (α' β' : OmegaMeas R') :
    reindexOmegaMeas κ hκ (α' ⊓ β') = reindexOmegaMeas κ hκ α' ⊓ reindexOmegaMeas κ hκ β' :=
  OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexOmegaMeas_sup (κ : R → R') (hκ : Measurable κ) (α' β' : OmegaMeas R') :
    reindexOmegaMeas κ hκ (α' ⊔ β') = reindexOmegaMeas κ hκ α' ⊔ reindexOmegaMeas κ hκ β' :=
  OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexOmegaMeas_himp (κ : R → R') (hκ : Measurable κ) (α' β' : OmegaMeas R') :
    reindexOmegaMeas κ hκ (α' ⇨ β') = reindexOmegaMeas κ hκ α' ⇨ reindexOmegaMeas κ hκ β' :=
  OmegaMeas.ext rfl

/-- Monotonicity of `reindexOmegaMeas κ hκ`. -/
theorem reindexOmegaMeas_mono (κ : R → R') (hκ : Measurable κ) {α' β' : OmegaMeas R'}
    (h : α' ≤ β') : reindexOmegaMeas κ hκ α' ≤ reindexOmegaMeas κ hκ β' :=
  fun r ↦ h (κ r)

/-- Pointwise extension of `reindexOmegaMeas` to measurable tape-indexed predicates
`Code → OmegaMeas R'`. -/
def reindexPredMeas {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    (φ' : Code → OmegaMeas R') : Code → OmegaMeas R :=
  fun c ↦ reindexOmegaMeas κ hκ (φ' c)

@[simp, grind =]
theorem reindexPredMeas_apply {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    (φ' : Code → OmegaMeas R') (c : Code) (r : R) :
    reindexPredMeas κ hκ φ' c r = φ' c (κ r) := rfl

@[simp, grind =]
theorem reindexPredMeas_id {Code : Type w} (φ : Code → OmegaMeas R) :
    reindexPredMeas (id : R → R) measurable_id φ = φ :=
  funext fun _ ↦ OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexPredMeas_liftConstOmegaMeas {X : Type w} (κ : R → R') (hκ : Measurable κ)
    (ψ₀ : X → unitInterval) :
    reindexPredMeas κ hκ (liftConstOmegaMeas (R := R') ψ₀) =
      liftConstOmegaMeas (R := R) ψ₀ :=
  funext fun _ ↦ OmegaMeas.ext rfl

@[simp, grind =]
theorem reindexPredMeas_crispPostMeas {X : Type w} (κ : R → R') (hκ : Measurable κ) (P : Set X) :
    reindexPredMeas κ hκ (crispPostMeas (R := R') P) = crispPostMeas (R := R) P :=
  funext fun _ ↦ OmegaMeas.ext rfl

/-- Monotonicity of `reindexPredMeas κ hκ`. -/
theorem reindexPredMeas_mono {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    {φ' ψ' : Code → OmegaMeas R'} (h : φ' ≤ ψ') :
    reindexPredMeas κ hκ φ' ≤ reindexPredMeas κ hκ ψ' :=
  fun c r ↦ h c (κ r)

/-- Tape reindexing along a measurable map `κ : R → R'` commutes strictly with `tapeModality`. -/
theorem reindexOmega_tapeModality {X : Type w}
    (κ : R → R') (hκ : Measurable κ) (m : TapeM R' X) (ψ' : X → OmegaR R') :
    reindexOmega κ (tapeModality m ψ') =
      tapeModality (reindexTapeM κ hκ m) (reindexPred κ ψ') := by
  ext r; cases h : m (κ r) <;> simp [h]

/-- Measurable counterpart: `reindexOmegaMeas` commutes strictly with `tapeModalityMeas` over
countable outcome spaces. -/
theorem reindexOmegaMeas_tapeModalityMeas {X : Type w} [Countable X]
    (κ : R → R') (hκ : Measurable κ) (m : TapeM R' X) (ψ' : X → OmegaMeas R') :
    reindexOmegaMeas κ hκ (tapeModalityMeas m ψ') =
      tapeModalityMeas (reindexTapeM κ hκ m) (reindexPredMeas κ hκ ψ') :=
  OmegaMeas.ext (reindexOmega_tapeModality κ hκ m (fun x ↦ ψ' x))

/-- Predicate asserting that a code translation `tr : Code → Code` realizes the measurable tape
map `κ : R → R'`, i.e., `κ^M(e ·_{R'} c) = tr(e) ·_R c` for all `e, c : Code`. -/
def RealizesTapeMap {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    (appR : Code → Code → TapeM R Code) (appR' : Code → Code → TapeM R' Code)
    (tr : Code → Code) : Prop :=
  ∀ e c : Code, reindexTapeM κ hκ (appR' e c) = appR (tr e) c

/-- Unfolding characterization of `RealizesTapeMap`. -/
theorem realizesTapeMap_def {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    (appR : Code → Code → TapeM R Code) (appR' : Code → Code → TapeM R' Code)
    (tr : Code → Code) :
    RealizesTapeMap κ hκ appR appR' tr ↔
      ∀ e c : Code, reindexTapeM κ hκ (appR' e c) = appR (tr e) c := Iff.rfl

/-- A measurable tape map `κ : R → R'` is realizable between `appR` and `appR'` if it admits a
uniform evidence-code translation `tr : Code → Code` satisfying `RealizesTapeMap`. -/
def IsRealizableTapeMap {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    (appR : Code → Code → TapeM R Code) (appR' : Code → Code → TapeM R' Code) : Prop :=
  ∃ tr : Code → Code, RealizesTapeMap κ hκ appR appR' tr

/-- Unfolding characterization of `IsRealizableTapeMap`. -/
theorem isRealizableTapeMap_def {Code : Type w} (κ : R → R') (hκ : Measurable κ)
    (appR : Code → Code → TapeM R Code) (appR' : Code → Code → TapeM R' Code) :
    IsRealizableTapeMap κ hκ appR appR' ↔
      ∃ tr : Code → Code, RealizesTapeMap κ hκ appR appR' tr := Iff.rfl

/-- Every measurable tape map `κ : R → R'` is realized by `id` between constant-tape lifts of a
deterministic partial application `app₀`. -/
theorem realizesTapeMap_constTapeApp {Code : Type w}
    (κ : R → R') (hκ : Measurable κ) (app₀ : Code → Code → PartialMonad Id Code) :
    RealizesTapeMap κ hκ (constTapeApp app₀) (constTapeApp app₀) id :=
  fun _ _ ↦ TapeM.ext rfl

/-- Proof-relevant entailment transport along a realizable tape map: if `tr` realizes `κ : R → R'`,
any entailment `φ' -[e]-> ψ'` in `efTape appR'` transports to
`(reindexPred κ φ') -[tr e]-> (reindexPred κ ψ')` in `efTape appR`. -/
theorem entails_efTape_of_realizesTapeMap {Code : Type w} {κ : R → R'} {hκ : Measurable κ}
    {appR : Code → Code → TapeM R Code} {appR' : Code → Code → TapeM R' Code}
    {tr : Code → Code} (htr : RealizesTapeMap κ hκ appR appR' tr)
    {φ' ψ' : Code → OmegaR R'} {e : Code}
    (hent : (efTape appR').Entails φ' e ψ') :
    (efTape appR).Entails (reindexPred κ φ') (tr e) (reindexPred κ ψ') := by
  rw [entails_efTape_iff] at hent ⊢
  intro c r
  have hstep := hent c (κ r)
  have hcomm := congrFun (reindexOmega_tapeModality κ hκ (appR' e c) ψ') r
  rw [reindexOmega_apply, htr e c] at hcomm
  exact hstep.trans_eq hcomm

/-- Existential evidence-transport corollary for `IsRealizableTapeMap`. -/
theorem IsRealizableTapeMap.exists_entails_efTape {Code : Type w} {κ : R → R'} {hκ : Measurable κ}
    {appR : Code → Code → TapeM R Code} {appR' : Code → Code → TapeM R' Code}
    (hreal : IsRealizableTapeMap κ hκ appR appR') {φ' ψ' : Code → OmegaR R'} {e : Code}
    (hent : (efTape appR').Entails φ' e ψ') :
    ∃ eR : Code, (efTape appR).Entails (reindexPred κ φ') eR (reindexPred κ ψ') := by
  rcases hreal with ⟨tr, htr⟩
  exact ⟨tr e, entails_efTape_of_realizesTapeMap htr hent⟩

/-- Pushforward tape measure `κ_* ρ := Measure.map κ ρ` on `(R', Σ')` along a tape map
`κ : R → R'`. -/
noncomputable def pushTapeMeasure (κ : R → R') (ρ : Measure R) : Measure R' :=
  Measure.map κ ρ

/-- Defining formula for `pushTapeMeasure` on measurable sets `B ⊆ R'`. -/
theorem pushTapeMeasure_apply {κ : R → R'} (hκ : Measurable κ) (ρ : Measure R)
    {B : Set R'} (hB : MeasurableSet B) :
    pushTapeMeasure κ ρ B = ρ (κ ⁻¹' B) :=
  Measure.map_apply hκ hB

/-- Pushing a probability measure `ρ` forward along a measurable tape map `κ` yields a probability
measure on `R'`. -/
theorem isProbabilityMeasure_pushTapeMeasure {κ : R → R'} (hκ : Measurable κ)
    (ρ : Measure R) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (pushTapeMeasure κ ρ) :=
  ⟨by rw [pushTapeMeasure_apply hκ ρ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Compatibility between outcome laws `tapeLaw`, computation reindexing `reindexTapeM`, and
tape-measure pushforward `pushTapeMeasure`. -/
theorem tapeLaw_reindexTapeM {X : Type w} {κ : R → R'} (hκ : Measurable κ)
    (ρ : Measure R) (m : TapeM R' X) :
    tapeLaw ρ (reindexTapeM κ hκ m) = tapeLaw (pushTapeMeasure κ ρ) m :=
  (Measure.map_map m.measurable hκ).symm

/-- Expectation extraction commutes with tape reindexing: for any measurable `κ : R → R'`,
probability measure `ρ` on `R`, and measurable observable `α' : OmegaMeas R'`,
`E_ρ(κ^Ω(α')) = E_{κ_* ρ}(α')`. -/
theorem expectExtract_reindexOmegaMeas {κ : R → R'} (hκ : Measurable κ)
    (ρ : Measure R) [IsProbabilityMeasure ρ] (α' : OmegaMeas R') :
    expectExtract ρ (reindexOmegaMeas κ hκ α') =
      @expectExtract _ _ (pushTapeMeasure κ ρ)
        (isProbabilityMeasure_pushTapeMeasure hκ ρ) α' := by
  have : IsProbabilityMeasure (pushTapeMeasure κ ρ) :=
    isProbabilityMeasure_pushTapeMeasure hκ ρ
  apply Subtype.ext
  rw [coe_expectExtract, coe_expectExtract, pushTapeMeasure,
    integral_map hκ.aemeasurable α'.measurable_coe_real.aestronglyMeasurable]
  rfl

/-- Combined numeric transport along a realizable tape map: if `tr` realizes `κ : R → R'` and
`φ' -[e]-> ψ'` holds in `efTape appR'`, then the compiled code `tr e` satisfies the extracted
numeric bound over `R` under `ρ`, coinciding with the pushforward bound under `κ_* ρ`. -/
theorem expectExtract_le_of_entails_of_realizesTapeMap {Code : Type w} [Countable Code]
    {κ : R → R'} (hκ : Measurable κ) (ρ : Measure R) [IsProbabilityMeasure ρ]
    {appR : Code → Code → TapeM R Code} {appR' : Code → Code → TapeM R' Code}
    {tr : Code → Code} (htr : RealizesTapeMap κ hκ appR appR' tr)
    (φ' ψ' : Code → OmegaMeas R') {e : Code}
    (hent : (efTape appR').Entails (fun c ↦ (φ' c : OmegaR R')) e (fun c ↦ (ψ' c : OmegaR R')))
    (c : Code) :
    expectExtract ρ (reindexPredMeas κ hκ φ' c) ≤
      expectExtract ρ (tapeModalityMeas (appR (tr e) c) (reindexPredMeas κ hκ ψ')) ∧
    @expectExtract _ _ (pushTapeMeasure κ ρ)
        (isProbabilityMeasure_pushTapeMeasure hκ ρ) (φ' c) ≤
      expectExtract ρ (tapeModalityMeas (appR (tr e) c) (reindexPredMeas κ hκ ψ')) := by
  have htrans := entails_efTape_of_realizesTapeMap htr hent
  have hle :
      expectExtract ρ (reindexPredMeas κ hκ φ' c) ≤
        expectExtract ρ (tapeModalityMeas (appR (tr e) c) (reindexPredMeas κ hκ ψ')) :=
    expectExtract_le_of_entails_efTape ρ appR
      (reindexPredMeas κ hκ φ') (reindexPredMeas κ hκ ψ') (tr e) htrans c
  exact ⟨hle, (expectExtract_reindexOmegaMeas hκ ρ (φ' c)).symm.trans_le hle⟩

end ReindexMeasAndTransport

section ReindexComposition

/-- Contravariant composition law for `reindexOmegaMeas`. -/
theorem reindexOmegaMeas_comp {R₁ : Type u} [MeasurableSpace R₁] {R₂ : Type v} [MeasurableSpace R₂]
    {R₃ : Type w} [MeasurableSpace R₃] {κ₁ : R₁ → R₂} (hκ₁ : Measurable κ₁)
    {κ₂ : R₂ → R₃} (hκ₂ : Measurable κ₂) (α : OmegaMeas R₃) :
    reindexOmegaMeas (κ₂ ∘ κ₁) (hκ₂.comp hκ₁) α =
      reindexOmegaMeas κ₁ hκ₁ (reindexOmegaMeas κ₂ hκ₂ α) := OmegaMeas.ext rfl

/-- Contravariant composition law for `reindexPredMeas`. -/
theorem reindexPredMeas_comp {R₁ : Type u} [MeasurableSpace R₁] {R₂ : Type v} [MeasurableSpace R₂]
    {R₃ : Type w} [MeasurableSpace R₃] {Code : Type z}
    {κ₁ : R₁ → R₂} (hκ₁ : Measurable κ₁) {κ₂ : R₂ → R₃} (hκ₂ : Measurable κ₂)
    (φ : Code → OmegaMeas R₃) :
    reindexPredMeas (κ₂ ∘ κ₁) (hκ₂.comp hκ₁) φ =
      reindexPredMeas κ₁ hκ₁ (reindexPredMeas κ₂ hκ₂ φ) :=
  funext fun _ ↦ OmegaMeas.ext rfl

/-- Identity tape map is realized by the identity code translation `id`. -/
theorem RealizesTapeMap.id {R : Type u} [MeasurableSpace R] {Code : Type w}
    (app : Code → Code → TapeM R Code) :
    RealizesTapeMap (_root_.id : R → R) measurable_id app app _root_.id :=
  fun e c ↦ reindexTapeM_id (app e c)

/-- Identity tape map is realizable for any tape application `app`. -/
theorem IsRealizableTapeMap.id {R : Type u} [MeasurableSpace R] {Code : Type w}
    (app : Code → Code → TapeM R Code) :
    IsRealizableTapeMap (_root_.id : R → R) measurable_id app app :=
  ⟨_root_.id, RealizesTapeMap.id app⟩

/-- Composition of realizable tape maps: if `tr₁` realizes `κ₁ : R₁ → R₂` and `tr₂` realizes
`κ₂ : R₂ → R₃`, then `tr₁ ∘ tr₂` realizes `κ₂ ∘ κ₁ : R₁ → R₃`. -/
theorem RealizesTapeMap.comp {R₁ : Type u} [MeasurableSpace R₁] {R₂ : Type v} [MeasurableSpace R₂]
    {R₃ : Type w} [MeasurableSpace R₃] {Code : Type z}
    {κ₁ : R₁ → R₂} {hκ₁ : Measurable κ₁} {κ₂ : R₂ → R₃} {hκ₂ : Measurable κ₂}
    {app₁ : Code → Code → TapeM R₁ Code} {app₂ : Code → Code → TapeM R₂ Code}
    {app₃ : Code → Code → TapeM R₃ Code} {tr₁ tr₂ : Code → Code}
    (htr₁ : RealizesTapeMap κ₁ hκ₁ app₁ app₂ tr₁)
    (htr₂ : RealizesTapeMap κ₂ hκ₂ app₂ app₃ tr₂) :
    RealizesTapeMap (κ₂ ∘ κ₁) (hκ₂.comp hκ₁) app₁ app₃ (tr₁ ∘ tr₂) := by
  intro e c
  rw [reindexTapeM_comp hκ₁ hκ₂, htr₂ e c, htr₁ (tr₂ e) c]
  rfl

/-- Closure of `IsRealizableTapeMap` under composition of measurable tape maps. -/
theorem IsRealizableTapeMap.comp {R₁ : Type u} [MeasurableSpace R₁]
    {R₂ : Type v} [MeasurableSpace R₂] {R₃ : Type w} [MeasurableSpace R₃] {Code : Type z}
    {κ₁ : R₁ → R₂} {hκ₁ : Measurable κ₁} {κ₂ : R₂ → R₃} {hκ₂ : Measurable κ₂}
    {app₁ : Code → Code → TapeM R₁ Code} {app₂ : Code → Code → TapeM R₂ Code}
    {app₃ : Code → Code → TapeM R₃ Code}
    (h₁ : IsRealizableTapeMap κ₁ hκ₁ app₁ app₂)
    (h₂ : IsRealizableTapeMap κ₂ hκ₂ app₂ app₃) :
    IsRealizableTapeMap (κ₂ ∘ κ₁) (hκ₂.comp hκ₁) app₁ app₃ := by
  rcases h₁ with ⟨tr₁, htr₁⟩
  rcases h₂ with ⟨tr₂, htr₂⟩
  exact ⟨tr₁ ∘ tr₂, htr₁.comp htr₂⟩

@[simp, grind =]
theorem pushTapeMeasure_id {R : Type u} [MeasurableSpace R] (ρ : Measure R) :
    pushTapeMeasure (id : R → R) ρ = ρ := Measure.map_id

/-- Functoriality of `pushTapeMeasure` under composition of measurable tape maps. -/
theorem pushTapeMeasure_comp {R₁ : Type u} [MeasurableSpace R₁]
    {R₂ : Type v} [MeasurableSpace R₂] {R₃ : Type w} [MeasurableSpace R₃]
    {κ₁ : R₁ → R₂} (hκ₁ : Measurable κ₁) {κ₂ : R₂ → R₃} (hκ₂ : Measurable κ₂)
    (ρ : Measure R₁) :
    pushTapeMeasure (κ₂ ∘ κ₁) ρ = pushTapeMeasure κ₂ (pushTapeMeasure κ₁ ρ) :=
  (Measure.map_map hκ₂ hκ₁).symm

end ReindexComposition

end Papers.arxiv_2605_07259

end
