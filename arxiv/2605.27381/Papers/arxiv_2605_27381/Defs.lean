module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien-Ping Lu, "A Relative-Computability
   Theory of Self-Improving Agents", arXiv:2605.27381, https://arxiv.org/abs/2605.27381.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.IteratedLimit
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.TuringDegree
public import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Definitions for Relative Computability, Iterative Revision, and Capability Internalization

This module formalizes all classical preliminaries and framework definitions of Chien-Ping Lu,
*"A Relative-Computability Theory of Self-Improving Agents"* (titled *"The Computational Boundary
of Inference: Capability Internalization, Training, and the Turing Jump"* in the compiled TeX,
`arXiv:2605.27381`), built directly on `Mathlib`, `TauCeti`, and `PaperLib` oracle-computability
carriers:

* **Section 2 (`main.tex:134-169`, Preliminaries)**:
  - Characteristic function `charFun` (`main.tex:138-139`), set-level Turing reducibility
    `SetTuringReducible` ($B \leq_T A$) and strict Turing reducibility `StrictSetTuringReducible`
    ($A <_T B$, `main.tex:139-140`).
  - Standard relative enumeration `oracleEval` ($\Phi_e^A(x)$) and the Turing jump `turingJump`
    ($A' = \mathrm{Set.jump}\, A$, `main.tex:142-147`).
  - Computational layer `computationalLayer` ($\mathcal{C}(A) = \{B : B \leq_T A\}$,
    `main.tex:154-159`) and relative limit-computability `IsLimitComputableIn` (`main.tex:161-163`).
* **Section 3 & Section 7 (`main.tex:170-199, 352-354`, Modeling Iterative Revision)**:
  - Set decision by an $A$-oracle machine index `DecidesSet` (`main.tex:139, 240`).
  - Finite internal revision process `FiniteInternalRevisionProcess` and its generated index
    sequence `stageIndex` ($e_{s+1} = F(e_s)$, `main.tex:174-179`).
  - One-level stable revision process `OneLevelStableRevisionProcess`, stabilized output
    `limitFun`, and set outcome `OneLevelStableRevisionProcess.HasSetOutcome` (`main.tex:181-187`).
  - Two-level nested stable revision process `TwoLevelStableRevisionProcess`, inner/outer limit
    maps `innerLimit`/`outerLimit`, and set outcome `TwoLevelStableRevisionProcess.HasSetOutcome`
    (`main.tex:189-199`), together with general $n$-level nested stable revision
    `NLevelStableRevisionProcess` (`main.tex:352-354`).
* **Section 8 (`main.tex:373-403`, Fixed Systems, External Guidance, and Internalization)**:
  - Settled deployed system `SettledDeployedSystem` (`main.tex:377-379`).
  - Inductive finite-composition combinators `InferenceTimeProcedure` and inference-realizability
    `IsInferenceRealizable` (`main.tex:381-383`).
  - External guidance resources `IsExternalGuidanceResource`, externally essential guidance
    `IsExternallyEssentialGuidance` and `IsExternallyEssentialTask` (`main.tex:393-399`).
  - Successor systems `IsSuccessorSystem` and capability internalization `CapabilityInternalizes`
    (`main.tex:401-403`).
-/

public section

open Denumerable Encodable Filter PaperLib TauCeti.Approximation TauCeti.Oracle.Single

namespace Papers.arxiv_2605_27381

/-! ### Section 2: Preliminaries (`main.tex:134-169`) -/

/-- Characteristic function $\chi_B \colon \mathbb{N} \to \{0, 1\} \subseteq \mathbb{N}$ of a set
$B \subseteq \mathbb{N}$ (`main.tex:138-139`), equal to `1` on $B$ and `0` outside $B$. -/
public noncomputable abbrev charFun (B : Set ℕ) : ℕ → ℕ :=
  B.indicator 1

/-- Set-level Turing reducibility $B \leq_T A$ (`main.tex:139-140`), defined via `Mathlib`'s
`TuringReducible` on the canonical set-oracle partial functions `B.oracle` and `A.oracle`. -/
public def SetTuringReducible (B A : Set ℕ) : Prop :=
  TuringReducible B.oracle A.oracle

/-- Strict Turing reducibility $A <_T B$ (`main.tex:140`), holding when $A \leq_T B$ and
$B \not\leq_T A$. -/
public def StrictSetTuringReducible (A B : Set ℕ) : Prop :=
  SetTuringReducible A B ∧ ¬SetTuringReducible B A

/-- Set-level Turing equivalence $A \equiv_T B$ ($A \leq_T B$ and $B \leq_T A$). -/
public def SetTuringEquivalent (A B : Set ℕ) : Prop :=
  TuringEquivalent A.oracle B.oracle

/-- Standard enumeration $\Phi_e^A$ of partial oracle-computable functions relative to $A$
(`main.tex:143`), given by `TauCeti.Oracle.Single.Code.eval` on the `e`-th single-oracle code. -/
public noncomputable def oracleEval (A : Set ℕ) (e : ℕ) : ℕ →. ℕ :=
  Code.eval A.oracle (ofNat Code e)

/-- The Turing jump $A' = \{e \in \mathbb{N} : \Phi_e^A(e)\downarrow\}$ (`main.tex:142-147`),
recalling `TauCeti`'s `Set.jump`. -/
public abbrev turingJump (A : Set ℕ) : Set ℕ :=
  Set.jump A

/-- The computational layer $\mathcal{C}(A) = \{B \subseteq \mathbb{N} : B \leq_T A\}$ relative to
an oracle $A$ (`main.tex:154-159`). -/
public def computationalLayer (A : Set ℕ) : Set (Set ℕ) :=
  {B : Set ℕ | SetTuringReducible B A}

/-- A set $B \subseteq \mathbb{N}$ is limit-computable relative to $A$ (`main.tex:161-163`) if
there exists an $A$-computable total approximation $g(x, s)$ whose pointwise limit as $s \to \infty$
equals $\chi_B(x)$ for every $x \in \mathbb{N}$. -/
public def IsLimitComputableIn (B A : Set ℕ) : Prop :=
  ∃ g : ℕ → ℕ → ℕ, ComputableIn₂ {A.oracle} g ∧ ∀ x, ∀ᶠ s in atTop, g x s = charFun B x

/-! #### Basic semantic lemmas for Section 2 -/

/-- Membership in `computationalLayer A` is `SetTuringReducible B A`. -/
@[simp]
public theorem mem_computationalLayer_iff {A B : Set ℕ} :
    B ∈ computationalLayer A ↔ SetTuringReducible B A := by
  rfl

/-- Bridge between `SetTuringReducible B A` and `Mathlib`'s `TuringReducible B.oracle A.oracle`. -/
public theorem setTuringReducible_iff_turingReducible {B A : Set ℕ} :
    SetTuringReducible B A ↔ TuringReducible B.oracle A.oracle := by
  rfl

/-- Characterization of `StrictSetTuringReducible A B`. -/
public theorem strictSetTuringReducible_iff {A B : Set ℕ} :
    StrictSetTuringReducible A B ↔ SetTuringReducible A B ∧ ¬SetTuringReducible B A := by
  rfl

/-- Characterization of `IsLimitComputableIn B A`. -/
public theorem isLimitComputableIn_iff {B A : Set ℕ} :
    IsLimitComputableIn B A ↔
      ∃ g : ℕ → ℕ → ℕ, ComputableIn₂ {A.oracle} g ∧ ∀ x, ∀ᶠ s in atTop, g x s = charFun B x := by
  rfl

/-- Bridge between `SetTuringReducible B A` and `ComputableIn` of $\chi_B$. -/
public theorem setTuringReducible_iff_computableIn_charFun {B A : Set ℕ} :
    SetTuringReducible B A ↔ ComputableIn {A.oracle} (charFun B) :=
  B.turingReducible_iff_computableIn_indicator A.oracle

/-- Characterization of `SetTuringReducible B A` via existence of an $A$-oracle machine computing
$\chi_B$ (`main.tex:139`). -/
public theorem setTuringReducible_iff_exists_oracleEval {B A : Set ℕ} :
    SetTuringReducible B A ↔ ∃ e : ℕ, oracleEval A e = B.oracle := by
  rw [SetTuringReducible, Code.turingReducible_iff_exists_code]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨encode c, ?_⟩, fun ⟨e, he⟩ ↦ ⟨ofNat Code e, he⟩⟩
  rw [oracleEval, ofNat_encode]
  exact hc

/-- Reflexivity of `SetTuringReducible`. -/
@[refl]
public theorem SetTuringReducible.refl (A : Set ℕ) : SetTuringReducible A A :=
  TuringReducible.refl A.oracle

/-- Transitivity of `SetTuringReducible`. -/
public theorem SetTuringReducible.trans {A B C : Set ℕ}
    (h₁ : SetTuringReducible A B) (h₂ : SetTuringReducible B C) :
    SetTuringReducible A C :=
  TuringReducible.trans h₁ h₂

/-- Every oracle $A$ lies in its own computational layer $\mathcal{C}(A)$. -/
public theorem self_mem_computationalLayer (A : Set ℕ) : A ∈ computationalLayer A :=
  SetTuringReducible.refl A

/-- Irreflexivity of `StrictSetTuringReducible`. -/
public theorem StrictSetTuringReducible.irrefl (A : Set ℕ) :
    ¬StrictSetTuringReducible A A :=
  fun h ↦ h.2 h.1

/-- Membership in `turingJump A` holds if and only if $\Phi_e^A(e)\downarrow$ (`main.tex:145`). -/
public theorem mem_turingJump_iff {A : Set ℕ} {e : ℕ} :
    e ∈ turingJump A ↔ (oracleEval A e e).Dom :=
  Set.mem_jump

/-- Bridge between `IsLimitComputableIn B A` (argument order $g(x, s)$ of `main.tex:162`) and
stage-first `TauCeti.Approximation.Converges` ($f(s, x)$). -/
public theorem isLimitComputableIn_iff_exists_converges {B A : Set ℕ} :
    IsLimitComputableIn B A ↔
      ∃ f : ℕ → ℕ → ℕ, ComputableIn₂ {A.oracle} f ∧ Converges f (B.indicator 1) := by
  constructor
  · rintro ⟨g, hg, hlim⟩
    exact ⟨Function.swap g, hg.comp (Primrec.snd.pair Primrec.fst).computableIn,
      converges_iff_eventually.mpr hlim⟩
  · rintro ⟨f, hf, hlim⟩
    exact ⟨Function.swap f, hf.comp (Primrec.snd.pair Primrec.fst).computableIn,
      converges_iff_eventually.mp hlim⟩

/-! ### Section 3 & Section 7: Modeling Iterative Revision (`main.tex:170-199, 352-354`) -/

/-- The $A$-oracle machine with index $e$ decides the set $B \subseteq \mathbb{N}$
(`main.tex:139, 240`) when $\Phi_e^A$ computes the total characteristic oracle `B.oracle`. -/
public def DecidesSet (A : Set ℕ) (e : ℕ) (B : Set ℕ) : Prop :=
  oracleEval A e = B.oracle

/-- Characterization of `DecidesSet A e B` via `oracleEval`. -/
public theorem decidesSet_iff {A : Set ℕ} {e : ℕ} {B : Set ℕ} :
    DecidesSet A e B ↔ oracleEval A e = B.oracle := by
  rfl

/-- The constant-zero code `Code.zero` decides the empty set relative to every oracle $A$. -/
public theorem decidesSet_encode_zero (A : Set ℕ) :
    DecidesSet A (encode Code.zero) ∅ := by
  rw [DecidesSet, oracleEval, ofNat_encode]
  ext n y
  simp [Code.eval_zero]

/-- The direct oracle-query code `Code.oracle` decides the oracle set $A$ itself. -/
public theorem decidesSet_encode_oracle (A : Set ℕ) :
    DecidesSet A (encode Code.oracle) A := by
  rw [DecidesSet, oracleEval, ofNat_encode, Code.eval_oracle]

/-- At most one set $B \subseteq \mathbb{N}$ is decided by a given $A$-oracle machine index $e$. -/
public theorem DecidesSet.unique {A : Set ℕ} {e : ℕ} {B₁ B₂ : Set ℕ}
    (h₁ : DecidesSet A e B₁) (h₂ : DecidesSet A e B₂) : B₁ = B₂ := by
  ext n
  have h := congrFun (h₁.symm.trans h₂) n
  by_cases hn₁ : n ∈ B₁ <;> by_cases hn₂ : n ∈ B₂ <;> simp [hn₁, hn₂] at h ⊢

/-- A finite internal revision process over $A$ (`main.tex:174-179`): an $A$-computable total
update rule $F \colon \mathbb{N} \to \mathbb{N}$ on indices of $A$-oracle machines together with a
starting index $e_0 \in \mathbb{N}$. -/
@[ext]
public structure FiniteInternalRevisionProcess (A : Set ℕ) where
  /-- The $A$-computable index update rule $F$. -/
  step : ℕ → ℕ
  /-- Oracle computability of $F$ relative to $A$. -/
  computableIn_step : ComputableIn {A.oracle} step
  /-- Starting $A$-oracle machine index $e_0$. -/
  initIndex : ℕ

/-- The generated sequence of machine indices $e_0 = \mathrm{initIndex}$,
$e_{s+1} = F(e_s)$ (`main.tex:176-178`). -/
public def FiniteInternalRevisionProcess.stageIndex {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) : ℕ → ℕ
  | 0 => P.initIndex
  | s + 1 => P.step (P.stageIndex s)

@[simp]
public theorem FiniteInternalRevisionProcess.stageIndex_zero {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) :
    P.stageIndex 0 = P.initIndex := by
  rfl

@[simp]
public theorem FiniteInternalRevisionProcess.stageIndex_succ {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) (s : ℕ) :
    P.stageIndex (s + 1) = P.step (P.stageIndex s) := by
  rfl

/-- `stageIndex s` agrees with the `s`-fold iterate `P.step^[s] P.initIndex`. -/
public theorem FiniteInternalRevisionProcess.stageIndex_eq_iterate {A : Set ℕ}
    (P : FiniteInternalRevisionProcess A) (s : ℕ) :
    P.stageIndex s = P.step^[s] P.initIndex := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stageIndex_succ, ih, Function.iterate_succ_apply']

/-- A one-level stable revision process over $A$ (`main.tex:181-187`): an $A$-computable
approximation $g(x, s)$ such that for every input $x$ the discrete limit $\lim_{s \to \infty}
g(x,s)$
exists. -/
@[ext]
public structure OneLevelStableRevisionProcess (A : Set ℕ) where
  /-- Stagewise approximation $g(x, s)$. -/
  approx : ℕ → ℕ → ℕ
  /-- Uniform $A$-computability of $(x, s) \mapsto g(x, s)$. -/
  computableIn_approx : ComputableIn₂ {A.oracle} approx
  /-- Pointwise stabilization $\lim_{s \to \infty} g(x, s)$ for every $x \in \mathbb{N}$. -/
  exists_limit : ∀ x, ∃ y, ∀ᶠ s in atTop, approx x s = y

/-- The stabilized limit output $x \mapsto \lim_{s \to \infty} g(x, s)$ of a one-level stable
revision process (`main.tex:184, 279`). -/
public noncomputable def OneLevelStableRevisionProcess.limitFun {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) (x : ℕ) : ℕ :=
  (P.exists_limit x).choose

/-- For every input $x$, `P.approx x s` eventually equals `P.limitFun x`. -/
public theorem OneLevelStableRevisionProcess.eventually_eq_limitFun {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) (x : ℕ) :
    ∀ᶠ s in atTop, P.approx x s = P.limitFun x :=
  (P.exists_limit x).choose_spec

/-- Stage-first `Converges` formulation of `P.limitFun`. -/
public theorem OneLevelStableRevisionProcess.converges_swap_limitFun {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) :
    Converges (Function.swap P.approx) P.limitFun :=
  converges_iff_eventually.mpr P.eventually_eq_limitFun

/-- Uniqueness of `P.limitFun`: any function eventually equal to `P.approx x s` at every `x`
coincides with `P.limitFun`. -/
public theorem OneLevelStableRevisionProcess.limitFun_eq_of_eventually {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) {f : ℕ → ℕ}
    (hf : ∀ x, ∀ᶠ s in atTop, P.approx x s = f x) :
    P.limitFun = f :=
  P.converges_swap_limitFun.unique (converges_iff_eventually.mpr hf)

/-- A set $B \subseteq \mathbb{N}$ is the stabilized outcome of a one-level stable revision process
`P` (`main.tex:266, 270`) when `P.limitFun` equals $\chi_B$. -/
public def OneLevelStableRevisionProcess.HasSetOutcome {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) (B : Set ℕ) : Prop :=
  P.limitFun = charFun B

/-- Equality characterization of `OneLevelStableRevisionProcess.HasSetOutcome`. -/
public theorem OneLevelStableRevisionProcess.hasSetOutcome_eq_iff {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) {B : Set ℕ} :
    P.HasSetOutcome B ↔ P.limitFun = charFun B := by
  rfl

/-- Pointwise characterization of `OneLevelStableRevisionProcess.HasSetOutcome`. -/
public theorem OneLevelStableRevisionProcess.hasSetOutcome_iff {A : Set ℕ}
    (P : OneLevelStableRevisionProcess A) {B : Set ℕ} :
    P.HasSetOutcome B ↔ ∀ x, ∀ᶠ s in atTop, P.approx x s = charFun B x :=
  ⟨fun h x ↦ h ▸ P.eventually_eq_limitFun x, fun h ↦ P.limitFun_eq_of_eventually h⟩

/-- A two-level nested stable revision process over $A$ (`main.tex:189-199`): an $A$-computable
three-argument function $h(x, s, t)$ whose inner limit $g(x, s) = \lim_{t \to \infty} h(x, s, t)$
exists for every pair $(x, s)$, and whose outer limit $\lim_{s \to \infty} g(x, s)$ exists for
every $x$. -/
@[ext]
public structure TwoLevelStableRevisionProcess (A : Set ℕ) where
  /-- Nested approximation $h(x, s, t)$. -/
  approx : ℕ → ℕ → ℕ → ℕ
  /-- Uniform $A$-computability of $(x, s, t) \mapsto h(x, s, t)$. -/
  computableIn_approx :
    ComputableIn {A.oracle} (fun p : ℕ × ℕ × ℕ ↦ approx p.1 p.2.1 p.2.2)
  /-- Existence of both the inner limit $g(x, s) = \lim_{t \to \infty} h(x, s, t)$ and the outer
  limit $\lim_{s \to \infty} g(x, s)$. -/
  exists_nested_limit :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ x s, ∀ᶠ t in atTop, approx x s t = g x s) ∧
      ∀ x, ∃ z, ∀ᶠ s in atTop, g x s = z

/-- The inner limit function $g(x, s) = \lim_{t \to \infty} h(x, s, t)$ of a two-level nested
stable revision process (`main.tex:192`). -/
public noncomputable def TwoLevelStableRevisionProcess.innerLimit {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) : ℕ → ℕ → ℕ :=
  P.exists_nested_limit.choose

/-- For every $(x, s)$, `P.approx x s t` eventually equals `P.innerLimit x s` as $t \to \infty$. -/
public theorem TwoLevelStableRevisionProcess.eventually_eq_innerLimit {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) (x s : ℕ) :
    ∀ᶠ t in atTop, P.approx x s t = P.innerLimit x s :=
  P.exists_nested_limit.choose_spec.1 x s

/-- Uniqueness of `P.innerLimit`. -/
public theorem TwoLevelStableRevisionProcess.innerLimit_eq_of_eventually {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) {g : ℕ → ℕ → ℕ}
    (hg : ∀ x s, ∀ᶠ t in atTop, P.approx x s t = g x s) :
    P.innerLimit = g := by
  ext x s
  have h₁ : Converges (fun t (_ : Unit) ↦ P.approx x s t) (fun _ ↦ P.innerLimit x s) :=
    converges_iff_eventually.mpr fun _ ↦ P.eventually_eq_innerLimit x s
  have h₂ : Converges (fun t (_ : Unit) ↦ P.approx x s t) (fun _ ↦ g x s) :=
    converges_iff_eventually.mpr fun _ ↦ hg x s
  exact congrFun (h₁.unique h₂) ()

/-- The outer stabilized limit $x \mapsto \lim_{s \to \infty} g(x, s)$ of a two-level nested stable
revision process (`main.tex:196`). -/
public noncomputable def TwoLevelStableRevisionProcess.outerLimit {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) (x : ℕ) : ℕ :=
  (P.exists_nested_limit.choose_spec.2 x).choose

/-- For every $x$, `P.innerLimit x s` eventually equals `P.outerLimit x` as $s \to \infty$. -/
public theorem TwoLevelStableRevisionProcess.eventually_eq_outerLimit {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) (x : ℕ) :
    ∀ᶠ s in atTop, P.innerLimit x s = P.outerLimit x :=
  (P.exists_nested_limit.choose_spec.2 x).choose_spec

/-- Uniqueness of `P.outerLimit`. -/
public theorem TwoLevelStableRevisionProcess.outerLimit_eq_of_eventually {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) {f : ℕ → ℕ}
    (hf : ∀ x, ∀ᶠ s in atTop, P.innerLimit x s = f x) :
    P.outerLimit = f :=
  Converges.unique (f := Function.swap P.innerLimit)
    (converges_iff_eventually.mpr P.eventually_eq_outerLimit)
    (converges_iff_eventually.mpr hf)

/-- A set $B \subseteq \mathbb{N}$ is the stabilized outcome of a two-level nested stable revision
process `P` (`main.tex:300`) when `P.outerLimit` equals $\chi_B$. -/
public def TwoLevelStableRevisionProcess.HasSetOutcome {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) (B : Set ℕ) : Prop :=
  P.outerLimit = charFun B

/-- Characterization of `TwoLevelStableRevisionProcess.HasSetOutcome` in terms of an intermediate
inner limit $g(x, s)$. -/
public theorem TwoLevelStableRevisionProcess.hasSetOutcome_iff {A : Set ℕ}
    (P : TwoLevelStableRevisionProcess A) {B : Set ℕ} :
    P.HasSetOutcome B ↔
      ∃ g : ℕ → ℕ → ℕ,
        (∀ x s, ∀ᶠ t in atTop, P.approx x s t = g x s) ∧
        ∀ x, ∀ᶠ s in atTop, g x s = charFun B x := by
  constructor
  · intro h
    exact ⟨P.innerLimit, P.eventually_eq_innerLimit, fun x ↦ h ▸ P.eventually_eq_outerLimit x⟩
  · rintro ⟨g, hg_in, hg_out⟩
    have hg_eq : P.innerLimit = g := P.innerLimit_eq_of_eventually hg_in
    exact P.outerLimit_eq_of_eventually (hg_eq ▸ hg_out)

/-- An $n$-level nested stable revision process over $A$ (`main.tex:352-354`): an $A$-computable
stage family indexed by `PaperLib.Approximation.StageTuple n` whose $n$-fold nested pointwise limit
exists on $\mathbb{N}$. -/
@[ext]
public structure NLevelStableRevisionProcess (A : Set ℕ) (n : ℕ) where
  /-- Stage-indexed approximation `(s₁, …, sₙ) ↦ x ↦ h(x, s₁, …, sₙ)`. -/
  approx : PaperLib.Approximation.StageTuple n → ℕ → ℕ
  /-- Uniform $A$-computability of `approx`. -/
  computableIn_approx : ComputableIn₂ {A.oracle} approx
  /-- Existence of the $n$-fold nested pointwise limit. -/
  exists_limit : ∃ f : ℕ → ℕ, PaperLib.Approximation.IteratedConverges n approx f

/-- The stabilized limit output of an $n$-level nested stable revision process. -/
public noncomputable def NLevelStableRevisionProcess.limitFun {A : Set ℕ} {n : ℕ}
    (P : NLevelStableRevisionProcess A n) : ℕ → ℕ :=
  P.exists_limit.choose

/-- `P.approx` stabilizes to `P.limitFun` by $n$-fold iterated limits. -/
public theorem NLevelStableRevisionProcess.iteratedConverges_limitFun {A : Set ℕ} {n : ℕ}
    (P : NLevelStableRevisionProcess A n) :
    PaperLib.Approximation.IteratedConverges n P.approx P.limitFun :=
  P.exists_limit.choose_spec

/-- A set $B \subseteq \mathbb{N}$ is the stabilized outcome of an $n$-level nested stable revision
process `P` (`main.tex:352-354`) when `P.limitFun` equals $\chi_B$. -/
public def NLevelStableRevisionProcess.HasSetOutcome {A : Set ℕ} {n : ℕ}
    (P : NLevelStableRevisionProcess A n) (B : Set ℕ) : Prop :=
  P.limitFun = charFun B

/-- Characterization of `NLevelStableRevisionProcess.HasSetOutcome` via `IteratedConverges`. -/
public theorem NLevelStableRevisionProcess.hasSetOutcome_iff {A : Set ℕ} {n : ℕ}
    (P : NLevelStableRevisionProcess A n) {B : Set ℕ} :
    P.HasSetOutcome B ↔ PaperLib.Approximation.IteratedConverges n P.approx (charFun B) :=
  ⟨fun h ↦ h ▸ P.iteratedConverges_limitFun,
    fun h ↦ P.iteratedConverges_limitFun.unique h⟩

/-! ### Section 8: Fixed Systems, External Guidance, and Internalization (`main.tex:373-403`) -/

/-- A settled deployed system over $A$ (`main.tex:377-379`): a fixed effective (`Computable`)
family of single-oracle procedures over $A$, each deciding a task via a `{0, 1}`-valued total
evaluation relative to `A.oracle`. -/
@[ext]
public structure SettledDeployedSystem (A : Set ℕ) where
  /-- Effective family of available oracle-machine codes. -/
  proc : ℕ → Code
  /-- Computability of the procedure-indexing map `i ↦ proc i`. -/
  computable_proc : Computable proc
  /-- Every procedure in the family is a total `{0, 1}`-valued decider over `A.oracle`. -/
  is_decider : ∀ i x, ∃ b < 2, b ∈ Code.eval A.oracle (proc i) x

/-- The decision task realized by the `i`-th base procedure of a settled deployed system $S_A$. -/
public def SettledDeployedSystem.baseTask {A : Set ℕ}
    (S : SettledDeployedSystem A) (i : ℕ) : Set ℕ :=
  {x : ℕ | 1 ∈ Code.eval A.oracle (S.proc i) x}

@[simp]
public theorem SettledDeployedSystem.mem_baseTask_iff {A : Set ℕ}
    (S : SettledDeployedSystem A) (i x : ℕ) :
    x ∈ S.baseTask i ↔ 1 ∈ Code.eval A.oracle (S.proc i) x := by
  rfl

/-- Evaluation of `S.proc i` against `A.oracle` equals `(S.baseTask i).oracle`. -/
public theorem SettledDeployedSystem.eval_proc_eq_baseTask_oracle {A : Set ℕ}
    (S : SettledDeployedSystem A) (i : ℕ) :
    Code.eval A.oracle (S.proc i) = (S.baseTask i).oracle := by
  ext x y
  obtain ⟨b, hb₂, hbx⟩ := S.is_decider i x
  have heq : Code.eval A.oracle (S.proc i) x = Part.some b := Part.eq_some_iff.mpr hbx
  rcases b with _ | _ | b
  · have hx : x ∉ S.baseTask i := by simp [heq]
    simp [heq, hx]
  · have hx : x ∈ S.baseTask i := by simp [heq]
    simp [heq, hx]
  · omega

/-- Every base procedure of a settled deployed system over $A$ realizes a decision task in
$\mathcal{C}(A)$ (`main.tex:378-379, 390`). -/
public theorem SettledDeployedSystem.baseTask_mem_computationalLayer {A : Set ℕ}
    (S : SettledDeployedSystem A) (i : ℕ) :
    S.baseTask i ∈ computationalLayer A :=
  Code.turingReducible_iff_exists_code.mpr ⟨S.proc i, S.eval_proc_eq_baseTask_oracle i⟩

/-- An inference-time procedure of a settled deployed system $S_A$ (`main.tex:381-382`): a
task-realizing procedure built by finite composition (base invocation, parity join of procedures,
and `{0, 1}`-valued oracle-machine reduction) from procedures already available in $S_A$, without
changing $S_A$ itself. -/
public inductive InferenceTimeProcedure {A : Set ℕ} (S : SettledDeployedSystem A) : Type
  /-- Direct invocation of the `i`-th procedure available in $S_A$. -/
  | base (i : ℕ) : InferenceTimeProcedure S
  /-- Finite parallel join combining the answers of two inference-time procedures. -/
  | join (p₁ p₂ : InferenceTimeProcedure S) : InferenceTimeProcedure S
  /-- Post-composition with an oracle machine `c` deciding a task from a sub-procedure `p`. -/
  | oracleStep (c : Code) (p : InferenceTimeProcedure S) :
      InferenceTimeProcedure S

/-- The decision task realized by an inference-time procedure `p` of $S_A$; an `oracleStep c p`
decides `{x | 1 ∈ Code.eval q.oracle c x}` when `c` is a total `{0, 1}`-valued decider relative to
`q = p.realizedTask`, and falls back to `p.realizedTask` otherwise so every combinator is total. -/
public def InferenceTimeProcedure.realizedTask {A : Set ℕ}
    {S : SettledDeployedSystem A} : InferenceTimeProcedure S → Set ℕ
  | .base i => S.baseTask i
  | .join p₁ p₂ => p₁.realizedTask.turingJoin p₂.realizedTask
  | .oracleStep c p =>
    {x : ℕ |
      ((∀ y, ∃ b < 2, b ∈ Code.eval p.realizedTask.oracle c y) ∧
        1 ∈ Code.eval p.realizedTask.oracle c x) ∨
      (¬(∀ y, ∃ b < 2, b ∈ Code.eval p.realizedTask.oracle c y) ∧
        x ∈ p.realizedTask)}

@[simp]
public theorem InferenceTimeProcedure.realizedTask_base {A : Set ℕ}
    (S : SettledDeployedSystem A) (i : ℕ) :
    (InferenceTimeProcedure.base (S := S) i).realizedTask = S.baseTask i := by
  rfl

@[simp]
public theorem InferenceTimeProcedure.realizedTask_join {A : Set ℕ}
    {S : SettledDeployedSystem A} (p₁ p₂ : InferenceTimeProcedure S) :
    (p₁.join p₂).realizedTask = p₁.realizedTask.turingJoin p₂.realizedTask := by
  rfl

/-- When `c` is a `{0, 1}`-valued decider relative to `p.realizedTask.oracle`, `(oracleStep c p)`
realizes `{x | 1 ∈ Code.eval p.realizedTask.oracle c x}`. -/
public theorem InferenceTimeProcedure.realizedTask_oracleStep_of_isDecider {A : Set ℕ}
    {S : SettledDeployedSystem A} (c : Code) (p : InferenceTimeProcedure S)
    (hc : ∀ x, ∃ b < 2, b ∈ Code.eval p.realizedTask.oracle c x) :
    (p.oracleStep c).realizedTask = {x : ℕ | 1 ∈ Code.eval p.realizedTask.oracle c x} := by
  ext x
  simp [InferenceTimeProcedure.realizedTask, hc]

/-- When `c` is not a `{0, 1}`-valued decider relative to `p.realizedTask.oracle`,
`(oracleStep c p)` falls back to `p.realizedTask`. -/
public theorem InferenceTimeProcedure.realizedTask_oracleStep_of_not_isDecider {A : Set ℕ}
    {S : SettledDeployedSystem A} (c : Code) (p : InferenceTimeProcedure S)
    (hc : ¬∀ x, ∃ b < 2, b ∈ Code.eval p.realizedTask.oracle c x) :
    (p.oracleStep c).realizedTask = p.realizedTask := by
  ext x
  simp [InferenceTimeProcedure.realizedTask, hc]

/-- A decision task $D \subseteq \mathbb{N}$ is inference-realizable in $S_A$ (`main.tex:382-383`)
if some inference-time procedure of $S_A$ realizes $D$. -/
public def IsInferenceRealizable {A : Set ℕ} (S : SettledDeployedSystem A) (D : Set ℕ) : Prop :=
  ∃ p : InferenceTimeProcedure S, p.realizedTask = D

/-- Characterization of `IsInferenceRealizable S D`. -/
public theorem isInferenceRealizable_iff {A : Set ℕ}
    {S : SettledDeployedSystem A} {D : Set ℕ} :
    IsInferenceRealizable S D ↔ ∃ p : InferenceTimeProcedure S, p.realizedTask = D := by
  rfl

/-- An external guidance resource for a decision task $D$ relative to $S_A$ (`main.tex:393-397`)
is a set $E \subseteq \mathbb{N}$ such that $D \leq_T A \oplus E$. -/
public def IsExternalGuidanceResource {A : Set ℕ}
    (_S : SettledDeployedSystem A) (D E : Set ℕ) : Prop :=
  SetTuringReducible D (A.turingJoin E)

/-- Characterization of `IsExternalGuidanceResource S D E`. -/
public theorem isExternalGuidanceResource_iff {A : Set ℕ}
    {S : SettledDeployedSystem A} {D E : Set ℕ} :
    IsExternalGuidanceResource S D E ↔ SetTuringReducible D (A.turingJoin E) := by
  rfl

/-- An external guidance resource $E$ for $D$ relative to $S_A$ is externally essential
(`main.tex:398`) if $D \leq_T A \oplus E$ and moreover $D \not\leq_T A$. -/
public def IsExternallyEssentialGuidance {A : Set ℕ}
    (S : SettledDeployedSystem A) (D E : Set ℕ) : Prop :=
  IsExternalGuidanceResource S D E ∧ ¬SetTuringReducible D A

/-- Characterization of `IsExternallyEssentialGuidance S D E`. -/
public theorem isExternallyEssentialGuidance_iff {A : Set ℕ}
    {S : SettledDeployedSystem A} {D E : Set ℕ} :
    IsExternallyEssentialGuidance S D E ↔
      IsExternalGuidanceResource S D E ∧ ¬SetTuringReducible D A := by
  rfl

/-- A decision task $D$ is externally essential relative to $S_A$ (`main.tex:401, 406`) if it
admits an externally essential guidance resource $E$ relative to $S_A$. -/
public def IsExternallyEssentialTask {A : Set ℕ}
    (S : SettledDeployedSystem A) (D : Set ℕ) : Prop :=
  ∃ E : Set ℕ, IsExternallyEssentialGuidance S D E

/-- Characterization of `IsExternallyEssentialTask S D` via guidance resources. -/
public theorem isExternallyEssentialTask_iff_exists_guidance {A : Set ℕ}
    {S : SettledDeployedSystem A} {D : Set ℕ} :
    IsExternallyEssentialTask S D ↔ ∃ E : Set ℕ, IsExternallyEssentialGuidance S D E := by
  rfl

/-- A task $D$ admits an externally essential guidance resource relative to $S_A$ if and only if
$D \not\leq_T A$ (since $E = D$ itself always satisfies $D \leq_T A \oplus D$). -/
public theorem isExternallyEssentialTask_iff {A : Set ℕ}
    {S : SettledDeployedSystem A} {D : Set ℕ} :
    IsExternallyEssentialTask S D ↔ ¬SetTuringReducible D A :=
  ⟨fun ⟨_, _, hD⟩ ↦ hD,
    fun hD ↦ ⟨D, Set.oracle_turingReducible_turingJoin_right A D, hD⟩⟩

/-- A settled deployed system $S_B$ over $B$ is a successor system of $S_A$ over $A$
(`main.tex:401-402`) if $A \leq_T B$. -/
public def IsSuccessorSystem {A B : Set ℕ}
    (_SA : SettledDeployedSystem A) (_SB : SettledDeployedSystem B) : Prop :=
  SetTuringReducible A B

/-- Characterization of `IsSuccessorSystem SA SB`. -/
public theorem isSuccessorSystem_iff {A B : Set ℕ}
    {SA : SettledDeployedSystem A} {SB : SettledDeployedSystem B} :
    IsSuccessorSystem SA SB ↔ SetTuringReducible A B := by
  rfl

/-- A settled deployed system $S_B$ capability-internalizes a decision task $D$ relative to $S_A$
(`main.tex:402-403`) if $D$ is inference-realizable in $S_B$. -/
public def CapabilityInternalizes {A B : Set ℕ}
    (_SA : SettledDeployedSystem A) (SB : SettledDeployedSystem B) (D : Set ℕ) : Prop :=
  IsInferenceRealizable SB D

/-- Characterization of `CapabilityInternalizes SA SB D`. -/
public theorem capabilityInternalizes_iff {A B : Set ℕ}
    {SA : SettledDeployedSystem A} {SB : SettledDeployedSystem B} {D : Set ℕ} :
    CapabilityInternalizes SA SB D ↔ IsInferenceRealizable SB D := by
  rfl

end Papers.arxiv_2605_27381
