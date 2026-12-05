module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Papers.arxiv_2605_18885.StaircaseStack

/-!
# Sufficiency of the Extremum Stack and Kolmogorov Query Complexity Upper Bound

This module formalizes Section 2.4 and Section 3 of Piotr Frydrych,
*The Extremum Stack is a Minimal Sufficient Statistic for Rate-Independent Functionals:
A Kolmogorov Complexity Characterisation* (`arXiv:2605.18885v1`):

- **Prefix-free Kolmogorov complexity on `Primcodable` carriers and stacks**:
  unary binary word encodings `encodeWord` and `decodeWord` (explicitly using
  `Primcodable.toEncodable` to avoid `Encodable` instance diamonds on `ℚ`), carrier complexity
  `prefixComplexityEnc`, stack complexity `stackComplexity` ($K(\Pi_n)$), invariance under total
  computable maps `prefixComplexityEnc_map_le`, and data-processing bounds
  `stackComplexity_extremumStack_le` and `stackComplexity_staircaseStack_le`.
- **Sufficiency of the extremum stack**:
  canonical factorization `exists_factor_of_isRateIndependent`, rational stack sufficiency
  `stack_sufficiency_rat`, computable real stack functions `IsComputableRealStackFn`, real stack
  sufficiency `stack_sufficiency_real`, together with the complete Mayergoyz staircase stack
  counterparts (`exists_factor_of_isRateIndependentStaircase`, `staircase_sufficiency_rat`,
  `staircase_sufficiency_real`).
- **$\mathcal{R}$-query Kolmogorov complexity and $O(1)$-overhead upper bound**:
  formalized in both the exact Kleene-code model (`IsRateIndependentCode`,
  `AnswersAllRQueries`, `stackQueryMachine`, `queryComplexityR`) and the Cauchy
  rational-approximation real-functional model (`IsRealClassRCode`,
  `AnswersAllRealRQueries`, `stackRealQueryMachine`, `queryComplexityRealR`), proving
  $K_{\mathcal{R}}(u_{0:n}) \le K(\Pi_n(u)) + O(1)$ with constants independent of sequence
  length $n$, stack depth $k$, and queried functional $F$.

## Main declarations

- `Papers.arxiv_2605_18885.encodeWord`, `Papers.arxiv_2605_18885.decodeWord`,
  `Papers.arxiv_2605_18885.prefixComplexityEnc`, `Papers.arxiv_2605_18885.stackComplexity`,
  `Papers.arxiv_2605_18885.prefixComplexityEnc_map_le`,
  `Papers.arxiv_2605_18885.asymptoticLe_prefixComplexityEnc_map`,
  `Papers.arxiv_2605_18885.stackComplexity_extremumStack_le`,
  `Papers.arxiv_2605_18885.stackComplexity_staircaseStack_le`.
- `Papers.arxiv_2605_18885.exists_factor_of_isRateIndependent`,
  `Papers.arxiv_2605_18885.stack_sufficiency_rat`,
  `Papers.arxiv_2605_18885.IsComputableRealStackFn`,
  `Papers.arxiv_2605_18885.stack_sufficiency_real`,
  `Papers.arxiv_2605_18885.staircase_sufficiency_rat`,
  `Papers.arxiv_2605_18885.staircase_sufficiency_real`.
- `Papers.arxiv_2605_18885.IsRateIndependentCode`,
  `Papers.arxiv_2605_18885.exists_isRateIndependentCode_of_computable`,
  `Papers.arxiv_2605_18885.AnswersAllRQueries`, `Papers.arxiv_2605_18885.stackQueryMachine`,
  `Papers.arxiv_2605_18885.queryComplexityR`,
  `Papers.arxiv_2605_18885.queryComplexityR_le_stackComplexity_add`,
  `Papers.arxiv_2605_18885.asymptoticLe_queryComplexityR_stackComplexity`.
- `Papers.arxiv_2605_18885.IsRealClassRCode`,
  `Papers.arxiv_2605_18885.exists_isRealClassRCode_of_isInClassR`,
  `Papers.arxiv_2605_18885.AnswersAllRealRQueries`,
  `Papers.arxiv_2605_18885.stackRealQueryMachine`,
  `Papers.arxiv_2605_18885.queryComplexityRealR`,
  `Papers.arxiv_2605_18885.queryComplexityRealR_le_stackComplexity_add`,
  `Papers.arxiv_2605_18885.asymptoticLe_queryComplexityRealR_stackComplexity`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  - `\label{def:kR}`: `IsRateIndependentCode`, `AnswersAllRQueries`, `queryComplexityR`,
    `IsRealClassRCode`, `AnswersAllRealRQueries`, `queryComplexityRealR`.
  - `\label{sec:sufficiency}`, `\label{prop:suff}`:
    `exists_factor_of_isRateIndependent`, `stack_sufficiency_rat`, `IsComputableRealStackFn`,
    `stack_sufficiency_real`, `staircase_sufficiency_rat`, `staircase_sufficiency_real`.
  - `\label{cor:upper}`, `\label{rem:correction}`:
    `stackQueryMachine`, `queryComplexityR_le_stackComplexity_add`,
    `asymptoticLe_queryComplexityR_stackComplexity`, `stackRealQueryMachine`,
    `queryComplexityRealR_le_stackComplexity_add`,
    `asymptoticLe_queryComplexityRealR_stackComplexity`.
-/

public section

namespace Papers.arxiv_2605_18885

open scoped KolmogorovComplexity

/-! ### Part 1: Prefix-Free Kolmogorov Complexity on Primcodable Carriers and Stacks -/

section CarrierComplexity

/-- Unary binary word representation $0^{\mathrm{encode}(x)}$ of an element `x : α` of a
`Primcodable` type `α`, via `Computability.natAsString` and `Primcodable.toEncodable`. -/
@[expose]
def encodeWord {α : Type*} [Primcodable α] (x : α) : List Bool :=
  Computability.natAsString (@Encodable.encode α Primcodable.toEncodable x)

/-- Definitional characterization of `encodeWord`. -/
lemma encodeWord_def {α : Type*} [Primcodable α] (x : α) :
    encodeWord x = Computability.natAsString (@Encodable.encode α Primcodable.toEncodable x) :=
  rfl

/-- The length of `encodeWord x` equals `@Encodable.encode α Primcodable.toEncodable x`. -/
@[simp, grind =]
lemma length_encodeWord {α : Type*} [Primcodable α] (x : α) :
    (encodeWord x).length = @Encodable.encode α Primcodable.toEncodable x := by
  rw [encodeWord_def, Computability.length_natAsString]

/-- The binary word encoding `encodeWord` is injective on any `Primcodable` type `α`. -/
lemma encodeWord_injective {α : Type*} [Primcodable α] :
    Function.Injective (encodeWord (α := α)) :=
  Computability.natAsString_injective.comp (@Encodable.encode_injective α Primcodable.toEncodable)

/-- Two encoded binary words `encodeWord x` and `encodeWord y` are equal if and only if `x = y`. -/
@[simp, grind =]
lemma encodeWord_inj {α : Type*} [Primcodable α] {x y : α} :
    encodeWord x = encodeWord y ↔ x = y :=
  encodeWord_injective.eq_iff

/-- On any `Primcodable` type `α`, `encodeWord` is primitive recursive. -/
lemma primrec_encodeWord {α : Type*} [Primcodable α] :
    Primrec (encodeWord (α := α)) :=
  Computability.primrec_natAsString.comp Primrec.encode

/-- On any `Primcodable` type `α`, `encodeWord` is computable. -/
lemma computable_encodeWord {α : Type*} [Primcodable α] :
    Computable (encodeWord (α := α)) :=
  primrec_encodeWord.to_comp

/-- Decodes a binary word `w : List Bool` into `Option α` by applying
`@Encodable.decode α Primcodable.toEncodable` to `w.length`. -/
@[expose]
def decodeWord (α : Type*) [Primcodable α] (w : List Bool) : Option α :=
  @Encodable.decode α Primcodable.toEncodable w.length

/-- Definitional characterization of `decodeWord`. -/
lemma decodeWord_def (α : Type*) [Primcodable α] (w : List Bool) :
    decodeWord α w = @Encodable.decode α Primcodable.toEncodable w.length := rfl

/-- Decoding `encodeWord x` via `decodeWord` recovers `some x`. -/
@[simp, grind =]
lemma decodeWord_encodeWord {α : Type*} [Primcodable α] (x : α) :
    decodeWord α (encodeWord x) = some x := by
  rw [decodeWord_def, length_encodeWord, @Encodable.encodek α Primcodable.toEncodable]

/-- On any `Primcodable` type `α`, `decodeWord α` is primitive recursive. -/
lemma primrec_decodeWord (α : Type*) [Primcodable α] :
    Primrec (decodeWord α) :=
  Primrec.decode.comp Primrec.list_length

/-- On any `Primcodable` type `α`, `decodeWord α` is computable. -/
lemma computable_decodeWord (α : Type*) [Primcodable α] :
    Computable (decodeWord α) :=
  (primrec_decodeWord α).to_comp

/-- Prefix-free Kolmogorov complexity $K(x) := K(\mathrm{encodeWord}(x))$ of an element `x : α`
of a `Primcodable` type `α`. -/
@[expose]
noncomputable def prefixComplexityEnc {α : Type*} [Primcodable α] (x : α) : ℕ :=
  Computability.prefixComplexity (encodeWord x)

/-- Definitional characterization of `prefixComplexityEnc`. -/
lemma prefixComplexityEnc_def {α : Type*} [Primcodable α] (x : α) :
    prefixComplexityEnc x = Computability.prefixComplexity (encodeWord x) := rfl

/-- Prefix-free Kolmogorov complexity $K(\Pi_n)$ of an extremum stack
`s : List (GridPoint L × GridPoint L)`. -/
@[expose]
noncomputable def stackComplexity {L : ℕ} (s : List (GridPoint L × GridPoint L)) : ℕ :=
  prefixComplexityEnc s

/-- Definitional characterization of `stackComplexity`. -/
lemma stackComplexity_def {L : ℕ} (s : List (GridPoint L × GridPoint L)) :
    stackComplexity s = prefixComplexityEnc s := rfl

/-- Invariance of `prefixComplexityEnc` under total computable maps: for any total computable
function `f : α → β` between `Primcodable`
types, there exists a constant `c : ℕ` such that $K(f(x)) \le K(x) + c$ for all `x : α`. -/
theorem prefixComplexityEnc_map_le {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : ℕ, ∀ x : α, prefixComplexityEnc (f x) ≤ prefixComplexityEnc x + c := by
  let g : List Bool → List Bool := fun w ↦
    match decodeWord α w with
    | some a => encodeWord (f a)
    | none => []
  have hg : Computable g :=
    (Computable.option_casesOn (computable_decodeWord α) (Computable.const ([] : List Bool))
      (computable_encodeWord.comp (hf.comp Computable.snd)).to₂).of_eq fun w ↦ by
      dsimp only [g]
      cases decodeWord α w <;> rfl
  obtain ⟨c, hc⟩ := Computability.prefixComplexity_map_le hg
  refine ⟨c, fun x ↦ ?_⟩
  have hgx : g (encodeWord x) = encodeWord (f x) := by
    dsimp only [g]
    rw [decodeWord_encodeWord]
  rw [prefixComplexityEnc_def, prefixComplexityEnc_def, ← hgx]
  exact hc (encodeWord x)

/-- Asymptotic form of `prefixComplexityEnc_map_le`: any total computable function `f : α → β`
between `Primcodable` types satisfies $K(f(x)) \le^+ K(x)$. -/
theorem asymptoticLe_prefixComplexityEnc_map {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    (fun x : α ↦ prefixComplexityEnc (f x)) ≤⁺ prefixComplexityEnc :=
  Computability.asymptoticLe_iff.mpr (prefixComplexityEnc_map_le hf)

/-- Computing the extremum stack $\Pi_n(u)$ increases prefix-free Kolmogorov complexity by at most
a uniform additive constant depending only on the grid resolution `L`:
$K(\Pi_n(u)) \le K(u) + O(1)$. -/
theorem stackComplexity_extremumStack_le (L : ℕ) :
    ∃ c : ℕ, ∀ u : GridSeq L, stackComplexity (extremumStack u) ≤ prefixComplexityEnc u + c := by
  obtain ⟨c, hc⟩ := prefixComplexityEnc_map_le (computable_extremumStack L)
  exact ⟨c, fun u ↦ by rw [stackComplexity_def]; exact hc u⟩

/-- Asymptotic form of `stackComplexity_extremumStack_le`: $K(\Pi_n(u)) \le^+ K(u)$. -/
theorem asymptoticLe_stackComplexity_extremumStack (L : ℕ) :
    (fun u : GridSeq L ↦ stackComplexity (extremumStack u)) ≤⁺ prefixComplexityEnc :=
  Computability.asymptoticLe_iff.mpr (stackComplexity_extremumStack_le L)

/-- Computing the complete staircase stack $\Pi_n^{\mathrm{st}}(u)$ increases prefix-free
Kolmogorov complexity by at most a uniform additive constant depending only on `L`. -/
theorem stackComplexity_staircaseStack_le (L : ℕ) :
    ∃ c : ℕ, ∀ u : GridSeq L, stackComplexity (staircaseStack u) ≤ prefixComplexityEnc u + c := by
  obtain ⟨c, hc⟩ := prefixComplexityEnc_map_le (computable_staircaseStack L)
  exact ⟨c, fun u ↦ by rw [stackComplexity_def]; exact hc u⟩

/-- Asymptotic form of `stackComplexity_staircaseStack_le`. -/
theorem asymptoticLe_stackComplexity_staircaseStack (L : ℕ) :
    (fun u : GridSeq L ↦ stackComplexity (staircaseStack u)) ≤⁺ prefixComplexityEnc :=
  Computability.asymptoticLe_iff.mpr (stackComplexity_staircaseStack_le L)

end CarrierComplexity

/-! ### Part 2: Sufficiency of the Extremum Stack -/

section Sufficiency

/-- Every rate-independent functional $F : \mathcal{G}_L^+ \to \beta$ factors through the
extremum stack $\Pi_n(u)$ via `canonGridSeq L`:
$F(u) = F(\mathrm{canonGridSeq}_L(\Pi_n(u)))$ for all $u \in \mathcal{G}_L^+$. -/
theorem exists_factor_of_isRateIndependent {L : ℕ} {β : Type*} {F : GridSeq L → β}
    (hF : IsRateIndependent F) (u : GridSeq L) :
    F u = F (canonGridSeq L (extremumStack u)) :=
  isRateIndependent_iff.mp hF u (canonGridSeq L (extremumStack u))
    (extremumStack_canonGridSeq (extremumStack_isValid u)).symm

/-- Proposition (`\label{prop:suff}`, rational form): every functional
$F \in \mathcal{R}_{\mathbb{Q}}$ satisfies $F[u](n) = f(\Pi_n(u))$ for some total computable
function $f : \mathrm{List}(\mathcal{G}_L \times \mathcal{G}_L) \to \mathbb{Q}$. -/
theorem stack_sufficiency_rat {L : ℕ} {F : GridSeq L → ℚ} (hF : IsInClassRRat L F) :
    ∃ f : List (GridPoint L × GridPoint L) → ℚ,
      Computable f ∧ ∀ u : GridSeq L, F u = f (extremumStack u) := by
  rcases (isInClassRRat_iff L).mp hF with ⟨hri, hcomp⟩
  exact ⟨fun s ↦ F (canonGridSeq L s), hcomp.comp (computable_canonGridSeq L),
    fun u ↦ exists_factor_of_isRateIndependent hri u⟩

/-- A real-valued function $f : \mathrm{List}(\mathcal{G}_L \times \mathcal{G}_L) \to \mathbb{R}$
on extremum stacks is computable if there exists a total computable rational approximation stream
$g : \mathrm{List}(\mathcal{G}_L \times \mathcal{G}_L) \times \mathbb{N} \to \mathbb{Q}$ with
$|f(s) - g(s, k)| \le 2^{-k}$ for all stacks $s$ and precisions $k \in \mathbb{N}$. -/
@[expose]
def IsComputableRealStackFn {L : ℕ} (f : List (GridPoint L × GridPoint L) → ℝ) : Prop :=
  ∃ g : List (GridPoint L × GridPoint L) → ℕ → ℚ, Computable₂ g ∧
    ∀ (s : List (GridPoint L × GridPoint L)) (k : ℕ),
      |f s - (g s k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional characterization of `IsComputableRealStackFn`. -/
lemma isComputableRealStackFn_def {L : ℕ} (f : List (GridPoint L × GridPoint L) → ℝ) :
    IsComputableRealStackFn f =
      (∃ g : List (GridPoint L × GridPoint L) → ℕ → ℚ, Computable₂ g ∧
        ∀ (s : List (GridPoint L × GridPoint L)) (k : ℕ),
          |f s - (g s k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) := rfl

/-- Unfolding equivalence for `IsComputableRealStackFn`. -/
@[simp, grind =]
lemma isComputableRealStackFn_iff {L : ℕ} {f : List (GridPoint L × GridPoint L) → ℝ} :
    IsComputableRealStackFn f ↔
      ∃ g : List (GridPoint L × GridPoint L) → ℕ → ℚ, Computable₂ g ∧
        ∀ (s : List (GridPoint L × GridPoint L)) (k : ℕ),
          |f s - (g s k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := Iff.rfl

/-- Proposition (`\label{prop:suff}`, real form): every functional $F \in \mathcal{R}$ satisfies
$F[u](n) = f(\Pi_n(u))$ for some computable real-valued stack function
$f : \mathrm{List}(\mathcal{G}_L \times \mathcal{G}_L) \to \mathbb{R}$. -/
theorem stack_sufficiency_real {L : ℕ} {F : GridSeq L → ℝ} (hF : IsInClassR L F) :
    ∃ f : List (GridPoint L × GridPoint L) → ℝ,
      IsComputableRealStackFn f ∧ ∀ u : GridSeq L, F u = f (extremumStack u) := by
  rcases (isInClassR_iff L).mp hF with ⟨hri, hcomp⟩
  rcases isComputableRealFunctional_iff.mp hcomp with ⟨g, hg_comp, hg_approx⟩
  refine ⟨fun s ↦ F (canonGridSeq L s),
    isComputableRealStackFn_iff.mpr
      ⟨fun s k ↦ g (canonGridSeq L s) k,
        (hg_comp.comp ((computable_canonGridSeq L).comp Computable.fst) Computable.snd).to₂,
        fun s k ↦ hg_approx (canonGridSeq L s) k⟩,
    fun u ↦ exists_factor_of_isRateIndependent hri u⟩

/-- Every staircase rate-independent functional $F : \mathcal{G}_L^+ \to \beta$ factors through
`staircaseStack u` via `canonStaircaseSeq L`. -/
theorem exists_factor_of_isRateIndependentStaircase {L : ℕ} {β : Type*} {F : GridSeq L → β}
    (hF : IsRateIndependentStaircase F) (u : GridSeq L) :
    F u = F (canonStaircaseSeq L (staircaseStack u)) :=
  isRateIndependentStaircase_iff.mp hF u (canonStaircaseSeq L (staircaseStack u))
    (staircaseStack_canonStaircaseSeq (staircaseStack_isValid u)).symm

/-- Proposition (`\label{prop:suff}`, staircase rational form): every functional
$F \in \mathcal{R}_{\mathbb{Q}}^{\mathrm{st}}$ satisfies $F[u](n) = f(\Pi_n^{\mathrm{st}}(u))$
for some total computable function $f$. -/
theorem staircase_sufficiency_rat {L : ℕ} {F : GridSeq L → ℚ}
    (hF : IsInClassRRatStaircase L F) :
    ∃ f : List (GridPoint L × GridPoint L) → ℚ,
      Computable f ∧ ∀ u : GridSeq L, F u = f (staircaseStack u) := by
  rcases (isInClassRRatStaircase_iff L).mp hF with ⟨hri, hcomp⟩
  exact ⟨fun s ↦ F (canonStaircaseSeq L s), hcomp.comp (computable_canonStaircaseSeq L),
    fun u ↦ exists_factor_of_isRateIndependentStaircase hri u⟩

/-- Proposition (`\label{prop:suff}`, staircase real form): every functional
$F \in \mathcal{R}^{\mathrm{st}}$ satisfies $F[u](n) = f(\Pi_n^{\mathrm{st}}(u))$ for some
computable real-valued stack function $f$. -/
theorem staircase_sufficiency_real {L : ℕ} {F : GridSeq L → ℝ}
    (hF : IsInClassRStaircase L F) :
    ∃ f : List (GridPoint L × GridPoint L) → ℝ,
      IsComputableRealStackFn f ∧ ∀ u : GridSeq L, F u = f (staircaseStack u) := by
  rcases (isInClassRStaircase_iff L).mp hF with ⟨hri, hcomp⟩
  rcases isComputableRealFunctional_iff.mp hcomp with ⟨g, hg_comp, hg_approx⟩
  refine ⟨fun s ↦ F (canonStaircaseSeq L s),
    isComputableRealStackFn_iff.mpr
      ⟨fun s k ↦ g (canonStaircaseSeq L s) k,
        (hg_comp.comp ((computable_canonStaircaseSeq L).comp Computable.fst)
          Computable.snd).to₂,
        fun s k ↦ hg_approx (canonStaircaseSeq L s) k⟩,
    fun u ↦ exists_factor_of_isRateIndependentStaircase hri u⟩

end Sufficiency

/-! ### Part 3: $\mathcal{R}$-Query Complexity and Upper Bound -/

section QueryComplexity

/-- A Kleene code `c : Nat.Partrec.Code` represents a total rate-independent query functional on
`GridSeq L` if `c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)`
halts for every `u : GridSeq L` and depends on `u` only through `extremumStack u`. -/
@[expose]
def IsRateIndependentCode (L : ℕ) (c : Nat.Partrec.Code) : Prop :=
  (∀ u : GridSeq L, (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).Dom) ∧
    ∀ u v : GridSeq L, extremumStack u = extremumStack v →
      c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
        c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable v)

/-- Definitional characterization of `IsRateIndependentCode`. -/
lemma isRateIndependentCode_def (L : ℕ) (c : Nat.Partrec.Code) :
    IsRateIndependentCode L c =
      ((∀ u : GridSeq L,
        (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).Dom) ∧
        ∀ u v : GridSeq L, extremumStack u = extremumStack v →
          c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
            c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable v)) := rfl

/-- Unfolding equivalence for `IsRateIndependentCode`. -/
@[simp, grind =]
lemma isRateIndependentCode_iff {L : ℕ} {c : Nat.Partrec.Code} :
    IsRateIndependentCode L c ↔
      (∀ u : GridSeq L,
        (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).Dom) ∧
        ∀ u v : GridSeq L, extremumStack u = extremumStack v →
          c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
            c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable v) := Iff.rfl

/-- Every total computable rate-independent functional `F : GridSeq L → β` into a `Primcodable`
codomain `β` is represented by a Kleene code `c : Nat.Partrec.Code` satisfying
`IsRateIndependentCode L c`. -/
theorem exists_isRateIndependentCode_of_computable {L : ℕ} {β : Type*} [Primcodable β]
    {F : GridSeq L → β} (hri : IsRateIndependent F) (hcomp : Computable F) :
    ∃ c : Nat.Partrec.Code, IsRateIndependentCode L c ∧
      ∀ u : GridSeq L,
        c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
          Part.some (@Encodable.encode β Primcodable.toEncodable (F u)) := by
  have hcomp_enc : Computable (fun u : GridSeq L ↦
      @Encodable.encode β Primcodable.toEncodable (F u)) :=
    Primrec.encode.to_comp.comp hcomp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hcomp_enc.partrec
  have heval : ∀ u : GridSeq L,
      c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
        Part.some (@Encodable.encode β Primcodable.toEncodable (F u)) := by
    intro u
    have hu := congr_fun hc (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)
    simpa [Nat.Partrec.Code.eval_eq_rfindOpt] using hu
  refine ⟨c, isRateIndependentCode_iff.mpr ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩, heval⟩
  · rw [heval u]
    trivial
  · rw [heval u, heval v, isRateIndependent_iff.mp hri u v huv]

/-- Every rational functional $F \in \mathcal{R}_{\mathbb{Q}}$ is represented by a Kleene code
`c : Nat.Partrec.Code` satisfying `IsRateIndependentCode L c`. -/
theorem exists_isRateIndependentCode_of_isInClassRRat {L : ℕ} {F : GridSeq L → ℚ}
    (hF : IsInClassRRat L F) :
    ∃ c : Nat.Partrec.Code, IsRateIndependentCode L c ∧
      ∀ u : GridSeq L,
        c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
          Part.some (@Encodable.encode ℚ Primcodable.toEncodable (F u)) := by
  rcases (isInClassRRat_iff L).mp hF with ⟨hri, hcomp⟩
  exact exists_isRateIndependentCode_of_computable hri hcomp

/-- For every real functional $F \in \mathcal{R}$ and every precision $k \in \mathbb{N}$, there
exist a rational rate-independent functional $q \in \mathcal{R}_{\mathbb{Q}}$ and a rate-independent
Kleene code `c` computing `q` such that $|F(u) - q(u)| \le 2^{-k}$ for all `u : GridSeq L`. -/
theorem exists_isRateIndependentCode_of_isInClassR {L : ℕ} {F : GridSeq L → ℝ}
    (hF : IsInClassR L F) (k : ℕ) :
    ∃ (q : GridSeq L → ℚ) (c : Nat.Partrec.Code),
      IsInClassRRat L q ∧ IsRateIndependentCode L c ∧
        (∀ u : GridSeq L,
          c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
            Part.some (@Encodable.encode ℚ Primcodable.toEncodable (q u))) ∧
        ∀ u : GridSeq L, |F u - (q u : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨f, hf_comp, hf_eq⟩ := stack_sufficiency_real hF
  rcases isComputableRealStackFn_iff.mp hf_comp with ⟨g, hg_comp, hg_approx⟩
  let q : GridSeq L → ℚ := fun u ↦ g (extremumStack u) k
  have hq_ri : IsRateIndependent q :=
    isRateIndependent_iff.mpr fun u v huv ↦ by dsimp only [q]; rw [huv]
  have hq_comp : Computable q :=
    hg_comp.comp (computable_extremumStack L) (Computable.const k)
  have hq_class : IsInClassRRat L q := (isInClassRRat_iff L).mpr ⟨hq_ri, hq_comp⟩
  obtain ⟨c, hc_ri, hc_eval⟩ := exists_isRateIndependentCode_of_isInClassRRat hq_class
  refine ⟨q, c, hq_class, hc_ri, hc_eval, fun u ↦ ?_⟩
  rw [hf_eq u]
  exact hg_approx (extremumStack u) k

/-- A binary program `p : List Bool` answers all $\mathcal{R}$-queries for `u : GridSeq L` if
for every rate-independent code `c : Nat.Partrec.Code`, running
`Computability.univPrefixMachine p (encodeWord c)` outputs the unary encoding of
`c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)`. -/
@[expose]
def AnswersAllRQueries (L : ℕ) (u : GridSeq L) (p : List Bool) : Prop :=
  ∀ c : Nat.Partrec.Code, IsRateIndependentCode L c →
    Computability.univPrefixMachine p (encodeWord c) =
      (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).map
        Computability.natAsString

/-- Definitional characterization of `AnswersAllRQueries`. -/
lemma answersAllRQueries_def (L : ℕ) (u : GridSeq L) (p : List Bool) :
    AnswersAllRQueries L u p =
      (∀ c : Nat.Partrec.Code, IsRateIndependentCode L c →
        Computability.univPrefixMachine p (encodeWord c) =
          (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).map
            Computability.natAsString) := rfl

/-- Unfolding equivalence for `AnswersAllRQueries`. -/
@[simp, grind =]
lemma answersAllRQueries_iff {L : ℕ} {u : GridSeq L} {p : List Bool} :
    AnswersAllRQueries L u p ↔
      ∀ c : Nat.Partrec.Code, IsRateIndependentCode L c →
        Computability.univPrefixMachine p (encodeWord c) =
          (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).map
            Computability.natAsString := Iff.rfl

/-- Universal stack-query prefix-free machine for Corollary `\label{cor:upper}`: runs
`Computability.univPrefixMachine q []` to decode a stack `s : List (GridPoint L × GridPoint L)`,
decodes the auxiliary input `y` as a Kleene code `c`, and evaluates `c` on `canonGridSeq L s`. -/
@[expose]
def stackQueryMachine (L : ℕ) (q y : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine q []).bind fun w ↦
    match decodeWord (List (GridPoint L × GridPoint L)) w, decodeWord Nat.Partrec.Code y with
    | some s, some c =>
      (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable (canonGridSeq L s))).map
        Computability.natAsString
    | _, _ => Part.none

/-- Definitional characterization of `stackQueryMachine`. -/
lemma stackQueryMachine_def (L : ℕ) (q y : List Bool) :
    stackQueryMachine L q y =
      (Computability.univPrefixMachine q []).bind fun w ↦
        match decodeWord (List (GridPoint L × GridPoint L)) w, decodeWord Nat.Partrec.Code y with
        | some s, some c =>
          (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable
            (canonGridSeq L s))).map Computability.natAsString
        | _, _ => Part.none := rfl

/-- For every grid resolution `L`, `stackQueryMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_stackQueryMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (stackQueryMachine L) := by
  have huniv : Partrec (fun qy : List Bool × List Bool ↦
      Computability.univPrefixMachine qy.1 []) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const [])
  have hdecS : Partrec (fun a : (List Bool × List Bool) × List Bool ↦
      Part.ofOption (decodeWord (List (GridPoint L × GridPoint L)) a.2)) :=
    ((computable_decodeWord (List (GridPoint L × GridPoint L))).comp Computable.snd).ofOption
  have hdecC : Partrec (fun b : ((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L) ↦
      Part.ofOption (decodeWord Nat.Partrec.Code b.1.1.2)) :=
    ((computable_decodeWord Nat.Partrec.Code).comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst))).ofOption
  have heval : Partrec (fun d : (((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L)) × Nat.Partrec.Code ↦
      (d.2.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable
        (canonGridSeq L d.1.2))).map Computability.natAsString) :=
    Partrec.map
      (Nat.Partrec.Code.eval_part.comp Computable.snd
        (Primrec.encode.to_comp.comp
          ((computable_canonGridSeq L).comp (Computable.snd.comp Computable.fst))))
      (Computability.computable_natAsString.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (stackQueryMachine L) := by
    refine Computability.isPlainMachine_iff.mpr
      ((Partrec.bind huniv (Partrec.bind hdecS (Partrec.bind hdecC heval.to₂).to₂).to₂).of_eq
        fun ⟨q, y⟩ ↦ ?_)
    rw [stackQueryMachine_def]
    congr 1
    ext w
    rcases hs : decodeWord (List (GridPoint L × GridPoint L)) w with _ | s
    · simp
    · rcases hc : decodeWord Nat.Partrec.Code y with _ | c <;> simp [hc]
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ q₁ hq₁ q₂ hq₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []
        q₁ hq₁.fst q₂ hq₂.fst hpref⟩

/-- Whenever `q` outputs `encodeWord (extremumStack u)` on `Computability.univPrefixMachine · []`
and `c` is a rate-independent Kleene code, `stackQueryMachine L q (encodeWord c)` evaluates to the
unary encoding of `c` on `u`. -/
theorem stackQueryMachine_encodeWord {L : ℕ} {u : GridSeq L} {q : List Bool}
    (hq : encodeWord (extremumStack u) ∈ Computability.univPrefixMachine q [])
    {c : Nat.Partrec.Code} (hc : IsRateIndependentCode L c) :
    stackQueryMachine L q (encodeWord c) =
      (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).map
        Computability.natAsString := by
  rw [stackQueryMachine_def, Part.eq_some_iff.mpr hq, Part.bind_some,
    decodeWord_encodeWord, decodeWord_encodeWord]
  dsimp only
  rw [(isRateIndependentCode_iff.mp hc).2 (canonGridSeq L (extremumStack u)) u
    (extremumStack_canonGridSeq (extremumStack_isValid u))]

/-- For every `u : GridSeq L`, there exists a binary program `p : List Bool` answering all
$\mathcal{R}$-queries for `u`. -/
theorem exists_answersAllRQueries (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, AnswersAllRQueries L u p := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_stackQueryMachine L)
  obtain ⟨q, _, hq⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (extremumStack u))
  refine ⟨π ++ q, answersAllRQueries_iff.mpr fun c hc ↦ ?_⟩
  rw [hπ q (encodeWord c), stackQueryMachine_encodeWord hq hc]

/-- For every `u : GridSeq L`, the set of program lengths answering all $\mathcal{R}$-queries for
`u` is nonempty. -/
lemma exists_len_answersAllRQueries (L : ℕ) (u : GridSeq L) :
    ∃ m : ℕ, ∃ p : List Bool, p.length = m ∧ AnswersAllRQueries L u p := by
  obtain ⟨p, hp⟩ := exists_answersAllRQueries L u
  exact ⟨p.length, p, rfl, hp⟩

/-- Definition: $\mathcal{R}$-query Kolmogorov complexity
$K_{\mathcal{R}}(u_{0:n})$, the length of the shortest binary program `p` that answers all
rate-independent Kleene-code queries for `u : GridSeq L`. -/
@[expose]
noncomputable def queryComplexityR (L : ℕ) (u : GridSeq L) : ℕ :=
  @Nat.find (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRQueries L u)

/-- Definitional characterization of `queryComplexityR` via `Nat.find`. -/
lemma queryComplexityR_def (L : ℕ) (u : GridSeq L) :
    queryComplexityR L u =
      @Nat.find (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRQueries L u p)
        (Classical.decPred _) (exists_len_answersAllRQueries L u) := rfl

/-- Attainment of `queryComplexityR`: there exists a program `p` of length
`queryComplexityR L u` satisfying `AnswersAllRQueries L u p`. -/
theorem exists_prog_queryComplexityR (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, p.length = queryComplexityR L u ∧ AnswersAllRQueries L u p :=
  @Nat.find_spec (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRQueries L u)

/-- Minimality of `queryComplexityR`: every program `p` satisfying
`AnswersAllRQueries L u p` has length at least `queryComplexityR L u`. -/
theorem queryComplexityR_le {L : ℕ} {u : GridSeq L} {p : List Bool}
    (hp : AnswersAllRQueries L u p) :
    queryComplexityR L u ≤ p.length :=
  @Nat.find_min' (fun m ↦ ∃ q : List Bool, q.length = m ∧ AnswersAllRQueries L u q)
    (Classical.decPred _) (exists_len_answersAllRQueries L u) p.length ⟨p, rfl, hp⟩

/-- `queryComplexityR L u ≤ m` holds if and only if there exists a program `p` of length at most
`m` satisfying `AnswersAllRQueries L u p`. -/
theorem queryComplexityR_le_iff {L : ℕ} {u : GridSeq L} {m : ℕ} :
    queryComplexityR L u ≤ m ↔ ∃ p : List Bool, p.length ≤ m ∧ AnswersAllRQueries L u p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hq⟩ ↦ (queryComplexityR_le hq).trans hp⟩
  obtain ⟨p, hlen, hq⟩ := exists_prog_queryComplexityR L u
  exact ⟨p, hlen.le.trans h, hq⟩

/-- Corollary:
$K_{\mathcal{R}}(u_{0:n}) \le K(\Pi_n(u)) + O(1)$ with constant independent of $u_{0:n}$, the
horizon $n$, the stack depth $k$, and the queried functional. -/
theorem queryComplexityR_le_stackComplexity_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L, queryComplexityR L u ≤ stackComplexity (extremumStack u) + C := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_stackQueryMachine L)
  refine ⟨π.length, fun u ↦ ?_⟩
  obtain ⟨q, hq_len, hq_mem⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (extremumStack u))
  have hans : AnswersAllRQueries L u (π ++ q) :=
    answersAllRQueries_iff.mpr fun c hc ↦ by
      rw [hπ q (encodeWord c), stackQueryMachine_encodeWord hq_mem hc]
  have hle := queryComplexityR_le hans
  rw [List.length_append, hq_len, ← prefixComplexityEnc_def, ← stackComplexity_def] at hle
  omega

/-- Asymptotic form of Corollary `\label{cor:upper}`:
$K_{\mathcal{R}}(u_{0:n}) \le^+ K(\Pi_n(u))$ on `GridSeq L`. -/
theorem asymptoticLe_queryComplexityR_stackComplexity (L : ℕ) :
    queryComplexityR L ≤⁺ (fun u : GridSeq L ↦ stackComplexity (extremumStack u)) :=
  Computability.asymptoticLe_iff.mpr (queryComplexityR_le_stackComplexity_add L)

/-- Combining Corollary `\label{cor:upper}` with data processing gives
$K_{\mathcal{R}}(u_{0:n}) \le K(u_{0:n}) + O(1)$. -/
theorem queryComplexityR_le_prefixComplexityEnc_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L, queryComplexityR L u ≤ prefixComplexityEnc u + C :=
  Computability.asymptoticLe_iff.mp
    ((asymptoticLe_queryComplexityR_stackComplexity L).trans
      (asymptoticLe_stackComplexity_extremumStack L))

/-- Asymptotic form: $K_{\mathcal{R}}(u_{0:n}) \le^+ K(u_{0:n})$ on `GridSeq L`. -/
theorem asymptoticLe_queryComplexityR_prefixComplexityEnc (L : ℕ) :
    queryComplexityR L ≤⁺ prefixComplexityEnc :=
  (asymptoticLe_queryComplexityR_stackComplexity L).trans
    (asymptoticLe_stackComplexity_extremumStack L)

/-! #### Cauchy Real-Approximator $\mathcal{R}$-Query Complexity -/

/-- A Kleene code `c : Nat.Partrec.Code` represents a real-valued functional `F ∈ IsInClassR L`
via rational Cauchy approximations (`|F u - q(u, k)| ≤ 2^{-k}`) that depend on `u` only through
`extremumStack u`. -/
@[expose]
def IsRealClassRCode (L : ℕ) (c : Nat.Partrec.Code) : Prop :=
  (∀ u v : GridSeq L, ∀ k : ℕ, extremumStack u = extremumStack v →
    c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
      c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (v, k))) ∧
  ∃ F : GridSeq L → ℝ, IsInClassR L F ∧
    ∀ (u : GridSeq L) (k : ℕ), ∃ q : ℚ,
      c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
        Part.some (@Encodable.encode ℚ Primcodable.toEncodable q) ∧
      |F u - (q : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional characterization of `IsRealClassRCode`. -/
lemma isRealClassRCode_def (L : ℕ) (c : Nat.Partrec.Code) :
    IsRealClassRCode L c =
      ((∀ u v : GridSeq L, ∀ k : ℕ, extremumStack u = extremumStack v →
        c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
          c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (v, k))) ∧
      ∃ F : GridSeq L → ℝ, IsInClassR L F ∧
        ∀ (u : GridSeq L) (k : ℕ), ∃ q : ℚ,
          c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
            Part.some (@Encodable.encode ℚ Primcodable.toEncodable q) ∧
          |F u - (q : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) := rfl

/-- Every real-valued functional $F \in \mathcal{R}$ (`IsInClassR L F`) is realized by a Cauchy
approximator code `c : Nat.Partrec.Code` satisfying `IsRealClassRCode L c`. -/
theorem exists_isRealClassRCode_of_isInClassR {L : ℕ} {F : GridSeq L → ℝ}
    (hF : IsInClassR L F) :
    ∃ c : Nat.Partrec.Code, IsRealClassRCode L c ∧
      ∃ g : GridSeq L → ℕ → ℚ, Computable₂ g ∧
        (∀ u k, |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
        (∀ u k,
          c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
            Part.some (@Encodable.encode ℚ Primcodable.toEncodable (g u k))) := by
  obtain ⟨f, hf_comp, hf_eq⟩ := stack_sufficiency_real hF
  rcases isComputableRealStackFn_iff.mp hf_comp with ⟨g₀, hg₀_comp, hg₀_approx⟩
  let g : GridSeq L → ℕ → ℚ := fun u k ↦ g₀ (extremumStack u) k
  have hg_comp : Computable₂ g :=
    (hg₀_comp.comp ((computable_extremumStack L).comp Computable.fst) Computable.snd).to₂
  have hcomp_enc : Computable (fun uk : GridSeq L × ℕ ↦
      @Encodable.encode ℚ Primcodable.toEncodable (g uk.1 uk.2)) :=
    Primrec.encode.to_comp.comp hg_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hcomp_enc.partrec
  have heval : ∀ (u : GridSeq L) (k : ℕ),
      c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
        Part.some (@Encodable.encode ℚ Primcodable.toEncodable (g u k)) := by
    intro u k
    have huk := congr_fun hc (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))
    simpa [Nat.Partrec.Code.eval_eq_rfindOpt] using huk
  have happrox : ∀ (u : GridSeq L) (k : ℕ), |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro u k
    rw [hf_eq u]
    exact hg₀_approx (extremumStack u) k
  refine ⟨c, ⟨fun u v k huv ↦ ?_, F, hF, fun u k ↦ ⟨g u k, heval u k, happrox u k⟩⟩,
    g, hg_comp, happrox, heval⟩
  rw [heval u k, heval v k]
  dsimp only [g]
  rw [huv]

/-- A binary program `p : List Bool` answers all real Cauchy $\mathcal{R}$-queries for
`u : GridSeq L` if for every `IsRealClassRCode L c` and precision `k : ℕ`,
`Computability.univPrefixMachine p (encodeWord (c, k))` outputs the unary encoding of
`c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))`. -/
@[expose]
def AnswersAllRealRQueries (L : ℕ) (u : GridSeq L) (p : List Bool) : Prop :=
  ∀ (c : Nat.Partrec.Code) (k : ℕ), IsRealClassRCode L c →
    Computability.univPrefixMachine p (encodeWord (c, k)) =
      (c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))).map
        Computability.natAsString

/-- Definitional characterization of `AnswersAllRealRQueries`. -/
lemma answersAllRealRQueries_def (L : ℕ) (u : GridSeq L) (p : List Bool) :
    AnswersAllRealRQueries L u p =
      (∀ (c : Nat.Partrec.Code) (k : ℕ), IsRealClassRCode L c →
        Computability.univPrefixMachine p (encodeWord (c, k)) =
          (c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))).map
            Computability.natAsString) := rfl

/-- Universal stack-query machine for Cauchy real $\mathcal{R}$-queries. -/
@[expose]
def stackRealQueryMachine (L : ℕ) (q y : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine q []).bind fun w ↦
    match decodeWord (List (GridPoint L × GridPoint L)) w,
        decodeWord (Nat.Partrec.Code × ℕ) y with
    | some s, some ck =>
      (ck.1.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable
        (canonGridSeq L s, ck.2))).map Computability.natAsString
    | _, _ => Part.none

/-- Definitional characterization of `stackRealQueryMachine`. -/
lemma stackRealQueryMachine_def (L : ℕ) (q y : List Bool) :
    stackRealQueryMachine L q y =
      (Computability.univPrefixMachine q []).bind fun w ↦
        match decodeWord (List (GridPoint L × GridPoint L)) w,
            decodeWord (Nat.Partrec.Code × ℕ) y with
        | some s, some ck =>
          (ck.1.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable
            (canonGridSeq L s, ck.2))).map Computability.natAsString
        | _, _ => Part.none := rfl

/-- `stackRealQueryMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_stackRealQueryMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (stackRealQueryMachine L) := by
  have huniv : Partrec (fun qy : List Bool × List Bool ↦
      Computability.univPrefixMachine qy.1 []) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const [])
  have hdecS : Partrec (fun a : (List Bool × List Bool) × List Bool ↦
      Part.ofOption (decodeWord (List (GridPoint L × GridPoint L)) a.2)) :=
    ((computable_decodeWord (List (GridPoint L × GridPoint L))).comp Computable.snd).ofOption
  have hdecC : Partrec (fun b : ((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L) ↦
      Part.ofOption (decodeWord (Nat.Partrec.Code × ℕ) b.1.1.2)) :=
    ((computable_decodeWord (Nat.Partrec.Code × ℕ)).comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst))).ofOption
  have heval : Partrec (fun d : (((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L)) × (Nat.Partrec.Code × ℕ) ↦
      (d.2.1.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable
        (canonGridSeq L d.1.2, d.2.2))).map Computability.natAsString) :=
    Partrec.map
      (Nat.Partrec.Code.eval_part.comp (Computable.fst.comp Computable.snd)
        (Primrec.encode.to_comp.comp
          (((computable_canonGridSeq L).comp (Computable.snd.comp Computable.fst)).pair
            (Computable.snd.comp Computable.snd))))
      (Computability.computable_natAsString.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (stackRealQueryMachine L) := by
    refine Computability.isPlainMachine_iff.mpr
      ((Partrec.bind huniv (Partrec.bind hdecS (Partrec.bind hdecC heval.to₂).to₂).to₂).of_eq
        fun ⟨q, y⟩ ↦ ?_)
    rw [stackRealQueryMachine_def]
    congr 1
    ext w
    rcases hs : decodeWord (List (GridPoint L × GridPoint L)) w with _ | s
    · simp
    · rcases hc : decodeWord (Nat.Partrec.Code × ℕ) y with _ | ck <;> simp [hc]
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ q₁ hq₁ q₂ hq₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []
        q₁ hq₁.fst q₂ hq₂.fst hpref⟩

/-- `stackRealQueryMachine` evaluation theorem on `IsRealClassRCode`. -/
theorem stackRealQueryMachine_encodeWord {L : ℕ} {u : GridSeq L} {q : List Bool}
    (hq : encodeWord (extremumStack u) ∈ Computability.univPrefixMachine q [])
    {c : Nat.Partrec.Code} (k : ℕ) (hc : IsRealClassRCode L c) :
    stackRealQueryMachine L q (encodeWord (c, k)) =
      (c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))).map
        Computability.natAsString := by
  rw [stackRealQueryMachine_def, Part.eq_some_iff.mpr hq, Part.bind_some,
    decodeWord_encodeWord, decodeWord_encodeWord]
  dsimp only
  rw [hc.1 (canonGridSeq L (extremumStack u)) u k
    (extremumStack_canonGridSeq (extremumStack_isValid u))]

/-- Existence of a program answering all Cauchy real $\mathcal{R}$-queries for `u`. -/
theorem exists_answersAllRealRQueries (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, AnswersAllRealRQueries L u p := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_stackRealQueryMachine L)
  obtain ⟨q, _, hq⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (extremumStack u))
  refine ⟨π ++ q, fun c k hc ↦ ?_⟩
  rw [hπ q (encodeWord (c, k)), stackRealQueryMachine_encodeWord hq k hc]

/-- Nonemptiness of program lengths answering all Cauchy real $\mathcal{R}$-queries. -/
lemma exists_len_answersAllRealRQueries (L : ℕ) (u : GridSeq L) :
    ∃ m : ℕ, ∃ p : List Bool, p.length = m ∧ AnswersAllRealRQueries L u p := by
  obtain ⟨p, hp⟩ := exists_answersAllRealRQueries L u
  exact ⟨p.length, p, rfl, hp⟩

/-- Cauchy real $\mathcal{R}$-query Kolmogorov complexity
$K_{\mathcal{R}}^{\mathbb{R}}(u_{0:n})$: length of the shortest binary program answering every
Cauchy real-functional
query $F \in \mathcal{R}$ at every dyadic precision $k \in \mathbb{N}$. -/
@[expose]
noncomputable def queryComplexityRealR (L : ℕ) (u : GridSeq L) : ℕ :=
  @Nat.find (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRealRQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRealRQueries L u)

/-- Definitional characterization of `queryComplexityRealR`. -/
lemma queryComplexityRealR_def (L : ℕ) (u : GridSeq L) :
    queryComplexityRealR L u =
      @Nat.find (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRealRQueries L u p)
        (Classical.decPred _) (exists_len_answersAllRealRQueries L u) := rfl

/-- Attainment of `queryComplexityRealR`. -/
theorem exists_prog_queryComplexityRealR (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, p.length = queryComplexityRealR L u ∧ AnswersAllRealRQueries L u p :=
  @Nat.find_spec (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRealRQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRealRQueries L u)

/-- Minimality of `queryComplexityRealR`. -/
theorem queryComplexityRealR_le {L : ℕ} {u : GridSeq L} {p : List Bool}
    (hp : AnswersAllRealRQueries L u p) :
    queryComplexityRealR L u ≤ p.length :=
  @Nat.find_min' (fun m ↦ ∃ q : List Bool, q.length = m ∧ AnswersAllRealRQueries L u q)
    (Classical.decPred _) (exists_len_answersAllRealRQueries L u) p.length ⟨p, rfl, hp⟩

/-- Upper bound for Cauchy real $\mathcal{R}$-query complexity:
$K_{\mathcal{R}}^{\mathbb{R}}(u_{0:n}) \le K(\Pi_n(u)) + O(1)$. -/
theorem queryComplexityRealR_le_stackComplexity_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      queryComplexityRealR L u ≤ stackComplexity (extremumStack u) + C := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_stackRealQueryMachine L)
  refine ⟨π.length, fun u ↦ ?_⟩
  obtain ⟨q, hq_len, hq_mem⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (extremumStack u))
  have hans : AnswersAllRealRQueries L u (π ++ q) := fun c k hc ↦ by
    rw [hπ q (encodeWord (c, k)), stackRealQueryMachine_encodeWord hq_mem k hc]
  have hle := queryComplexityRealR_le hans
  rw [List.length_append, hq_len, ← prefixComplexityEnc_def, ← stackComplexity_def] at hle
  omega

/-- Asymptotic upper bound for Cauchy real $\mathcal{R}$-query complexity:
$K_{\mathcal{R}}^{\mathbb{R}}(u_{0:n}) \le^+ K(\Pi_n(u))$. -/
theorem asymptoticLe_queryComplexityRealR_stackComplexity (L : ℕ) :
    queryComplexityRealR L ≤⁺ (fun u : GridSeq L ↦ stackComplexity (extremumStack u)) :=
  Computability.asymptoticLe_iff.mpr (queryComplexityRealR_le_stackComplexity_add L)

end QueryComplexity

end Papers.arxiv_2605_18885

end
