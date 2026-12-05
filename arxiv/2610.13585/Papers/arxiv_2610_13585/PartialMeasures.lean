module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.Defs

import TauCeti.Computability.RE

/-!
# Partial Measures, Semimeasures, and Rational Enumeration (`arXiv:2610.13585v1`)

Formalizes partial probability measures, partial computable randomness (`PCR`), semimeasures,
lower semicomputable supermartingales, and an effective dominating enumeration of rational partial
measures from Sections 2–3 of Tomislav Petrović, *"How far is Kolmogorov-Loveland randomness from
Martin-Löf randomness?"* (`arXiv:2610.13585v1`), bridging to `PaperLib` supermartingales.

## Main declarations

- `PartialMeasure`, `PartialMeasure.dom_prefix`, `PartialMeasure.capital`,
  `PartialMeasure.capital_nonneg`, `PartialMeasure.WinsOn`, `PartialMeasure.WinsOn.dom_all`.
- `IsPartialComputableMeasure`, `IsPartiallyComputablyRandom`.
- `Semimeasure`, `Semimeasure.capital`, `Semimeasure.WinsOn`, `IsLowerSemicomputableSemimeasure`,
  `IsLowerSemicomputableSemimeasure.isCESupermartingale_capital`,
  `IsLowerSemicomputableSemimeasure.not_isMartinLofRandom_of_winsOn`.
- `RatPartialMeasure`, `RatPartialMeasure.capital`, `RatPartialMeasure.toPartialMeasure`,
  `RatPartialMeasure.isPartialComputableMeasure_toPartialMeasure`, `PartrecEnumRatMeasures`.
- `slackRat`, `errRat`, `enumRatMeasure`, `partrec₂_enumRatMeasure`, `ratPartialMeasureEnum`,
  `exists_enumRatMeasure_dominates`, `isPartiallyComputablyRandom_of_forall_enumRatMeasure_bdd`,
  `uniformRatMeasure`.

## Source correspondence

Corresponds to `KLR=_EMLR.tex` Sections 2–3 (`L114-131`,
`L168-180`, `L199-200`).

## Formalization Notes

None for the definitions and enumeration results in this module.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability
open scoped Topology

section PartialMeasures

/-- A partial probability measure on finite binary strings `List Bool` (`L114-116`): a partial
function `toFun : List Bool →. ℝ` with `μ(ε) = 1`, `0 ≤ μ(s)`, prefix- and sibling-closed domain,
and `μ(a) = μ(a0) + μ(a1)`. -/
@[ext]
structure PartialMeasure where
  /-- Underlying partial mass function on binary strings. -/
  toFun : List Bool →. ℝ
  /-- Normalization at the empty string: `μ(ε) = 1`. -/
  nil_eq_one : (1 : ℝ) ∈ toFun []
  /-- Nonnegativity on every defined string. -/
  nonneg : ∀ s : List Bool, ∀ x : ℝ, x ∈ toFun s → 0 ≤ x
  /-- Prefix closure of the domain: if `μ(av)` is defined, then `μ(a)` is defined. -/
  parent_dom : ∀ a : List Bool, ∀ v : Bool, (toFun (a ++ [v])).Dom → (toFun a).Dom
  /-- Sibling closure of the domain: if `μ(av)` is defined, then `μ(av̄)` is defined. -/
  sibling_dom : ∀ a : List Bool, ∀ v : Bool, (toFun (a ++ [v])).Dom → (toFun (a ++ [!v])).Dom
  /-- Sibling conservation `μ(a) = μ(a0) + μ(a1)` whenever all three strings are defined. -/
  sibling_add : ∀ a : List Bool, ∀ (ha : (toFun a).Dom) (h0 : (toFun (a ++ [false])).Dom)
    (h1 : (toFun (a ++ [true])).Dom),
    (toFun a).get ha = (toFun (a ++ [false])).get h0 + (toFun (a ++ [true])).get h1

/-- The domain of a `PartialMeasure` always contains `[]`. -/
@[simp, grind ←]
lemma PartialMeasure.dom_nil (μ : PartialMeasure) : (μ.toFun []).Dom := μ.nil_eq_one.1

/-- Evaluation of a `PartialMeasure` at `[]` yields `1`. -/
@[simp, grind =]
lemma PartialMeasure.get_nil (μ : PartialMeasure) (h : (μ.toFun []).Dom) :
    (μ.toFun []).get h = 1 := Part.get_eq_of_mem μ.nil_eq_one h

/-- Every defined value of a `PartialMeasure` is nonnegative. -/
lemma PartialMeasure.get_nonneg (μ : PartialMeasure) {s : List Bool} (h : (μ.toFun s).Dom) :
    0 ≤ (μ.toFun s).get h := μ.nonneg s _ (Part.get_mem h)

/-- Prefix-closure of the domain of a `PartialMeasure`. -/
lemma PartialMeasure.dom_prefix (μ : PartialMeasure) {a b : List Bool}
    (hab : a <+: b) (hb : (μ.toFun b).Dom) : (μ.toFun a).Dom := by
  obtain ⟨t, rfl⟩ := hab
  induction t using List.reverseRecOn with
  | nil => simpa using hb
  | append_singleton u v ih => rw [← List.append_assoc] at hb; exact ih (μ.parent_dom _ v hb)

/-- Every defined value of a `PartialMeasure` is at most `1`. -/
lemma PartialMeasure.get_le_one (μ : PartialMeasure) :
    ∀ (s : List Bool) (h : (μ.toFun s).Dom), (μ.toFun s).get h ≤ 1 := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro h; rw [μ.get_nil h]
  | append_singleton a v ih =>
    intro h
    have ha := μ.parent_dom a v h
    have h0 : (μ.toFun (a ++ [false])).Dom :=
      match v with | false => h | true => μ.sibling_dom a true h
    have h1 : (μ.toFun (a ++ [true])).Dom :=
      match v with | false => μ.sibling_dom a false h | true => h
    have madd := μ.sibling_add a ha h0 h1
    have hnn0 := μ.get_nonneg h0
    have hnn1 := μ.get_nonneg h1
    have iha := ih ha
    cases v <;> linarith

/-- Every value `x ∈ μ.toFun s` of a `PartialMeasure` is at most `1`. -/
lemma PartialMeasure.le_one (μ : PartialMeasure) {s : List Bool} {x : ℝ} (hx : x ∈ μ.toFun s) :
    x ≤ 1 := by rw [← Part.get_eq_of_mem hx hx.1]; exact μ.get_le_one s hx.1

/-- Partial martingale capital `dot{μ}(s) = 2^{|s|} μ(s)` associated with `μ` (`L118`). -/
def PartialMeasure.capital (μ : PartialMeasure) (s : List Bool) : Part ℝ :=
  (μ.toFun s).map (fun x ↦ (2 : ℝ) ^ s.length * x)

/-- Definitional unfolding of `PartialMeasure.capital`. -/
lemma PartialMeasure.capital_def (μ : PartialMeasure) (s : List Bool) :
    μ.capital s = (μ.toFun s).map (fun x ↦ (2 : ℝ) ^ s.length * x) := by rfl

/-- Domain characterization for `PartialMeasure.capital`. -/
@[simp, grind =]
lemma PartialMeasure.capital_dom_iff (μ : PartialMeasure) (s : List Bool) :
    (μ.capital s).Dom ↔ (μ.toFun s).Dom := by rfl

/-- Membership characterization for `PartialMeasure.capital`. -/
@[simp, grind =]
lemma PartialMeasure.mem_capital_iff {μ : PartialMeasure} {s : List Bool} {y : ℝ} :
    y ∈ μ.capital s ↔ ∃ x ∈ μ.toFun s, (2 : ℝ) ^ s.length * x = y := by
  simp [PartialMeasure.capital]

/-- Every value `y ∈ μ.capital s` of a `PartialMeasure` is nonnegative. -/
lemma PartialMeasure.capital_nonneg (μ : PartialMeasure) {s : List Bool} {y : ℝ}
    (hy : y ∈ μ.capital s) : 0 ≤ y := by
  rcases μ.mem_capital_iff.mp hy with ⟨x, hx, rfl⟩
  exact mul_nonneg (by positivity) (μ.nonneg s x hx)

/-- Every value `y ∈ μ.capital s` of a `PartialMeasure` is at most `2 ^ s.length`. -/
lemma PartialMeasure.capital_le_two_pow (μ : PartialMeasure) {s : List Bool} {y : ℝ}
    (hy : y ∈ μ.capital s) : y ≤ (2 : ℝ) ^ s.length := by
  rcases μ.mem_capital_iff.mp hy with ⟨x, hx, rfl⟩
  simpa using mul_le_mul_of_nonneg_left (μ.le_one hx) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s.length)

/-- A `PartialMeasure` wins on `α : ℕ → Bool` (`L125-127`) if `μ.capital` attains arbitrarily
large values along finite prefixes of `α`. -/
def PartialMeasure.WinsOn (μ : PartialMeasure) (α : ℕ → Bool) : Prop :=
  ∀ B : ℝ, ∃ n : ℕ, ∃ y ∈ μ.capital (prefixWord α n), B ≤ y

/-- Definitional unfolding of `PartialMeasure.WinsOn`. -/
lemma PartialMeasure.winsOn_def (μ : PartialMeasure) (α : ℕ → Bool) :
    μ.WinsOn α = (∀ B : ℝ, ∃ n : ℕ, ∃ y ∈ μ.capital (prefixWord α n), B ≤ y) := by rfl

/-- Logical characterization of `PartialMeasure.WinsOn`. -/
@[simp, grind =]
lemma PartialMeasure.winsOn_iff {μ : PartialMeasure} {α : ℕ → Bool} :
    μ.WinsOn α ↔ ∀ B : ℝ, ∃ n : ℕ, ∃ y ∈ μ.capital (prefixWord α n), B ≤ y := by rfl

/-- If `μ : PartialMeasure` wins on `α`, then `μ.toFun` halts on every prefix of `α`. -/
theorem PartialMeasure.WinsOn.dom_all {μ : PartialMeasure} {α : ℕ → Bool}
    (hw : μ.WinsOn α) (n : ℕ) : (μ.toFun (prefixWord α n)).Dom := by
  obtain ⟨m, y, hy, hB⟩ := hw ((2 : ℝ) ^ n + 1)
  have hle : y ≤ (2 : ℝ) ^ m := by simpa [length_prefixWord] using μ.capital_le_two_pow hy
  have hnm : n < m := by
    by_contra! hmn
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn]
  rcases μ.mem_capital_iff.mp hy with ⟨x, hx, -⟩
  exact μ.dom_prefix (prefixWord_isPrefix_iff.mpr hnm.le) hx.1

/-- A `PartialMeasure` is partial computable (`L130`) if a partial recursive rational approximator
converges to `μ(s)` at rate `2 ^ (-k)` on every string `s` where `μ` halts. -/
def IsPartialComputableMeasure (μ : PartialMeasure) : Prop :=
  ∃ approx : List Bool → ℕ →. ℚ, Partrec₂ approx ∧
    ∀ s : List Bool, (h : (μ.toFun s).Dom) → ∀ k : ℕ,
      ∃ q ∈ approx s k, |(μ.toFun s).get h - (q : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional unfolding of `IsPartialComputableMeasure`. -/
lemma isPartialComputableMeasure_def (μ : PartialMeasure) :
    IsPartialComputableMeasure μ =
      (∃ approx : List Bool → ℕ →. ℚ, Partrec₂ approx ∧
        ∀ s : List Bool, (h : (μ.toFun s).Dom) → ∀ k : ℕ,
          ∃ q ∈ approx s k, |(μ.toFun s).get h - (q : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) := by rfl

/-- Logical characterization of `IsPartialComputableMeasure`. -/
@[simp, grind =]
lemma isPartialComputableMeasure_iff {μ : PartialMeasure} :
    IsPartialComputableMeasure μ ↔
      ∃ approx : List Bool → ℕ →. ℚ, Partrec₂ approx ∧
        ∀ s : List Bool, (h : (μ.toFun s).Dom) → ∀ k : ℕ,
          ∃ q ∈ approx s k, |(μ.toFun s).get h - (q : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by rfl

/-- A binary sequence `α : ℕ → Bool` is partially computably random (`PCR`, `L168-170`) if no
partial computable measure wins on `α`. -/
def IsPartiallyComputablyRandom (α : ℕ → Bool) : Prop :=
  ∀ μ : PartialMeasure, IsPartialComputableMeasure μ → ¬ μ.WinsOn α

/-- Definitional unfolding of `IsPartiallyComputablyRandom`. -/
lemma isPartiallyComputablyRandom_def (α : ℕ → Bool) :
    IsPartiallyComputablyRandom α =
      (∀ μ : PartialMeasure, IsPartialComputableMeasure μ → ¬ μ.WinsOn α) := by rfl

/-- Logical characterization of `IsPartiallyComputablyRandom`. -/
@[simp, grind =]
lemma isPartiallyComputablyRandom_iff {α : ℕ → Bool} :
    IsPartiallyComputablyRandom α ↔
      ∀ μ : PartialMeasure, IsPartialComputableMeasure μ → ¬ μ.WinsOn α := by rfl

/-- Negation characterization of `IsPartiallyComputablyRandom`. -/
theorem not_isPartiallyComputablyRandom_iff {α : ℕ → Bool} :
    ¬ IsPartiallyComputablyRandom α ↔
      ∃ μ : PartialMeasure, IsPartialComputableMeasure μ ∧ μ.WinsOn α := by
  rw [isPartiallyComputablyRandom_iff]; push Not; rfl

end PartialMeasures

section Semimeasures

/-- A probability semimeasure on finite binary strings `List Bool` (`L117`): a total function
`toFun : List Bool → ℝ` with `γ([]) = 1`, `0 ≤ γ(s)`, and `γ(a0) + γ(a1) ≤ γ(a)`. -/
@[ext]
structure Semimeasure where
  /-- Underlying total real mass function on binary strings. -/
  toFun : List Bool → ℝ
  /-- Normalization at the empty string: `γ(ε) = 1`. -/
  nil_eq_one : toFun [] = 1
  /-- Nonnegativity on every binary string. -/
  nonneg : ∀ s : List Bool, 0 ≤ toFun s
  /-- Semimeasure superadditivity `γ(a0) + γ(a1) ≤ γ(a)`. -/
  super_step : ∀ a : List Bool, toFun (a ++ [false]) + toFun (a ++ [true]) ≤ toFun a

/-- Supermartingale capital `dot{γ}(s) = 2^{|s|} γ(s)` associated with `γ` (`L118, L129`). -/
def Semimeasure.capital (γ : Semimeasure) (s : List Bool) : ℝ :=
  (2 : ℝ) ^ s.length * γ.toFun s

/-- Definitional unfolding of `Semimeasure.capital`. -/
lemma Semimeasure.capital_def (γ : Semimeasure) (s : List Bool) :
    γ.capital s = (2 : ℝ) ^ s.length * γ.toFun s := by rfl

/-- At the empty string, `γ.capital [] = 1`. -/
@[simp, grind =]
lemma Semimeasure.capital_nil (γ : Semimeasure) : γ.capital [] = 1 := by
  simp [Semimeasure.capital, γ.nil_eq_one]

/-- Every value of `Semimeasure.capital` is nonnegative. -/
lemma Semimeasure.capital_nonneg (γ : Semimeasure) (s : List Bool) : 0 ≤ γ.capital s :=
  mul_nonneg (by positivity) (γ.nonneg s)

/-- The capital `γ.capital` of any `Semimeasure` is a tree supermartingale. -/
theorem Semimeasure.isSupermartingale_capital (γ : Semimeasure) :
    IsSupermartingale γ.capital := by
  refine ⟨γ.capital_nonneg, fun σ ↦ ?_⟩
  simp only [Semimeasure.capital_def, List.length_append, List.length_singleton, pow_succ']
  linarith [mul_le_mul_of_nonneg_left (γ.super_step σ) (by positivity : (0 : ℝ) ≤ 2 ^ σ.length)]

/-- A `Semimeasure` wins on `α : ℕ → Bool` (`L125-127`) if `γ.capital` succeeds on `α`. -/
def Semimeasure.WinsOn (γ : Semimeasure) (α : ℕ → Bool) : Prop := SucceedsOn γ.capital α

/-- Definitional unfolding of `Semimeasure.WinsOn`. -/
lemma Semimeasure.winsOn_def (γ : Semimeasure) (α : ℕ → Bool) :
    γ.WinsOn α = SucceedsOn γ.capital α := by rfl

/-- Logical characterization of `Semimeasure.WinsOn`. -/
@[simp, grind =]
lemma Semimeasure.winsOn_iff {γ : Semimeasure} {α : ℕ → Bool} :
    γ.WinsOn α ↔ SucceedsOn γ.capital α := by rfl

/-- A `Semimeasure` is lower semicomputable (`L131`) if `γ.toFun` is `IsLowerSemicomputable`. -/
def IsLowerSemicomputableSemimeasure (γ : Semimeasure) : Prop :=
  IsLowerSemicomputable γ.toFun

/-- Definitional unfolding of `IsLowerSemicomputableSemimeasure`. -/
lemma isLowerSemicomputableSemimeasure_def (γ : Semimeasure) :
    IsLowerSemicomputableSemimeasure γ = IsLowerSemicomputable γ.toFun := by rfl

/-- Logical characterization of `IsLowerSemicomputableSemimeasure`. -/
@[simp, grind =]
lemma isLowerSemicomputableSemimeasure_iff {γ : Semimeasure} :
    IsLowerSemicomputableSemimeasure γ ↔ IsLowerSemicomputable γ.toFun := by rfl

/-- The capital `γ.capital` of a lower semicomputable semimeasure `γ` is a left-c.e.
supermartingale (`Computability.IsCESupermartingale`). -/
theorem IsLowerSemicomputableSemimeasure.isCESupermartingale_capital {γ : Semimeasure}
    (hγ : IsLowerSemicomputableSemimeasure γ) : IsCESupermartingale γ.capital := by
  rw [isLowerSemicomputableSemimeasure_iff, isLowerSemicomputable_iff] at hγ
  obtain ⟨f, hf, hmono, htend⟩ := hγ
  let g : ℕ → List Bool → ℚ := fun n s ↦ (2 : ℚ) ^ s.length * f s n
  have hg : Computable₂ g := Computable₂.mk <| computable_rat_mul.comp
    ((computable_rat_pow.comp (Computable.const (2 : ℚ)) Primrec.list_length.to_comp).comp
      Computable.snd) (hf.comp Computable.snd Computable.fst)
  exact ⟨γ.isSupermartingale_capital, isLeftCE_of_tendsto_computable_rat g hg
    (fun s ↦ monotone_nat_of_le_succ fun n ↦ mul_le_mul_of_nonneg_left (hmono s n) (by positivity))
    (fun s ↦ by simpa [g, Semimeasure.capital_def] using (htend s).const_mul ((2 : ℝ) ^ s.length))⟩

/-- If a lower semicomputable semimeasure `γ` wins on `α : ℕ → Bool`, then `α` is not
Martin-Löf random (`¬ Computability.IsMartinLofRandom α`, `L177`). -/
theorem IsLowerSemicomputableSemimeasure.not_isMartinLofRandom_of_winsOn {γ : Semimeasure}
    (hγ : IsLowerSemicomputableSemimeasure γ) {α : ℕ → Bool} (hw : γ.WinsOn α) :
    ¬ IsMartinLofRandom α :=
  fun hmlr ↦ (isMartinLofRandom_iff_forall_isCESupermartingale.mp hmlr) γ.capital
    hγ.isCESupermartingale_capital (Semimeasure.winsOn_iff.mp hw)

/-- The uniform fair-coin semimeasure `s ↦ 2⁻¹ ^ s.length`. -/
noncomputable def uniformSemimeasure : Semimeasure where
  toFun s := (2 : ℝ)⁻¹ ^ s.length
  nil_eq_one := by simp
  nonneg _ := by positivity
  super_step a := by
    simp only [List.length_append, List.length_singleton, pow_succ]; ring_nf; exact le_rfl

/-- `uniformSemimeasure` is lower semicomputable. -/
theorem isLowerSemicomputableSemimeasure_uniformSemimeasure :
    IsLowerSemicomputableSemimeasure uniformSemimeasure := by
  rw [isLowerSemicomputableSemimeasure_iff, isLowerSemicomputable_iff]
  refine ⟨fun s _ ↦ (2 : ℚ)⁻¹ ^ s.length, Computable₂.mk <| computable_rat_pow.comp
    (Computable.const ((2 : ℚ)⁻¹)) (Primrec.list_length.to_comp.comp Computable.fst),
    fun _ _ ↦ le_rfl, fun s ↦ by simp [uniformSemimeasure]⟩

end Semimeasures

section RatPartialMeasures

/-- A rational partial probability measure `toFun : List Bool →. ℚ` satisfying the rational
analogues of the `PartialMeasure` axioms. -/
@[ext]
structure RatPartialMeasure where
  /-- Underlying partial rational mass function on binary strings. -/
  toFun : List Bool →. ℚ
  /-- Normalization at the empty string: `μ(ε) = 1`. -/
  nil_eq_one : (1 : ℚ) ∈ toFun []
  /-- Nonnegativity on every defined string. -/
  nonneg : ∀ s : List Bool, ∀ q : ℚ, q ∈ toFun s → 0 ≤ q
  /-- Prefix closure of the domain: if `μ(av)` is defined, then `μ(a)` is defined. -/
  parent_dom : ∀ a : List Bool, ∀ v : Bool, (toFun (a ++ [v])).Dom → (toFun a).Dom
  /-- Sibling closure of the domain: if `μ(av)` is defined, then `μ(av̄)` is defined. -/
  sibling_dom : ∀ a : List Bool, ∀ v : Bool, (toFun (a ++ [v])).Dom → (toFun (a ++ [!v])).Dom
  /-- Sibling conservation `μ(a) = μ(a0) + μ(a1)` whenever all three strings are defined. -/
  sibling_add : ∀ a : List Bool, ∀ (ha : (toFun a).Dom) (h0 : (toFun (a ++ [false])).Dom)
    (h1 : (toFun (a ++ [true])).Dom),
    (toFun a).get ha = (toFun (a ++ [false])).get h0 + (toFun (a ++ [true])).get h1

/-- Prefix-closure of the domain of a `RatPartialMeasure`. -/
lemma RatPartialMeasure.dom_prefix (μ : RatPartialMeasure) {a b : List Bool}
    (hab : a <+: b) (hb : (μ.toFun b).Dom) : (μ.toFun a).Dom := by
  obtain ⟨t, rfl⟩ := hab
  induction t using List.reverseRecOn with
  | nil => simpa using hb
  | append_singleton u v ih => rw [← List.append_assoc] at hb; exact ih (μ.parent_dom _ v hb)

/-- Rational partial martingale capital `dot{μ}(s) = 2^{|s|} μ(s)` for `RatPartialMeasure`. -/
def RatPartialMeasure.capital (μ : RatPartialMeasure) (s : List Bool) : Part ℚ :=
  (μ.toFun s).map (fun q ↦ (2 : ℚ) ^ s.length * q)

/-- Definitional unfolding of `RatPartialMeasure.capital`. -/
lemma RatPartialMeasure.capital_def (μ : RatPartialMeasure) (s : List Bool) :
    μ.capital s = (μ.toFun s).map (fun q ↦ (2 : ℚ) ^ s.length * q) := by rfl

/-- Membership characterization for `RatPartialMeasure.capital`. -/
@[simp, grind =]
lemma RatPartialMeasure.mem_capital_iff {μ : RatPartialMeasure} {s : List Bool} {q : ℚ} :
    q ∈ μ.capital s ↔ ∃ r ∈ μ.toFun s, (2 : ℚ) ^ s.length * r = q := by
  simp [RatPartialMeasure.capital]

/-- Every value `q ∈ μ.capital s` of a `RatPartialMeasure` is nonnegative. -/
lemma RatPartialMeasure.capital_nonneg (μ : RatPartialMeasure) {s : List Bool} {q : ℚ}
    (hq : q ∈ μ.capital s) : 0 ≤ q := by
  rcases μ.mem_capital_iff.mp hq with ⟨r, hr, rfl⟩
  exact mul_nonneg (by positivity) (μ.nonneg s r hr)

/-- Coerces a `RatPartialMeasure` into a real-valued `PartialMeasure`. -/
def RatPartialMeasure.toPartialMeasure (μ : RatPartialMeasure) : PartialMeasure where
  toFun s := (μ.toFun s).map (Rat.cast : ℚ → ℝ)
  nil_eq_one := (Part.mem_map_iff _).mpr ⟨1, μ.nil_eq_one, by simp⟩
  nonneg s _ hx := by
    rcases (Part.mem_map_iff _).mp hx with ⟨q, hq, rfl⟩
    exact Rat.cast_nonneg.mpr (μ.nonneg s q hq)
  parent_dom a v h := μ.parent_dom a v h
  sibling_dom a v h := μ.sibling_dom a v h
  sibling_add a ha h0 h1 := by
    change ((μ.toFun a).get ha : ℝ) =
      ((μ.toFun (a ++ [false])).get h0 : ℝ) + ((μ.toFun (a ++ [true])).get h1 : ℝ)
    exact_mod_cast μ.sibling_add a ha h0 h1

/-- Membership in `μ.toPartialMeasure.toFun s` comes from `ℚ → ℝ` casting. -/
@[simp, grind =]
lemma RatPartialMeasure.mem_toPartialMeasure_iff {μ : RatPartialMeasure} {s : List Bool}
    {x : ℝ} : x ∈ μ.toPartialMeasure.toFun s ↔ ∃ q ∈ μ.toFun s, (q : ℝ) = x := by
  simp [RatPartialMeasure.toPartialMeasure]

/-- Membership in `μ.toPartialMeasure.capital s` corresponds to casting `μ.capital s`. -/
lemma RatPartialMeasure.mem_capital_toPartialMeasure_iff {μ : RatPartialMeasure}
    {s : List Bool} {y : ℝ} :
    y ∈ μ.toPartialMeasure.capital s ↔ ∃ q ∈ μ.capital s, (q : ℝ) = y := by
  simp only [PartialMeasure.mem_capital_iff, RatPartialMeasure.mem_toPartialMeasure_iff,
    RatPartialMeasure.mem_capital_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨(2 : ℚ) ^ s.length * r, ⟨r, hr, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨(r : ℝ), ⟨r, hr, rfl⟩, by push_cast; rfl⟩

/-- Any `RatPartialMeasure` with `Partrec μ.toFun` induces a partial computable measure. -/
theorem RatPartialMeasure.isPartialComputableMeasure_toPartialMeasure {μ : RatPartialMeasure}
    (hμ : Partrec μ.toFun) : IsPartialComputableMeasure μ.toPartialMeasure := by
  refine ⟨fun s _ ↦ μ.toFun s, hμ.comp Computable.fst, fun s h _ ↦ ?_⟩
  have hdom : (μ.toFun s).Dom := h
  refine ⟨(μ.toFun s).get hdom, Part.get_mem hdom, ?_⟩
  have hget : (μ.toPartialMeasure.toFun s).get h = ((μ.toFun s).get hdom : ℝ) := rfl
  rw [hget, sub_self, abs_zero]; positivity

/-- A uniform partial-recursive enumeration of `RatPartialMeasure` values. -/
@[ext]
structure PartrecEnumRatMeasures where
  /-- Indexed family of rational partial measures. -/
  enum : ℕ → RatPartialMeasure
  /-- Uniform partial recursiveness in `(e, s)`. -/
  partrec : Partrec₂ (fun e s ↦ (enum e).toFun s)

end RatPartialMeasures

section EnumRatMeasure

/-- Dyadic slack sequence `2⁻¹ ^ (n + 1) + 2⁻¹ ^ (2 * n + 2)` reserving mass for rounding. -/
def slackRat (n : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ (n + 1) + (2 : ℚ)⁻¹ ^ (2 * n + 2)

/-- Definitional unfolding of `slackRat`. -/
lemma slackRat_def (n : ℕ) :
    slackRat n = (2 : ℚ)⁻¹ ^ (n + 1) + (2 : ℚ)⁻¹ ^ (2 * n + 2) := by rfl

/-- Dyadic approximation error tolerance `2⁻¹ ^ (2 * n + 4)` at depth `n`. -/
def errRat (n : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ (2 * n + 4)

/-- Definitional unfolding of `errRat`. -/
lemma errRat_def (n : ℕ) : errRat n = (2 : ℚ)⁻¹ ^ (2 * n + 4) := by rfl

/-- Base slack at depth `0` equals `3 / 4`. -/
lemma slackRat_zero : slackRat 0 = 3 / 4 := by rw [slackRat_def]; norm_num

/-- Base slack at depth `0` satisfies `slackRat 0 ≤ 1`. -/
lemma slackRat_zero_le_one : slackRat 0 ≤ 1 := by rw [slackRat_zero]; norm_num

/-- Nonnegativity of `slackRat`. -/
lemma slackRat_nonneg (n : ℕ) : 0 ≤ slackRat n := by rw [slackRat_def]; positivity

/-- Nonnegativity of `errRat`. -/
lemma errRat_nonneg (n : ℕ) : 0 ≤ errRat n := by rw [errRat_def]; positivity

/-- Exact conservation identity `slackRat n = 2 * slackRat (n + 1) + 2 * errRat n`. -/
lemma slackRat_eq_two_mul_add (n : ℕ) :
    slackRat n = 2 * slackRat (n + 1) + 2 * errRat n := by
  rw [slackRat_def, slackRat_def, errRat_def]
  have h1 : 2 * (2 : ℚ)⁻¹ ^ (n + 1 + 1) = (2 : ℚ)⁻¹ ^ (n + 1) := by rw [pow_succ']; ring
  have h2 : 2 * (2 : ℚ)⁻¹ ^ (2 * (n + 1) + 2) + 2 * (2 : ℚ)⁻¹ ^ (2 * n + 4) =
      (2 : ℚ)⁻¹ ^ (2 * n + 2) := by
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring,
      show 2 * n + 4 = (2 * n + 2) + 2 by ring, pow_add]
    norm_num; ring
  linarith

private def enumRatStep (e : ℕ) (s : List Bool) (k : ℕ) (r : ℚ) : Part ℚ :=
  let c := Denumerable.ofNat Nat.Partrec.Code e
  let arg := Encodable.encode (s.take k ++ [false], 2 * k + 4)
  (c.eval arg).bind fun n ↦
    let r₀ := (max (Denumerable.ofNat ℚ n) 0 + slackRat (k + 1) + errRat k) / 2
    Part.assert (0 ≤ r₀ ∧ r₀ ≤ r) fun _ ↦
      Part.some (if s.getD k false then r - r₀ else r₀)

private def enumRatPrefix (e : ℕ) (s : List Bool) : ℕ → Part ℚ
  | 0 => Part.some 1
  | k + 1 => (enumRatPrefix e s k).bind (enumRatStep e s k)

private lemma enumRatPrefix_eq_of_isPrefix (e : ℕ) {a s : List Bool} (has : a <+: s) :
    ∀ k : ℕ, k ≤ a.length → enumRatPrefix e a k = enumRatPrefix e s k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hka := Nat.le_of_succ_le hk
    rw [enumRatPrefix, enumRatPrefix, ih hka]
    congr 1; funext r; obtain ⟨t, rfl⟩ := has
    have htake : (a ++ t).take k = a.take k := List.take_append_of_le_length hka
    have hgetD : (a ++ t).getD k false = a.getD k false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
    simp only [enumRatStep, htake, hgetD]

private lemma enumRatPrefix_nonneg (e : ℕ) (s : List Bool) :
    ∀ (k : ℕ) (q : ℚ), q ∈ enumRatPrefix e s k → 0 ≤ q := by
  intro k q hq
  cases k with
  | zero => rw [enumRatPrefix, Part.mem_some_iff] at hq; subst hq; norm_num
  | succ k =>
    rw [enumRatPrefix, Part.mem_bind_iff] at hq
    obtain ⟨r, -, hr⟩ := hq
    simp only [enumRatStep, Part.mem_bind_iff, Part.mem_assert_iff, Part.mem_some_iff] at hr
    obtain ⟨n, -, ⟨h0, hle⟩, hq⟩ := hr; subst hq; split_ifs <;> linarith

private lemma enumRatPrefix_append_singleton (e : ℕ) (a : List Bool) (v : Bool) :
    enumRatPrefix e (a ++ [v]) (a ++ [v]).length =
      (enumRatPrefix e a a.length).bind fun r ↦
        ((Denumerable.ofNat Nat.Partrec.Code e).eval
            (Encodable.encode (a ++ [false], 2 * a.length + 4))).bind fun n ↦
          let r₀ := (max (Denumerable.ofNat ℚ n) 0 + slackRat (a.length + 1) +
            errRat a.length) / 2
          Part.assert (0 ≤ r₀ ∧ r₀ ≤ r) fun _ ↦ Part.some (if v then r - r₀ else r₀) := by
  rw [List.length_append, List.length_singleton, enumRatPrefix,
    ← enumRatPrefix_eq_of_isPrefix e ⟨[v], rfl⟩ a.length le_rfl]
  congr 1; funext r
  have hgetD : (a ++ [v]).getD a.length false = v := by simp [List.getD_eq_getElem?_getD]
  dsimp only [enumRatStep]; rw [List.take_left, hgetD]

/-- Concrete effective enumeration `ℕ → RatPartialMeasure` decoding index `e` via
`Denumerable.ofNat Nat.Partrec.Code e` and splitting mass via `slackRat` and `errRat` (`L199-200`).
-/
def enumRatMeasure (e : ℕ) : RatPartialMeasure where
  toFun s := enumRatPrefix e s s.length
  nil_eq_one := by simp [enumRatPrefix]
  nonneg s q hq := enumRatPrefix_nonneg e s s.length q hq
  parent_dom a v h := by rw [enumRatPrefix_append_singleton] at h; exact h.of_bind
  sibling_dom a v h := by
    rw [enumRatPrefix_append_singleton] at h ⊢
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp h
    simp only [Part.mem_bind_iff, Part.mem_assert_iff, Part.mem_some_iff] at hq
    obtain ⟨r, hr, n, hn, hb, -⟩ := hq
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind_iff.mpr
      ⟨r, hr, Part.mem_bind_iff.mpr ⟨n, hn, Part.mem_assert_iff.mpr ⟨hb, Part.mem_some _⟩⟩⟩⟩
  sibling_add a ha h0 h1 := by
    let val0 := (enumRatPrefix e (a ++ [false]) (a ++ [false]).length).get h0
    let val1 := (enumRatPrefix e (a ++ [true]) (a ++ [true]).length).get h1
    have h0m : val0 ∈ enumRatPrefix e (a ++ [false]) (a ++ [false]).length := Part.get_mem h0
    have h1m : val1 ∈ enumRatPrefix e (a ++ [true]) (a ++ [true]).length := Part.get_mem h1
    rw [enumRatPrefix_append_singleton] at h0m h1m
    simp only [Part.mem_bind_iff, Part.mem_assert_iff, Part.mem_some_iff] at h0m h1m
    obtain ⟨r₀', hr₀', n₀, hn₀, _, hval₀⟩ := h0m
    obtain ⟨r₁', hr₁', n₁, hn₁, _, hval₁⟩ := h1m
    have hr := Part.get_mem ha
    obtain rfl := Part.mem_unique hr₀' hr
    obtain rfl := Part.mem_unique hr₁' hr
    obtain rfl := Part.mem_unique hn₀ hn₁
    simp only [Bool.false_eq_true, ↓reduceIte] at hval₀
    simp only [↓reduceIte] at hval₁
    change (enumRatPrefix e a a.length).get ha = val0 + val1
    rw [hval₀, hval₁]; ring

private lemma enumRatMeasure_toFun_eq (e : ℕ) (s : List Bool) :
    (enumRatMeasure e).toFun s = enumRatPrefix e s s.length := by rfl

private lemma rat_le_computable :
    ∃ fle : ℚ × ℚ → Bool, Computable fle ∧ ∀ a b : ℚ, fle (a, b) = true ↔ a ≤ b := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact ⟨fle, hfle, fun a b ↦ Eq.to_iff (congr_fun heq (a, b)).symm⟩

private lemma computable_errRat : Computable errRat :=
  (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹))
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 4)).to_comp)).of_eq fun _ ↦ rfl

private lemma computable_slackRat : Computable slackRat :=
  (computable_rat_add.comp (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) Computable.succ)
    (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) ((Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)).to_comp))).of_eq
    fun _ ↦ rfl

private lemma computable_ratMaxZero : Computable (fun q : ℚ ↦ max q 0) := by
  obtain ⟨fle, hfle, hle_iff⟩ := rat_le_computable
  refine (Computable.cond (hfle.comp (Computable.id.pair (Computable.const (0 : ℚ))))
    (Computable.const (0 : ℚ)) Computable.id).of_eq fun q ↦ ?_
  dsimp only [id_eq]
  by_cases hq : q ≤ 0
  · rw [(hle_iff q 0).mpr hq]; simp [max_eq_right hq]
  · rw [Bool.eq_false_iff.mpr fun h ↦ hq ((hle_iff q 0).mp h)]; simp [(not_le.mp hq).le]

private lemma partrec_enumRatStep :
    Partrec (fun z : (ℕ × List Bool) × (ℕ × ℚ) ↦ enumRatStep z.1.1 z.1.2 z.2.1 z.2.2) := by
  have he : Computable fun z : (ℕ × List Bool) × (ℕ × ℚ) ↦ z.1.1 :=
    Computable.fst.comp Computable.fst
  have hs : Computable fun z : (ℕ × List Bool) × (ℕ × ℚ) ↦ z.1.2 :=
    Computable.snd.comp Computable.fst
  have hk : Computable fun z : (ℕ × List Bool) × (ℕ × ℚ) ↦ z.2.1 :=
    Computable.fst.comp Computable.snd
  have hr : Computable fun z : (ℕ × List Bool) × (ℕ × ℚ) ↦ z.2.2 :=
    Computable.snd.comp Computable.snd
  have harg : Computable fun z : (ℕ × List Bool) × (ℕ × ℚ) ↦
      Encodable.encode (z.1.2.take z.2.1 ++ [false], 2 * z.2.1 + 4) :=
    Computable.encode.comp ((Computable.list_concat.comp (Primrec.list_take.to_comp.comp hk hs)
      (Computable.const false)).pair ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.id) (Primrec.const 4)).to_comp.comp hk))
  have heval := Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp he) harg
  obtain ⟨fle, hfle, hle_iff⟩ := rat_le_computable
  let r₀Fn : ((ℕ × List Bool) × (ℕ × ℚ)) × ℕ → ℚ := fun w ↦
    (max (Denumerable.ofNat ℚ w.2) 0 + slackRat (w.1.2.1 + 1) + errRat w.1.2.1) / 2
  have hr₀ : Computable r₀Fn := computable_rat_div.comp (computable_rat_add.comp
    (computable_rat_add.comp (computable_ratMaxZero.comp ((Computable.ofNat ℚ).comp Computable.snd))
      (computable_slackRat.comp (Computable.succ.comp (hk.comp Computable.fst))))
    (computable_errRat.comp (hk.comp Computable.fst))) (Computable.const (2 : ℚ))
  have hcond := Primrec.and.to_comp.comp (hfle.comp ((Computable.const (0 : ℚ)).pair hr₀))
    (hfle.comp (hr₀.pair (hr.comp Computable.fst)))
  have hres := Computable.cond ((Primrec.list_getD false).to_comp.comp (hs.comp Computable.fst)
    (hk.comp Computable.fst)) (computable_rat_sub.comp (hr.comp Computable.fst) hr₀) hr₀
  have hinner : Partrec fun w : ((ℕ × List Bool) × (ℕ × ℚ)) × ℕ ↦
      Part.assert (0 ≤ r₀Fn w ∧ r₀Fn w ≤ w.1.2.2) fun _ ↦
        Part.some (if w.1.1.2.getD w.1.2.1 false then w.1.2.2 - r₀Fn w else r₀Fn w) := by
    refine (Partrec.cond hcond hres.partrec Partrec.none).of_eq fun w ↦ ?_
    have hiff : (fle (0, r₀Fn w) && fle (r₀Fn w, w.1.2.2)) = true ↔
        0 ≤ r₀Fn w ∧ r₀Fn w ≤ w.1.2.2 := by simp only [Bool.and_eq_true, hle_iff]
    by_cases h : 0 ≤ r₀Fn w ∧ r₀Fn w ≤ w.1.2.2
    · rw [hiff.mpr h, Bool.cond_true, Part.assert_pos h]; simp [Bool.cond_eq_ite]
    · rw [Bool.eq_false_iff.mpr (mt hiff.mp h), Bool.cond_false, Part.assert_neg h]
  exact heval.bind hinner.to₂

/-- The enumeration `(e, s) ↦ (enumRatMeasure e).toFun s` is uniformly partial recursive. -/
theorem partrec₂_enumRatMeasure : Partrec₂ (fun e s ↦ (enumRatMeasure e).toFun s) := by
  refine (Partrec.nat_rec (Primrec.list_length.to_comp.comp Computable.snd)
    (Computable.const (1 : ℚ)).partrec partrec_enumRatStep.to₂).of_eq fun ⟨e, s⟩ ↦ ?_
  dsimp only; rw [enumRatMeasure_toFun_eq]
  suffices ∀ k : ℕ, k.rec (Part.some (1 : ℚ))
      (fun y IH ↦ IH.bind fun r ↦ enumRatStep e s y r) = enumRatPrefix e s k from this s.length
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp only [enumRatPrefix, ih]

/-- Concrete effective enumeration of rational partial measures backed by `enumRatMeasure`. -/
def ratPartialMeasureEnum : PartrecEnumRatMeasures where
  enum := enumRatMeasure
  partrec := partrec₂_enumRatMeasure

/-- Every partial computable measure `μ : PartialMeasure` is dominated up to factor `2` by
`enumRatMeasure e` for some program index `e : ℕ` (`L199`). -/
theorem exists_enumRatMeasure_dominates {μ : PartialMeasure}
    (hμ : IsPartialComputableMeasure μ) :
    ∃ e : ℕ, ∀ s : List Bool, ∀ x : ℝ, x ∈ μ.toFun s →
      ∃ q ∈ (enumRatMeasure e).toFun s, x ≤ 2 * (q : ℝ) := by
  obtain ⟨approx, happrox, herr⟩ := hμ
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp happrox
  refine ⟨Encodable.encode c, fun s x hx ↦ ?_⟩
  have hcode : ∀ a : List Bool, ∀ k : ℕ, ∀ q ∈ approx a k,
      @Encodable.encode ℚ Primcodable.toEncodable q ∈
        (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)).eval
          (Encodable.encode (a, k)) := by
    intro a k q hq; rw [Denumerable.ofNat_encode, hc]
    simpa only [Encodable.encodek, Part.coe_some, Part.bind_some] using
      Part.mem_map (@Encodable.encode ℚ Primcodable.toEncodable) hq
  suffices hinv : ∀ u : List Bool, (hu : (μ.toFun u).Dom) →
      ∃ q ∈ (enumRatMeasure (Encodable.encode c)).toFun u,
        (μ.toFun u).get hu + (slackRat u.length : ℝ) ≤ 2 * (q : ℝ) by
    obtain ⟨q, hq, hbound⟩ := hinv s hx.1
    have hsnn : (0 : ℝ) ≤ (slackRat s.length : ℝ) :=
      Rat.cast_nonneg.mpr (slackRat_nonneg s.length)
    exact ⟨q, hq, by rw [← Part.get_eq_of_mem hx hx.1]; linarith⟩
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro hu
    refine ⟨1, by simp [enumRatMeasure, enumRatPrefix], ?_⟩
    rw [μ.get_nil hu, List.length_nil]
    have hs0 : (slackRat 0 : ℝ) = 3 / 4 := by rw [slackRat_zero]; norm_num
    simp only [Rat.cast_one]; linarith
  | append_singleton a v ih =>
    intro huv
    have ha := μ.parent_dom a v huv
    have h0 : (μ.toFun (a ++ [false])).Dom :=
      match v with | false => huv | true => μ.sibling_dom a true huv
    have h1 : (μ.toFun (a ++ [true])).Dom :=
      match v with | false => μ.sibling_dom a false huv | true => huv
    obtain ⟨r, hr, hr_bound⟩ := ih ha
    obtain ⟨q₀, hq₀, happrox₀⟩ := herr (a ++ [false]) h0 (2 * a.length + 4)
    let r₀ : ℚ := (max q₀ 0 + slackRat (a.length + 1) + errRat a.length) / 2
    have herr_eq : ((errRat a.length : ℚ) : ℝ) =
        (2 : ℝ) ^ (-((2 * a.length + 4 : ℕ) : ℤ)) := by
      rw [errRat_def, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, inv_pow, ← zpow_natCast,
        ← zpow_neg]
    have hm0_nn := μ.get_nonneg h0
    have hm1_nn := μ.get_nonneg h1
    have hm_eq := μ.sibling_add a ha h0 h1
    have hq₀_le : (q₀ : ℝ) ≤ (μ.toFun (a ++ [false])).get h0 + (errRat a.length : ℝ) := by
      linarith [(abs_sub_le_iff.mp happrox₀).2]
    have hle_q₀ : (μ.toFun (a ++ [false])).get h0 - (errRat a.length : ℝ) ≤ (q₀ : ℝ) := by
      linarith [(abs_sub_le_iff.mp happrox₀).1]
    have hmax_lo : (μ.toFun (a ++ [false])).get h0 ≤
        ((max q₀ 0 : ℚ) : ℝ) + (errRat a.length : ℝ) := by
      push_cast; linarith [le_max_left (q₀ : ℝ) 0]
    have hmax_hi : ((max q₀ 0 : ℚ) : ℝ) ≤
        (μ.toFun (a ++ [false])).get h0 + (errRat a.length : ℝ) := by
      push_cast; exact max_le hq₀_le (add_nonneg hm0_nn (Rat.cast_nonneg.mpr (errRat_nonneg _)))
    have hr₀_nn : 0 ≤ r₀ := by
      dsimp only [r₀]; linarith [slackRat_nonneg (a.length + 1), errRat_nonneg a.length,
        le_max_right q₀ 0]
    have hr₀_real : 2 * (r₀ : ℝ) =
        ((max q₀ 0 : ℚ) : ℝ) + (slackRat (a.length + 1) : ℝ) + (errRat a.length : ℝ) := by
      dsimp only [r₀]; push_cast; ring
    have hslack_rec : (slackRat a.length : ℝ) =
        2 * (slackRat (a.length + 1) : ℝ) + 2 * (errRat a.length : ℝ) := by
      exact_mod_cast slackRat_eq_two_mul_add a.length
    have hr₀_le_r : r₀ ≤ r := by
      rw [← Rat.cast_le (K := ℝ)]
      have hs1_nn : (0 : ℝ) ≤ (slackRat (a.length + 1) : ℝ) :=
        Rat.cast_nonneg.mpr (slackRat_nonneg (a.length + 1))
      linarith
    have hmem : (if v then r - r₀ else r₀) ∈
        (enumRatMeasure (Encodable.encode c)).toFun (a ++ [v]) := by
      rw [enumRatMeasure_toFun_eq, enumRatPrefix_append_singleton, Part.mem_bind_iff]
      refine ⟨r, hr, Part.mem_bind_iff.mpr ⟨@Encodable.encode ℚ Primcodable.toEncodable q₀,
        hcode (a ++ [false]) (2 * a.length + 4) q₀ hq₀, ?_⟩⟩
      dsimp only; rw [Denumerable.ofNat_encode q₀]
      exact Part.mem_assert_iff.mpr ⟨⟨hr₀_nn, hr₀_le_r⟩, Part.mem_some _⟩
    refine ⟨if v then r - r₀ else r₀, hmem, ?_⟩
    rw [List.length_append, List.length_singleton]
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hget : (μ.toFun (a ++ [false])).get huv = (μ.toFun (a ++ [false])).get h0 := rfl
      linarith
    · simp only [↓reduceIte, Rat.cast_sub]
      have hget : (μ.toFun (a ++ [true])).get huv = (μ.toFun (a ++ [true])).get h1 := rfl
      linarith

/-- If every `enumRatMeasure e` either fails to halt on some prefix of `α` or has bounded capital
along `α`, then `α` is partially computably random (`PCR`). -/
theorem isPartiallyComputablyRandom_of_forall_enumRatMeasure_bdd {α : ℕ → Bool}
    (hbdd : ∀ e : ℕ, (∃ n : ℕ, ¬ ((enumRatMeasure e).toFun (prefixWord α n)).Dom) ∨
      (∃ B : ℝ, ∀ n : ℕ, ∀ q ∈ (enumRatMeasure e).capital (prefixWord α n), (q : ℝ) ≤ B)) :
    IsPartiallyComputablyRandom α := by
  intro μ hμ hw
  obtain ⟨e, he⟩ := exists_enumRatMeasure_dominates hμ
  rcases hbdd e with ⟨n, hndom⟩ | ⟨B, hB⟩
  · obtain ⟨q, hq, -⟩ := he (prefixWord α n) _ (Part.get_mem (hw.dom_all n))
    exact hndom hq.1
  · obtain ⟨n, y, hy, hbig⟩ := hw (2 * B + 1)
    rcases μ.mem_capital_iff.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hxq⟩ := he (prefixWord α n) x hx
    have hqB : (((2 : ℚ) ^ (prefixWord α n).length * q : ℚ) : ℝ) ≤ B :=
      hB n _ (RatPartialMeasure.mem_capital_iff.mpr ⟨q, hq, rfl⟩)
    have h1 : (2 : ℝ) ^ (prefixWord α n).length * x ≤
        2 * (((2 : ℚ) ^ (prefixWord α n).length * q : ℚ) : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (prefixWord α n).length by positivity]
    linarith

/-- The uniform fair-coin rational partial measure `s ↦ 2⁻¹ ^ s.length`. -/
def uniformRatMeasure : RatPartialMeasure where
  toFun s := Part.some ((2 : ℚ)⁻¹ ^ s.length)
  nil_eq_one := by simp
  nonneg s q hq := by rw [Part.mem_some_iff] at hq; subst hq; positivity
  parent_dom _ _ _ := trivial
  sibling_dom _ _ _ := trivial
  sibling_add a ha h0 h1 := by
    simp only [Part.get_some, List.length_append, List.length_singleton, pow_succ]; ring

/-- The underlying function of `uniformRatMeasure` is partial recursive. -/
theorem partrec_uniformRatMeasure : Partrec uniformRatMeasure.toFun :=
  (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹))
    Primrec.list_length.to_comp).partrec

/-- `uniformRatMeasure.toPartialMeasure` is a partial computable measure. -/
theorem isPartialComputableMeasure_uniformRatMeasure :
    IsPartialComputableMeasure uniformRatMeasure.toPartialMeasure :=
  RatPartialMeasure.isPartialComputableMeasure_toPartialMeasure partrec_uniformRatMeasure

/-- `uniformRatMeasure` has constant capital `1` on every binary string. -/
@[simp, grind =]
lemma uniformRatMeasure_capital (s : List Bool) : uniformRatMeasure.capital s = Part.some 1 := by
  ext q
  simp only [RatPartialMeasure.mem_capital_iff, uniformRatMeasure, Part.mem_some_iff]
  constructor
  · rintro ⟨r, rfl, rfl⟩; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  · rintro rfl; exact ⟨(2 : ℚ)⁻¹ ^ s.length, rfl,
      by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]⟩

/-- `uniformRatMeasure` never wins on any binary sequence `α : ℕ → Bool`. -/
theorem uniformRatMeasure_not_winsOn (α : ℕ → Bool) :
    ¬ uniformRatMeasure.toPartialMeasure.WinsOn α := by
  intro hw
  obtain ⟨n, y, hy, hle⟩ := hw 2
  rcases RatPartialMeasure.mem_capital_toPartialMeasure_iff.mp hy with ⟨q, hq, rfl⟩
  rw [uniformRatMeasure_capital, Part.mem_some_iff] at hq; subst hq; norm_num at hle

end EnumRatMeasure

end Papers.arxiv_2610_13585
