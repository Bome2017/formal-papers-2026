module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07380.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Classical Wirings: General Two-Box Deterministic Ordered Wirings

Formalization of two-box classical deterministic ordered wirings (`Section 2.2`, lines 185–188) in
Bora Ulu, Mirjam Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of
Genuine Multipartite Nonlocality* (`arXiv:2609.07380v1`):

Each party `i : Fin K` chooses a causal box-query order (`PartyWiring.firstThenSecond`: query box 1
first, then feed its outcome into box 2; `PartyWiring.secondThenFirst`: query box 2 first, then
feed its outcome into box 1) together with local deterministic input/output maps. We prove
bilinearity of `OrderedWiring.apply` and preservation of `IsBehaviour`, `IsNonSignalling` (`𝒩𝒮_K`),
and `IsLocal` (`ℒ_K`). Concrete multi-copy wirings (`tripartiteXorWiring`, `multiCopyAndWiring`,
and `tensorPower`) and parallel quantum wiring preservation live in
`Papers.arxiv_2609_07380.MultiCopyWirings`.

## Main declarations

- `Papers.arxiv_2609_07380.PartyWiring`, `Papers.arxiv_2609_07380.OrderedWiring`,
  `Papers.arxiv_2609_07380.OrderedWiring.apply`,
  `Papers.arxiv_2609_07380.OrderedWiring.apply_linear_left`,
  `Papers.arxiv_2609_07380.OrderedWiring.apply_linear_right`,
  `Papers.arxiv_2609_07380.OrderedWiring.isBehaviour`,
  `Papers.arxiv_2609_07380.OrderedWiring.isNonSignalling`,
  `Papers.arxiv_2609_07380.OrderedWiring.isLocal`.

## Source correspondence

- `paper__.tex`, Section 2.2 (lines 185–188).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07380

/-! ### 1. General 2-box deterministic ordered wirings (`PartyWiring`, `OrderedWiring`) -/

section OrderedWiring

/-- Local deterministic 2-box causal wiring at a single party (`Section 2.2`):
- `firstThenSecond x₁ x₂ aOut` queries box 1 first on `x₁ x`, feeds its outcome `a₁` into box 2
  via `x₂ x a₁`, and outputs `aOut x a₁ a₂`;
- `secondThenFirst x₂ x₁ aOut` queries box 2 first on `x₂ x`, feeds its outcome `a₂` into box 1
  via `x₁ x a₂`, and outputs `aOut x a₂ a₁`. -/
inductive PartyWiring (X₁ A₁ X₂ A₂ X A : Type*) where
  | firstThenSecond (x₁ : X → X₁) (x₂ : X → A₁ → X₂) (aOut : X → A₁ → A₂ → A)
  | secondThenFirst (x₂ : X → X₂) (x₁ : X → A₂ → X₁) (aOut : X → A₂ → A₁ → A)

/-- Input supplied to box 1 at a single party under `PartyWiring`. -/
def PartyWiring.box1Input {X₁ A₁ X₂ A₂ X A : Type*}
    (w : PartyWiring X₁ A₁ X₂ A₂ X A) (x : X) (a₂ : A₂) : X₁ :=
  match w with
  | .firstThenSecond x₁ _ _ => x₁ x
  | .secondThenFirst _ x₁ _ => x₁ x a₂

/-- Input supplied to box 2 at a single party under `PartyWiring`. -/
def PartyWiring.box2Input {X₁ A₁ X₂ A₂ X A : Type*}
    (w : PartyWiring X₁ A₁ X₂ A₂ X A) (x : X) (a₁ : A₁) : X₂ :=
  match w with
  | .firstThenSecond _ x₂ _ => x₂ x a₁
  | .secondThenFirst x₂ _ _ => x₂ x

/-- Final output produced at a single party under `PartyWiring`. -/
def PartyWiring.finalOutput {X₁ A₁ X₂ A₂ X A : Type*}
    (w : PartyWiring X₁ A₁ X₂ A₂ X A) (x : X) (a₁ : A₁) (a₂ : A₂) : A :=
  match w with
  | .firstThenSecond _ _ out => out x a₁ a₂
  | .secondThenFirst _ _ out => out x a₂ a₁

/-- Induced single-party deterministic response when box 1 responds via `f₁` and box 2 via `f₂`. -/
def PartyWiring.detResponse {X₁ A₁ X₂ A₂ X A : Type*}
    (w : PartyWiring X₁ A₁ X₂ A₂ X A) (f₁ : X₁ → A₁) (f₂ : X₂ → A₂) (x : X) : A :=
  match w with
  | .firstThenSecond x₁ x₂ out =>
    let a₁ := f₁ (x₁ x)
    out x a₁ (f₂ (x₂ x a₁))
  | .secondThenFirst x₂ x₁ out =>
    let a₂ := f₂ (x₂ x)
    out x a₂ (f₁ (x₁ x a₂))

@[simp] theorem PartyWiring.box1Input_firstThenSecond {X₁ A₁ X₂ A₂ X A : Type*}
    (x₁ : X → X₁) (x₂ : X → A₁ → X₂) (out : X → A₁ → A₂ → A) (x : X) (a₂ : A₂) :
    (PartyWiring.firstThenSecond x₁ x₂ out).box1Input x a₂ = x₁ x := by rfl

@[simp] theorem PartyWiring.box1Input_secondThenFirst {X₁ A₁ X₂ A₂ X A : Type*}
    (x₂ : X → X₂) (x₁ : X → A₂ → X₁) (out : X → A₂ → A₁ → A) (x : X) (a₂ : A₂) :
    (PartyWiring.secondThenFirst x₂ x₁ out).box1Input x a₂ = x₁ x a₂ := by rfl

@[simp] theorem PartyWiring.box2Input_firstThenSecond {X₁ A₁ X₂ A₂ X A : Type*}
    (x₁ : X → X₁) (x₂ : X → A₁ → X₂) (out : X → A₁ → A₂ → A) (x : X) (a₁ : A₁) :
    (PartyWiring.firstThenSecond x₁ x₂ out).box2Input x a₁ = x₂ x a₁ := by rfl

@[simp] theorem PartyWiring.box2Input_secondThenFirst {X₁ A₁ X₂ A₂ X A : Type*}
    (x₂ : X → X₂) (x₁ : X → A₂ → X₁) (out : X → A₂ → A₁ → A) (x : X) (a₁ : A₁) :
    (PartyWiring.secondThenFirst x₂ x₁ out).box2Input x a₁ = x₂ x := by rfl

@[simp] theorem PartyWiring.finalOutput_firstThenSecond {X₁ A₁ X₂ A₂ X A : Type*}
    (x₁ : X → X₁) (x₂ : X → A₁ → X₂) (out : X → A₁ → A₂ → A) (x : X) (a₁ : A₁) (a₂ : A₂) :
    (PartyWiring.firstThenSecond x₁ x₂ out).finalOutput x a₁ a₂ = out x a₁ a₂ := by rfl

@[simp] theorem PartyWiring.finalOutput_secondThenFirst {X₁ A₁ X₂ A₂ X A : Type*}
    (x₂ : X → X₂) (x₁ : X → A₂ → X₁) (out : X → A₂ → A₁ → A) (x : X) (a₁ : A₁) (a₂ : A₂) :
    (PartyWiring.secondThenFirst x₂ x₁ out).finalOutput x a₁ a₂ = out x a₂ a₁ := by rfl

/-- A `K`-partite deterministic 2-box ordered wiring (`Section 2.2`), assigning a local causal
2-box wiring `party i` to each party `i : Fin K`. -/
structure OrderedWiring {K : ℕ} (X₁ A₁ X₂ A₂ X A : Fin K → Type*) where
  /-- Local causal 2-box wiring performed by party `i`. -/
  party : ∀ i : Fin K, PartyWiring (X₁ i) (A₁ i) (X₂ i) (A₂ i) (X i) (A i)

/-- Joint input supplied to box 1 given external input `x` and box 2 outcome `a₂`. -/
def OrderedWiring.box1Input {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) (x : ∀ i, X i) (a₂ : ∀ i, A₂ i) : ∀ i, X₁ i :=
  fun i ↦ (W.party i).box1Input (x i) (a₂ i)

@[simp] theorem OrderedWiring.box1Input_apply {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) (x : ∀ i, X i) (a₂ : ∀ i, A₂ i) (i : Fin K) :
    W.box1Input x a₂ i = (W.party i).box1Input (x i) (a₂ i) := by rfl

/-- Joint input supplied to box 2 given external input `x` and box 1 outcome `a₁`. -/
def OrderedWiring.box2Input {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) (x : ∀ i, X i) (a₁ : ∀ i, A₁ i) : ∀ i, X₂ i :=
  fun i ↦ (W.party i).box2Input (x i) (a₁ i)

@[simp] theorem OrderedWiring.box2Input_apply {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) (x : ∀ i, X i) (a₁ : ∀ i, A₁ i) (i : Fin K) :
    W.box2Input x a₁ i = (W.party i).box2Input (x i) (a₁ i) := by rfl

/-- Final joint output produced by `W` given external input `x` and internal outcomes `a₁, a₂`. -/
def OrderedWiring.finalOutput {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) (x : ∀ i, X i)
    (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i) : ∀ i, A i :=
  fun i ↦ (W.party i).finalOutput (x i) (a₁ i) (a₂ i)

@[simp] theorem OrderedWiring.finalOutput_apply {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) (x : ∀ i, X i)
    (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i) (i : Fin K) :
    W.finalOutput x a₁ a₂ i = (W.party i).finalOutput (x i) (a₁ i) (a₂ i) := by rfl

private lemma OrderedWiring.box1Input_congr {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) {x x' : ∀ i, X i} {a₂ a₂' : ∀ i, A₂ i} {i : Fin K}
    (hx : x i = x' i) (ha₂ : a₂ i = a₂' i) :
    W.box1Input x a₂ i = W.box1Input x' a₂' i := by
  simp [OrderedWiring.box1Input, hx, ha₂]

private lemma OrderedWiring.box2Input_congr {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) {x x' : ∀ i, X i} {a₁ a₁' : ∀ i, A₁ i} {i : Fin K}
    (hx : x i = x' i) (ha₁ : a₁ i = a₁' i) :
    W.box2Input x a₁ i = W.box2Input x' a₁' i := by
  simp [OrderedWiring.box2Input, hx, ha₁]

private lemma OrderedWiring.finalOutput_congr {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A) {x x' : ∀ i, X i}
    {a₁ a₁' : ∀ i, A₁ i} {a₂ a₂' : ∀ i, A₂ i} {i : Fin K}
    (hx : x i = x' i) (ha₁ : a₁ i = a₁' i) (ha₂ : a₂ i = a₂' i) :
    W.finalOutput x a₁ a₂ i = W.finalOutput x' a₁' a₂' i := by
  simp [OrderedWiring.finalOutput, hx, ha₁, ha₂]

/-- Application of a 2-box deterministic ordered wiring `W` to behaviours `P₁` and `P₂`. -/
def OrderedWiring.apply {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    (P₁ : Behaviour X₁ A₁) (P₂ : Behaviour X₂ A₂) : Behaviour X A :=
  fun a x ↦ ∑ a₁ : ∀ i, A₁ i, ∑ a₂ : ∀ i, A₂ i,
    if a = W.finalOutput x a₁ a₂ then
      P₁ a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁)
    else 0

/-- Definitional unfolding of `OrderedWiring.apply`. -/
theorem OrderedWiring.apply_def {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    (P₁ : Behaviour X₁ A₁) (P₂ : Behaviour X₂ A₂) (a : ∀ i, A i) (x : ∀ i, X i) :
    W.apply P₁ P₂ a x = ∑ a₁ : ∀ i, A₁ i, ∑ a₂ : ∀ i, A₂ i,
      if a = W.finalOutput x a₁ a₂ then
        P₁ a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁)
      else 0 := by rfl

/-- Left linearity of `OrderedWiring.apply` under finite linear combinations. -/
theorem OrderedWiring.apply_linear_left {K m : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    (q : Fin m → ℝ) (P₁ : Fin m → Behaviour X₁ A₁) (P₂ : Behaviour X₂ A₂) :
    W.apply (fun a x ↦ ∑ l, q l * P₁ l a x) P₂ =
      fun a x ↦ ∑ l, q l * W.apply (P₁ l) P₂ a x := by
  ext a x
  simp only [OrderedWiring.apply_def]
  have hswap1 : ∀ a₁ : ∀ i, A₁ i,
      (∑ a₂ : ∀ i, A₂ i, if a = W.finalOutput x a₁ a₂ then
        (∑ l, q l * P₁ l a₁ (W.box1Input x a₂)) * P₂ a₂ (W.box2Input x a₁) else 0) =
      ∑ l, q l * ∑ a₂ : ∀ i, A₂ i, if a = W.finalOutput x a₁ a₂ then
        P₁ l a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁) else 0 := by
    intro a₁
    have hterm : ∀ a₂ : ∀ i, A₂ i,
        (if a = W.finalOutput x a₁ a₂ then
          (∑ l, q l * P₁ l a₁ (W.box1Input x a₂)) * P₂ a₂ (W.box2Input x a₁) else 0) =
        ∑ l, q l * (if a = W.finalOutput x a₁ a₂ then
          P₁ l a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁) else 0) := by
      intro a₂
      by_cases h : a = W.finalOutput x a₁ a₂
      · simp only [h, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

/-- Right linearity of `OrderedWiring.apply` under finite linear combinations. -/
theorem OrderedWiring.apply_linear_right {K m : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    (P₁ : Behaviour X₁ A₁) (q : Fin m → ℝ) (P₂ : Fin m → Behaviour X₂ A₂) :
    W.apply P₁ (fun a x ↦ ∑ l, q l * P₂ l a x) =
      fun a x ↦ ∑ l, q l * W.apply P₁ (P₂ l) a x := by
  ext a x
  simp only [OrderedWiring.apply_def]
  have hswap1 : ∀ a₁ : ∀ i, A₁ i,
      (∑ a₂ : ∀ i, A₂ i, if a = W.finalOutput x a₁ a₂ then
        P₁ a₁ (W.box1Input x a₂) * (∑ l, q l * P₂ l a₂ (W.box2Input x a₁)) else 0) =
      ∑ l, q l * ∑ a₂ : ∀ i, A₂ i, if a = W.finalOutput x a₁ a₂ then
        P₁ a₁ (W.box1Input x a₂) * P₂ l a₂ (W.box2Input x a₁) else 0 := by
    intro a₁
    have hterm : ∀ a₂ : ∀ i, A₂ i,
        (if a = W.finalOutput x a₁ a₂ then
          P₁ a₁ (W.box1Input x a₂) * (∑ l, q l * P₂ l a₂ (W.box2Input x a₁)) else 0) =
        ∑ l, q l * (if a = W.finalOutput x a₁ a₂ then
          P₁ a₁ (W.box1Input x a₂) * P₂ l a₂ (W.box2Input x a₁) else 0) := by
      intro a₂
      by_cases h : a = W.finalOutput x a₁ a₂
      · simp only [h, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

private lemma marginalSum_orderedWiring_eq {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    (P₁ : Behaviour X₁ A₁) (P₂ : Behaviour X₂ A₂)
    (S : Finset (Fin K)) (a₀ : ∀ i, A i) (x : ∀ i, X i) :
    marginalSum S a₀ (W.apply P₁ P₂) x =
      ∑ a₁ : ∀ i, A₁ i, ∑ a₂ : ∀ i, A₂ i,
        if ∀ i ∉ S, W.finalOutput x a₁ a₂ i = a₀ i then
          P₁ a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁)
        else 0 := by
  simp only [marginalSum_def, OrderedWiring.apply_def]
  have hpush : ∀ a : ∀ i, A i,
      (if ∀ i ∉ S, a i = a₀ i then
        ∑ a₁ : ∀ i, A₁ i, ∑ a₂ : ∀ i, A₂ i,
          if a = W.finalOutput x a₁ a₂ then
            P₁ a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁)
          else 0
      else 0) =
      ∑ a₁ : ∀ i, A₁ i, ∑ a₂ : ∀ i, A₂ i,
        if a = W.finalOutput x a₁ a₂ then
          if ∀ i ∉ S, W.finalOutput x a₁ a₂ i = a₀ i then
            P₁ a₁ (W.box1Input x a₂) * P₂ a₂ (W.box2Input x a₁)
          else 0
        else 0 := by
    intro a
    split_ifs with ha
    · refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
      split_ifs with heq hS
      · rfl
      · exact absurd (fun i hi ↦ heq ▸ ha i hi) hS
      · rfl
    · symm
      refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
      split_ifs with heq hS
      · exact absurd (fun i hi ↦ heq.symm ▸ hS i hi) ha
      · rfl
      · rfl
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [Finset.sum_ite_eq']
  simp

private lemma marginalSum_insert_eq {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : Finset (Fin K)) {j : Fin K} (hj : j ∉ U)
    (a₀ : ∀ i, A i) (P : Behaviour X A) (y : ∀ i, X i) :
    marginalSum (insert j U) a₀ P y =
      ∑ b : A j, marginalSum U (Function.update a₀ j b) P y := by
  simp only [marginalSum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hiff : ∀ b : A j,
      (∀ i ∉ U, a i = Function.update a₀ j b i) ↔
      (∀ i ∉ insert j U, a i = a₀ i) ∧ b = a j := by
    intro b
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
        have hiU : i ∉ U := fun hU ↦ hi (Finset.mem_insert_of_mem hU)
        simpa [Function.update, hij] using h i hiU
      · simpa [Function.update] using (h j hj).symm
    · rintro ⟨h, rfl⟩ i hiU
      by_cases hij : i = j
      · subst hij; simp
      · have hiIns : i ∉ insert j U := fun hm ↦ (Finset.mem_insert.mp hm).elim hij hiU
        simp [Function.update, hij, h i hiIns]
  symm
  trans (∑ b : A j, if b = a j then
      (if ∀ i ∉ insert j U, a i = a₀ i then P a y else 0) else 0)
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb := hiff b
    split_ifs <;> tauto
  · rw [Finset.sum_ite_eq']
    simp

private lemma orderedWiring_joint_marginal {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, DecidableEq (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A₂ i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    {P₁ : Behaviour X₁ A₁} {P₂ : Behaviour X₂ A₂}
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂)
    (U : Finset (Fin K)) (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i) (x : ∀ i, X i) :
    (∑ a₁' : ∀ i, A₁ i, ∑ a₂' : ∀ i, A₂ i,
      if (∀ i ∉ U, a₁' i = a₁ i) ∧ (∀ i ∉ U, a₂' i = a₂ i) then
        P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
      else 0) =
    marginalSum U a₁ P₁ (W.box1Input x a₂) * marginalSum U a₂ P₂ (W.box2Input x a₁) := by
  induction U using Finset.induction_on generalizing a₁ a₂ with
  | empty =>
    have h1 : ∀ a₁' : ∀ i, A₁ i, (∀ i ∉ (∅ : Finset (Fin K)), a₁' i = a₁ i) ↔ a₁' = a₁ :=
      fun a₁' ↦ ⟨fun h ↦ funext fun i ↦ h i (Finset.notMem_empty i),
        fun h i _ ↦ congrFun h i⟩
    have h2 : ∀ a₂' : ∀ i, A₂ i, (∀ i ∉ (∅ : Finset (Fin K)), a₂' i = a₂ i) ↔ a₂' = a₂ :=
      fun a₂' ↦ ⟨fun h ↦ funext fun i ↦ h i (Finset.notMem_empty i),
        fun h i _ ↦ congrFun h i⟩
    have hsum1 : marginalSum ∅ a₁ P₁ (W.box1Input x a₂) = P₁ a₁ (W.box1Input x a₂) := by
      rw [marginalSum_def]
      trans (∑ b : ∀ i, A₁ i, if b = a₁ then P₁ b (W.box1Input x a₂) else 0)
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb := h1 b
        split_ifs <;> tauto
      · simp
    have hsum2 : marginalSum ∅ a₂ P₂ (W.box2Input x a₁) = P₂ a₂ (W.box2Input x a₁) := by
      rw [marginalSum_def]
      trans (∑ b : ∀ i, A₂ i, if b = a₂ then P₂ b (W.box2Input x a₁) else 0)
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb := h2 b
        split_ifs <;> tauto
      · simp
    rw [hsum1, hsum2]
    trans (∑ a₁' : ∀ i, A₁ i, if a₁' = a₁ then
        (∑ a₂' : ∀ i, A₂ i, if a₂' = a₂ then
          P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁') else 0) else 0)
    · refine Finset.sum_congr rfl fun a₁' _ ↦ ?_
      have hb1 := h1 a₁'
      by_cases ha₁ : a₁' = a₁
      · simp only [ha₁, ↓reduceIte]
        refine Finset.sum_congr rfl fun a₂' _ ↦ ?_
        have hb2 := h2 a₂'
        split_ifs <;> tauto
      · simp only [ha₁, ↓reduceIte]
        refine Finset.sum_eq_zero fun a₂' _ ↦ ?_
        split_ifs <;> tauto
    · simp
  | @insert j U hj ih =>
    have hsplit : ∀ (a₁' : ∀ i, A₁ i) (a₂' : ∀ i, A₂ i),
        (if (∀ i ∉ insert j U, a₁' i = a₁ i) ∧ (∀ i ∉ insert j U, a₂' i = a₂ i) then
          P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
        else 0) =
        ∑ b₁ : A₁ j, ∑ b₂ : A₂ j,
          if (∀ i ∉ U, a₁' i = Function.update a₁ j b₁ i) ∧
              (∀ i ∉ U, a₂' i = Function.update a₂ j b₂ i) then
            P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
          else 0 := by
      intro a₁' a₂'
      have hiff : ∀ (b₁ : A₁ j) (b₂ : A₂ j),
          ((∀ i ∉ U, a₁' i = Function.update a₁ j b₁ i) ∧
            (∀ i ∉ U, a₂' i = Function.update a₂ j b₂ i)) ↔
          ((∀ i ∉ insert j U, a₁' i = a₁ i) ∧ (∀ i ∉ insert j U, a₂' i = a₂ i)) ∧
            b₁ = a₁' j ∧ b₂ = a₂' j := by
        intro b₁ b₂
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
          · have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
            simpa [Function.update, hij] using h1 i fun hU ↦ hi (Finset.mem_insert_of_mem hU)
          · have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
            simpa [Function.update, hij] using h2 i fun hU ↦ hi (Finset.mem_insert_of_mem hU)
          · simpa [Function.update] using (h1 j hj).symm
          · simpa [Function.update] using (h2 j hj).symm
        · rintro ⟨⟨h1, h2⟩, rfl, rfl⟩
          refine ⟨fun i hiU ↦ ?_, fun i hiU ↦ ?_⟩
          · by_cases hij : i = j
            · subst hij; simp
            · have hiIns : i ∉ insert j U := fun hm ↦ (Finset.mem_insert.mp hm).elim hij hiU
              simp [Function.update, hij, h1 i hiIns]
          · by_cases hij : i = j
            · subst hij; simp
            · have hiIns : i ∉ insert j U := fun hm ↦ (Finset.mem_insert.mp hm).elim hij hiU
              simp [Function.update, hij, h2 i hiIns]
      symm
      trans (∑ b₁ : A₁ j, if b₁ = a₁' j then
          ∑ b₂ : A₂ j, if b₂ = a₂' j then
            (if (∀ i ∉ insert j U, a₁' i = a₁ i) ∧ (∀ i ∉ insert j U, a₂' i = a₂ i) then
              P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁') else 0) else 0 else 0)
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        by_cases hb₁ : b₁ = a₁' j
        · simp only [hb₁, ↓reduceIte]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          have hbb := hiff (a₁' j) b₂
          split_ifs <;> tauto
        · simp only [hb₁, ↓reduceIte]
          refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
          have hbb := hiff b₁ b₂
          split_ifs <;> tauto
      · simp
    simp_rw [hsplit]
    have hcomm : (∑ a₁' : ∀ i, A₁ i, ∑ a₂' : ∀ i, A₂ i, ∑ b₁ : A₁ j, ∑ b₂ : A₂ j,
        if (∀ i ∉ U, a₁' i = Function.update a₁ j b₁ i) ∧
            (∀ i ∉ U, a₂' i = Function.update a₂ j b₂ i) then
          P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
        else 0) =
        ∑ b₁ : A₁ j, ∑ b₂ : A₂ j, ∑ a₁' : ∀ i, A₁ i, ∑ a₂' : ∀ i, A₂ i,
          if (∀ i ∉ U, a₁' i = Function.update a₁ j b₁ i) ∧
              (∀ i ∉ U, a₂' i = Function.update a₂ j b₂ i) then
            P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
          else 0 := by
      trans (∑ a₁' : ∀ i, A₁ i, ∑ b₁ : A₁ j, ∑ b₂ : A₂ j, ∑ a₂' : ∀ i, A₂ i,
          if (∀ i ∉ U, a₁' i = Function.update a₁ j b₁ i) ∧
              (∀ i ∉ U, a₂' i = Function.update a₂ j b₂ i) then
            P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
          else 0)
      · refine Finset.sum_congr rfl fun a₁' _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]
    rw [hcomm]
    simp_rw [ih]
    cases hw : W.party j with
    | firstThenSecond x₁ x₂ out =>
      have hin1 : ∀ b₂ : A₂ j, W.box1Input x (Function.update a₂ j b₂) = W.box1Input x a₂ := by
        intro b₂; ext i
        by_cases hij : i = j
        · subst hij; simp [OrderedWiring.box1Input, hw, PartyWiring.box1Input]
        · simp [OrderedWiring.box1Input, Function.update, hij]
      simp_rw [hin1, ← Finset.mul_sum, ← marginalSum_insert_eq U hj]
      have hin2 : ∀ b₁ : A₁ j,
          marginalSum (insert j U) a₂ P₂ (W.box2Input x (Function.update a₁ j b₁)) =
          marginalSum (insert j U) a₂ P₂ (W.box2Input x a₁) := by
        intro b₁
        refine hP₂.marginal_eq (insert j U) a₂ fun i hi ↦ ?_
        have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
        exact W.box2Input_congr rfl (by simp [Function.update, hij])
      simp_rw [hin2, ← Finset.sum_mul, ← marginalSum_insert_eq U hj]
    | secondThenFirst x₂ x₁ out =>
      rw [Finset.sum_comm]
      have hin2 : ∀ b₁ : A₁ j, W.box2Input x (Function.update a₁ j b₁) = W.box2Input x a₁ := by
        intro b₁; ext i
        by_cases hij : i = j
        · subst hij; simp [OrderedWiring.box2Input, hw, PartyWiring.box2Input]
        · simp [OrderedWiring.box2Input, Function.update, hij]
      simp_rw [hin2, ← Finset.sum_mul, ← marginalSum_insert_eq U hj]
      have hin1 : ∀ b₂ : A₂ j,
          marginalSum (insert j U) a₁ P₁ (W.box1Input x (Function.update a₂ j b₂)) =
          marginalSum (insert j U) a₁ P₁ (W.box1Input x a₂) := by
        intro b₂
        refine hP₁.marginal_eq (insert j U) a₁ fun i hi ↦ ?_
        have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
        exact W.box1Input_congr rfl (by simp [Function.update, hij])
      simp_rw [hin1, ← Finset.mul_sum, ← marginalSum_insert_eq U hj]

private noncomputable def extendOutside {K : ℕ} {A : Fin K → Type*} [∀ i, Nonempty (A i)]
    (S : Finset (Fin K)) (b : ∀ i : {i // i ∉ S}, A i.1) (j : Fin K) : A j :=
  if hj : j ∉ S then b ⟨j, hj⟩ else Classical.choice inferInstance

private lemma orderedWiring_marginal_factor {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, DecidableEq (A₁ i)] [∀ i, Nonempty (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A₂ i)] [∀ i, Nonempty (A₂ i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    {P₁ : Behaviour X₁ A₁} {P₂ : Behaviour X₂ A₂}
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂)
    (S : Finset (Fin K)) (a₀ : ∀ i, A i) (x : ∀ i, X i) :
    marginalSum S a₀ (W.apply P₁ P₂) x =
      ∑ b₁ : ∀ i : {i // i ∉ S}, A₁ i.1,
        ∑ b₂ : ∀ i : {i // i ∉ S}, A₂ i.1,
          if ∀ i : {i // i ∉ S}, W.finalOutput x
              (extendOutside S b₁) (extendOutside S b₂) i.1 = a₀ i.1 then
            marginalSum S (extendOutside S b₁) P₁ (W.box1Input x (extendOutside S b₂)) *
            marginalSum S (extendOutside S b₂) P₂ (W.box2Input x (extendOutside S b₁))
          else 0 := by
  classical
  rw [marginalSum_orderedWiring_eq]
  have hpart : ∀ (a₁' : ∀ i, A₁ i) (a₂' : ∀ i, A₂ i),
      (if ∀ i ∉ S, W.finalOutput x a₁' a₂' i = a₀ i then
        P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
      else 0) =
      ∑ b₁ : ∀ i : {i // i ∉ S}, A₁ i.1,
        ∑ b₂ : ∀ i : {i // i ∉ S}, A₂ i.1,
          if ∀ i : {i // i ∉ S}, W.finalOutput x
              (extendOutside S b₁) (extendOutside S b₂) i.1 = a₀ i.1 then
            if (∀ i ∉ S, a₁' i = extendOutside S b₁ i) ∧
                (∀ i ∉ S, a₂' i = extendOutside S b₂ i) then
              P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
            else 0
          else 0 := by
    intro a₁' a₂'
    let b₁₀ : ∀ i : {i // i ∉ S}, A₁ i.1 := fun i ↦ a₁' i.1
    let b₂₀ : ∀ i : {i // i ∉ S}, A₂ i.1 := fun i ↦ a₂' i.1
    have hiff₁ : ∀ b₁ : ∀ i : {i // i ∉ S}, A₁ i.1,
        (∀ i ∉ S, a₁' i = extendOutside S b₁ i) ↔ b₁ = b₁₀ := by
      intro b₁
      constructor
      · intro h; ext i; simpa [extendOutside, i.2, b₁₀] using (h i.1 i.2).symm
      · rintro rfl i hiS; simp [extendOutside, hiS, b₁₀]
    have hiff₂ : ∀ b₂ : ∀ i : {i // i ∉ S}, A₂ i.1,
        (∀ i ∉ S, a₂' i = extendOutside S b₂ i) ↔ b₂ = b₂₀ := by
      intro b₂
      constructor
      · intro h; ext i; simpa [extendOutside, i.2, b₂₀] using (h i.1 i.2).symm
      · rintro rfl i hiS; simp [extendOutside, hiS, b₂₀]
    symm
    trans (∑ b₁ : ∀ i : {i // i ∉ S}, A₁ i.1, if b₁ = b₁₀ then
        ∑ b₂ : ∀ i : {i // i ∉ S}, A₂ i.1, if b₂ = b₂₀ then
          (if ∀ i ∉ S, W.finalOutput x a₁' a₂' i = a₀ i then
            P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁') else 0) else 0 else 0)
    · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      by_cases hb₁ : b₁ = b₁₀
      · simp only [hb₁, ↓reduceIte]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        by_cases hb₂ : b₂ = b₂₀
        · simp only [hb₂, ↓reduceIte]
          have hout : (∀ i : {i // i ∉ S}, W.finalOutput x
              (extendOutside S b₁₀) (extendOutside S b₂₀) i.1 = a₀ i.1) ↔
              (∀ i ∉ S, W.finalOutput x a₁' a₂' i = a₀ i) := by
            constructor
            · intro h i hiS
              have h1 : a₁' i = extendOutside S b₁₀ i := by simp [extendOutside, hiS, b₁₀]
              have h2 : a₂' i = extendOutside S b₂₀ i := by simp [extendOutside, hiS, b₂₀]
              rw [W.finalOutput_congr rfl h1 h2]
              exact h ⟨i, hiS⟩
            · intro h i
              have h1 : extendOutside S b₁₀ i.1 = a₁' i.1 := by simp [extendOutside, i.2, b₁₀]
              have h2 : extendOutside S b₂₀ i.1 = a₂' i.1 := by simp [extendOutside, i.2, b₂₀]
              rw [W.finalOutput_congr rfl h1 h2]
              exact h i.1 i.2
          have hboth : (∀ i ∉ S, a₁' i = extendOutside S b₁₀ i) ∧
              (∀ i ∉ S, a₂' i = extendOutside S b₂₀ i) :=
            ⟨(hiff₁ b₁₀).mpr rfl, (hiff₂ b₂₀).mpr rfl⟩
          split_ifs <;> tauto
        · simp only [hb₂, ↓reduceIte]
          have h2 := hiff₂ b₂
          split_ifs <;> tauto
      · simp only [hb₁, ↓reduceIte]
        refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
        have h1 := hiff₁ b₁
        split_ifs <;> tauto
    · simp
  simp_rw [hpart]
  trans (∑ b₁ : ∀ i : {i // i ∉ S}, A₁ i.1, ∑ b₂ : ∀ i : {i // i ∉ S}, A₂ i.1,
      ∑ a₁' : ∀ i, A₁ i, ∑ a₂' : ∀ i, A₂ i,
        if ∀ i : {i // i ∉ S}, W.finalOutput x
            (extendOutside S b₁) (extendOutside S b₂) i.1 = a₀ i.1 then
          if (∀ i ∉ S, a₁' i = extendOutside S b₁ i) ∧
              (∀ i ∉ S, a₂' i = extendOutside S b₂ i) then
            P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
          else 0
        else 0)
  · trans (∑ a₁' : ∀ i, A₁ i, ∑ b₁ : ∀ i : {i // i ∉ S}, A₁ i.1,
        ∑ b₂ : ∀ i : {i // i ∉ S}, A₂ i.1, ∑ a₂' : ∀ i, A₂ i,
          if ∀ i : {i // i ∉ S}, W.finalOutput x
              (extendOutside S b₁) (extendOutside S b₂) i.1 = a₀ i.1 then
            if (∀ i ∉ S, a₁' i = extendOutside S b₁ i) ∧
                (∀ i ∉ S, a₂' i = extendOutside S b₂ i) then
              P₁ a₁' (W.box1Input x a₂') * P₂ a₂' (W.box2Input x a₁')
            else 0
          else 0)
    · refine Finset.sum_congr rfl fun a₁' _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    split_ifs with hc
    · exact orderedWiring_joint_marginal W hP₁ hP₂ S (extendOutside S b₁) (extendOutside S b₂) x
    · simp

/-- A 2-box deterministic ordered wiring preserves the non-signalling property `𝒩𝒮_K`. -/
theorem OrderedWiring.isNonSignalling {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, DecidableEq (A₁ i)] [∀ i, Nonempty (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A₂ i)] [∀ i, Nonempty (A₂ i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    {P₁ : Behaviour X₁ A₁} {P₂ : Behaviour X₂ A₂}
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    IsNonSignalling (W.apply P₁ P₂) := by
  classical
  rw [isNonSignalling_iff]
  refine ⟨(isBehaviour_iff _).mpr ⟨fun a x ↦ ?_, fun x ↦ ?_⟩, fun S a₀ x x' hx ↦ ?_⟩
  · refine Finset.sum_nonneg fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hP₁.isBehaviour.nonneg _ _) (hP₂.isBehaviour.nonneg _ _)
    · exact le_rfl
  · let a₁₀ : ∀ i, A₁ i := fun _ ↦ Classical.choice inferInstance
    let a₂₀ : ∀ i, A₂ i := fun _ ↦ Classical.choice inferInstance
    let a₀ : ∀ i, A i := W.finalOutput x a₁₀ a₂₀
    have hmarg_univ : marginalSum Finset.univ a₀ (W.apply P₁ P₂) x =
        ∑ a : ∀ i, A i, W.apply P₁ P₂ a x := by
      simp [marginalSum_def]
    rw [← hmarg_univ, orderedWiring_marginal_factor W hP₁ hP₂]
    have hsub_empty : IsEmpty {i : Fin K // i ∉ (Finset.univ : Finset (Fin K))} :=
      ⟨fun ⟨i, hi⟩ ↦ hi (Finset.mem_univ i)⟩
    simp [marginalSum_def, hP₁.isBehaviour.sum_eq_one, hP₂.isBehaviour.sum_eq_one]
  · rw [orderedWiring_marginal_factor W hP₁ hP₂ S a₀ x,
      orderedWiring_marginal_factor W hP₁ hP₂ S a₀ x']
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hcond_eq :
        (∀ i : {i // i ∉ S}, W.finalOutput x
            (extendOutside S b₁) (extendOutside S b₂) i.1 = a₀ i.1) ↔
        (∀ i : {i // i ∉ S}, W.finalOutput x'
            (extendOutside S b₁) (extendOutside S b₂) i.1 = a₀ i.1) := by
      refine forall_congr' fun i ↦ ?_
      rw [W.finalOutput_congr (hx i.1 i.2) rfl rfl]
    split_ifs with hc hc' hc'
    · congr 1
      · exact hP₁.marginal_eq S _ fun i hiS ↦ W.box1Input_congr (hx i hiS) rfl
      · exact hP₂.marginal_eq S _ fun i hiS ↦ W.box2Input_congr (hx i hiS) rfl
    · exact absurd (hcond_eq.mp hc) hc'
    · exact absurd (hcond_eq.mpr hc') hc
    · rfl

/-- A 2-box deterministic ordered wiring preserves valid conditional probability distributions
whenever the input boxes are non-signalling. -/
theorem OrderedWiring.isBehaviour {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, DecidableEq (A₁ i)] [∀ i, Nonempty (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A₂ i)] [∀ i, Nonempty (A₂ i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    {P₁ : Behaviour X₁ A₁} {P₂ : Behaviour X₂ A₂}
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    IsBehaviour (W.apply P₁ P₂) :=
  (W.isNonSignalling hP₁ hP₂).isBehaviour

/-- Applying a deterministic ordered wiring to two local deterministic behaviours yields the local
deterministic behaviour induced by `PartyWiring.detResponse`. -/
theorem OrderedWiring.apply_detBehaviour {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, DecidableEq (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A₂ i)]
    [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    (f₁ : ∀ i, X₁ i → A₁ i) (f₂ : ∀ i, X₂ i → A₂ i) :
    W.apply (detBehaviour f₁) (detBehaviour f₂) =
      detBehaviour (fun i ↦ (W.party i).detResponse (f₁ i) (f₂ i)) := by
  ext a x
  simp only [OrderedWiring.apply_def, detBehaviour_def]
  let a₁Star : ∀ i, A₁ i := fun i ↦
    match W.party i with
    | .firstThenSecond x₁ _ _ => f₁ i (x₁ (x i))
    | .secondThenFirst x₂ x₁ _ => f₁ i (x₁ (x i) (f₂ i (x₂ (x i))))
  let a₂Star : ∀ i, A₂ i := fun i ↦
    match W.party i with
    | .firstThenSecond x₁ x₂ _ => f₂ i (x₂ (x i) (f₁ i (x₁ (x i))))
    | .secondThenFirst x₂ _ _ => f₂ i (x₂ (x i))
  have hpair : ∀ (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i),
      ((a₁ = fun i ↦ f₁ i (W.box1Input x a₂ i)) ∧
        (a₂ = fun i ↦ f₂ i (W.box2Input x a₁ i))) ↔
      a₁ = a₁Star ∧ a₂ = a₂Star := by
    intro a₁ a₂
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have h1i := congrFun h1 i
        have h2i := congrFun h2 i
        dsimp only [OrderedWiring.box1Input, OrderedWiring.box2Input, a₁Star] at h1i h2i ⊢
        cases hw : W.party i with
        | firstThenSecond x₁ x₂ out =>
          simp only [hw, PartyWiring.box1Input] at h1i ⊢
          exact h1i
        | secondThenFirst x₂ x₁ out =>
          simp only [hw, PartyWiring.box1Input, PartyWiring.box2Input] at h1i h2i ⊢
          rw [h2i] at h1i
          exact h1i
      · have h1i := congrFun h1 i
        have h2i := congrFun h2 i
        dsimp only [OrderedWiring.box1Input, OrderedWiring.box2Input, a₂Star] at h1i h2i ⊢
        cases hw : W.party i with
        | firstThenSecond x₁ x₂ out =>
          simp only [hw, PartyWiring.box1Input, PartyWiring.box2Input] at h1i h2i ⊢
          rw [h1i] at h2i
          exact h2i
        | secondThenFirst x₂ x₁ out =>
          simp only [hw, PartyWiring.box2Input] at h2i ⊢
          exact h2i
    · rintro ⟨rfl, rfl⟩
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
        (dsimp only [OrderedWiring.box1Input, OrderedWiring.box2Input, a₁Star, a₂Star];
         cases W.party i <;> rfl)
  have houtStar : W.finalOutput x a₁Star a₂Star =
      fun i ↦ (W.party i).detResponse (f₁ i) (f₂ i) (x i) := by
    ext i
    dsimp only [OrderedWiring.finalOutput, PartyWiring.detResponse, a₁Star, a₂Star]
    cases W.party i <;> rfl
  have hterm : ∀ (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i),
      (if a = W.finalOutput x a₁ a₂ then
        (if a₁ = fun i ↦ f₁ i (W.box1Input x a₂ i) then (1 : ℝ) else 0) *
        (if a₂ = fun i ↦ f₂ i (W.box2Input x a₁ i) then 1 else 0)
      else 0) =
      if a₁ = a₁Star then
        if a₂ = a₂Star then
          if a = fun i ↦ (W.party i).detResponse (f₁ i) (f₂ i) (x i) then (1 : ℝ) else 0
        else 0
      else 0 := by
    intro a₁ a₂
    by_cases h1 : a₁ = a₁Star
    · subst h1
      by_cases h2 : a₂ = a₂Star
      · subst h2
        have hp := (hpair a₁Star a₂Star).mpr ⟨rfl, rfl⟩
        rw [houtStar]
        simp only [↓reduceIte]
        split_ifs with ha h1' h2'
        · ring
        · exact absurd hp.2 h2'
        · exact absurd hp.1 h1'
        · exact absurd hp.1 h1'
        · rfl
      · have hnp : ¬ ((a₁Star = fun i ↦ f₁ i (W.box1Input x a₂ i)) ∧
            (a₂ = fun i ↦ f₂ i (W.box2Input x a₁Star i))) :=
          fun h ↦ h2 ((hpair a₁Star a₂).mp h).2
        simp only [↓reduceIte, h2]
        split_ifs with ha h1' h2'
        · exact absurd ⟨h1', h2'⟩ hnp
        all_goals ring
    · have hnp : ¬ ((a₁ = fun i ↦ f₁ i (W.box1Input x a₂ i)) ∧
          (a₂ = fun i ↦ f₂ i (W.box2Input x a₁ i))) :=
        fun h ↦ h1 ((hpair a₁ a₂).mp h).1
      simp only [h1, ↓reduceIte]
      split_ifs with ha h1' h2'
      · exact absurd ⟨h1', h2'⟩ hnp
      all_goals ring
  simp_rw [hterm]
  simp

/-- A 2-box deterministic ordered wiring preserves local behaviours `ℒ_K`. -/
theorem OrderedWiring.isLocal {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, DecidableEq (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, DecidableEq (A₂ i)]
    [∀ i, DecidableEq (A i)]
    (W : OrderedWiring X₁ A₁ X₂ A₂ X A)
    {P₁ : Behaviour X₁ A₁} {P₂ : Behaviour X₂ A₂}
    (hP₁ : IsLocal P₁) (hP₂ : IsLocal P₂) :
    IsLocal (W.apply P₁ P₂) := by
  obtain ⟨m₁, q₁, f₁, hq₁, hsum₁, rfl⟩ := (isLocal_iff P₁).mp hP₁
  obtain ⟨m₂, q₂, f₂, hq₂, hsum₂, rfl⟩ := (isLocal_iff P₂).mp hP₂
  rw [W.apply_linear_left]
  refine isLocal_convexComb q₁ _ hq₁ hsum₁ fun l₁ ↦ ?_
  rw [W.apply_linear_right]
  refine isLocal_convexComb q₂ _ hq₂ hsum₂ fun l₂ ↦ ?_
  rw [W.apply_detBehaviour]
  exact isLocal_detBehaviour _

end OrderedWiring

end Papers.arxiv_2609_07380
