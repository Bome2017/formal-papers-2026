module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2609_29119.PackedDFT
public import Papers.arxiv_2609_29119.RadixLayouts
import Mathlib.Tactic

/-!
# Layered Block-Linear Circuits and Real Matrix Embeddings

This module formalizes the genuine layered block-linear circuit model (`MonomialWiring`,
`BlockLayer`, `LayeredCircuit`) and exact `2m × 2n` real matrix embeddings of complex-linear and
conjugate-linear maps from Section 3.1 of Franchino, Moliner, and Välimäki (arXiv:2609.29119v1)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.MonomialWiring`: non-duplicating between-layer wiring permitting
  reordering, sign negation, and zero insertion.
* `Papers.arxiv_2609_29119.BlockLayer`, `Papers.arxiv_2609_29119.LayeredCircuit`: independent
  real block-linear layers and sequential layered circuits with exact `depth`, real block `width`,
  composition, depth padding, direct sums, parallel replication, and list direct sums.
* `Papers.arxiv_2609_29119.complexToRealMatrix`,
  `Papers.arxiv_2609_29119.conjLinearToRealMatrix`: exact `2m × 2n` real matrix embeddings of
  complex-linear and conjugate-linear maps with respect to `packSignal` and `unpackSignal`.

## Source correspondence

* Section 3.1 (lines 353–365) ↔ `MonomialWiring`, `BlockLayer`, `LayeredCircuit`,
  `complexToRealMatrix`, `conjLinearToRealMatrix`, `packSignal_conjLinearToRealMatrix_mulVec`,
  `packSignal_complexToRealMatrix_mulVec`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Index Equivalences and Signed Option Helpers -/

/-- The mixed-radix product bound `a * L + b < m * L` for `a : Fin m` and `b : Fin L`. -/
theorem cooleyTukey_index_lt {m L : ℕ} (a : Fin m) (b : Fin L) :
    a.val * L + b.val < m * L := by
  have h1 : (a.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L a.isLt
  have h2 : a.val * L + b.val < a.val * L + L := Nat.add_lt_add_left b.isLt (a.val * L)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact lt_of_lt_of_le h2 h1

/-- Row-major mixed-radix equivalence `Fin m × Fin L ≃ Fin (m * L)` mapping `(a, b) ↦ a * L + b`. -/
def mixedRadixEquiv (m L : ℕ) : Fin m × Fin L ≃ Fin (m * L) where
  toFun p := ⟨p.1.val * L + p.2.val, cooleyTukey_index_lt p.1 p.2⟩
  invFun k :=
    have hL : 0 < L := Nat.pos_of_ne_zero fun h ↦ by subst h; exact absurd k.isLt (by simp)
    have hk : k.val < L * m := Nat.mul_comm m L ▸ k.isLt
    (⟨k.val / L, Nat.div_lt_of_lt_mul hk⟩, ⟨k.val % L, Nat.mod_lt k.val hL⟩)
  left_inv p := by
    have hL : 0 < L := Nat.pos_of_ne_zero fun h ↦ by subst h; exact absurd p.2.isLt (by simp)
    ext <;> dsimp
    · rw [Nat.mul_comm p.1.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · rw [Nat.mul_comm p.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by ext; dsimp; exact Nat.div_add_mod' k.val L

@[simp]
theorem mixedRadixEquiv_val (m L : ℕ) (p : Fin m × Fin L) :
    (mixedRadixEquiv m L p).val = p.1.val * L + p.2.val := by rfl

@[simp]
theorem mixedRadixEquiv_symm_fst (m L : ℕ) (k : Fin (m * L)) :
    ((mixedRadixEquiv m L).symm k).1.val = k.val / L := by rfl

@[simp]
theorem mixedRadixEquiv_symm_snd (m L : ℕ) (k : Fin (m * L)) :
    ((mixedRadixEquiv m L).symm k).2.val = k.val % L := by rfl

/-- Equivalence `Fin (2 * n) ≃ Fin n × Fin 2` splitting real-packed indices into `(j, parity)`. -/
def unpackIndexEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 where
  toFun r := (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv r := by ext; dsimp; omega
  right_inv p := by ext <;> dsimp <;> omega

@[simp]
theorem unpackIndexEquiv_fst (n : ℕ) (r : Fin (2 * n)) :
    (unpackIndexEquiv n r).1.val = r.val / 2 := by rfl

@[simp]
theorem unpackIndexEquiv_snd (n : ℕ) (r : Fin (2 * n)) :
    (unpackIndexEquiv n r).2.val = r.val % 2 := by rfl

@[simp]
theorem unpackIndexEquiv_symm_val (n : ℕ) (p : Fin n × Fin 2) :
    ((unpackIndexEquiv n).symm p).val = 2 * p.1.val + p.2.val := by rfl

private abbrev NoDup {α β : Type*} (f : β → Option (α × Bool)) : Prop :=
  ∀ b₁ b₂ a s₁ s₂, f b₁ = some (a, s₁) → f b₂ = some (a, s₂) → b₁ = b₂

private def evalOpt {α β : Type*} [Zero β] [Neg β] (o : Option (α × Bool)) (x : α → β) : β :=
  match o with
  | none => 0
  | some (a, false) => x a
  | some (a, true) => -x a

private def compOpt {α β γ : Type*} (g : γ → Option (β × Bool)) (f : β → Option (α × Bool))
    (c : γ) : Option (α × Bool) :=
  match g c with
  | none => none
  | some (b, s₂) => (f b).map fun p ↦ (p.1, xor p.2 s₂)

private lemma evalOpt_compOpt {α β γ R : Type*} [AddGroup R]
    (g : γ → Option (β × Bool)) (f : β → Option (α × Bool)) (x : α → R) (c : γ) :
    evalOpt (compOpt g f c) x = evalOpt (g c) (fun b ↦ evalOpt (f b) x) := by
  dsimp [compOpt, evalOpt]
  cases g c with
  | none => rfl
  | some p =>
    rcases p with ⟨b, s₂⟩
    cases h : f b with
    | none => cases s₂ <;> simp [h]
    | some q => rcases q with ⟨a, s₁⟩; cases s₁ <;> cases s₂ <;> simp [h]

private lemma noDup_compOpt {α β γ : Type*}
    {g : γ → Option (β × Bool)} {f : β → Option (α × Bool)} (hg : NoDup g) (hf : NoDup f) :
    NoDup (compOpt g f) := by
  intro c₁ c₂ a s₁ s₂ h₁ h₂
  dsimp [compOpt] at h₁ h₂
  cases hg₁ : g c₁ with
  | none => simp [hg₁] at h₁
  | some p₁ =>
    rcases p₁ with ⟨b₁, t₁⟩; rw [hg₁] at h₁
    cases hg₂ : g c₂ with
    | none => simp [hg₂] at h₂
    | some p₂ =>
      rcases p₂ with ⟨b₂, t₂⟩; rw [hg₂] at h₂
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨a₁, u₁, hf₁, ha₁, _⟩; rcases h₂ with ⟨a₂, u₂, hf₂, ha₂, _⟩
      have ha : a₁ = a₂ := ha₁.trans ha₂.symm; subst ha
      have hb : b₁ = b₂ := hf b₁ b₂ a₁ u₁ u₂ hf₁ hf₂
      exact hg c₁ c₂ b₁ t₁ t₂ hg₁ (hb ▸ hg₂)

private lemma evalOpt_map {α α' R : Type*} [Zero R] [Neg R]
    (o : Option (α × Bool)) (e : α → α') (x : α' → R) :
    evalOpt (o.map fun p ↦ (e p.1, p.2)) x = evalOpt o (fun a ↦ x (e a)) := by
  cases o with
  | none => rfl
  | some p => rcases p with ⟨a, s⟩; cases s <;> rfl

private lemma noDup_map {α α' β : Type*} {f : β → Option (α × Bool)} (hf : NoDup f)
    {e : α → α'} (he : Function.Injective e) :
    NoDup (fun b ↦ (f b).map fun p ↦ (e p.1, p.2)) := by
  intro b₁ b₂ a' s₁ s₂ h₁ h₂
  simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨a₁, t₁, hf₁, ha₁, _⟩; rcases h₂ with ⟨a₂, t₂, hf₂, ha₂, _⟩
  have ha : a₁ = a₂ := he (ha₁.trans ha₂.symm); subst ha
  exact hf b₁ b₂ a₁ t₁ t₂ hf₁ hf₂

private def sumOpt {α₁ β₁ α₂ β₂ : Type*}
    (f₁ : β₁ → Option (α₁ × Bool)) (f₂ : β₂ → Option (α₂ × Bool)) :
    β₁ ⊕ β₂ → Option ((α₁ ⊕ α₂) × Bool)
  | .inl b => (f₁ b).map fun p ↦ (Sum.inl p.1, p.2)
  | .inr b => (f₂ b).map fun p ↦ (Sum.inr p.1, p.2)

private lemma noDup_sum {α₁ β₁ α₂ β₂ : Type*}
    {f₁ : β₁ → Option (α₁ × Bool)} {f₂ : β₂ → Option (α₂ × Bool)}
    (h₁ : NoDup f₁) (h₂ : NoDup f₂) :
    NoDup (sumOpt f₁ f₂) := by
  rintro (b₁ | b₁) (b₂ | b₂) y s₁ s₂ e₁ e₂ <;>
    simp only [sumOpt, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e₁ e₂
  · rcases e₁ with ⟨a₁, t₁, hf₁, h₁', _⟩; rcases e₂ with ⟨a₂, t₂, hf₂, h₂', _⟩
    have ha : a₁ = a₂ := Sum.inl.inj (h₁'.trans h₂'.symm); subst ha
    exact congrArg Sum.inl (h₁ b₁ b₂ a₁ t₁ t₂ hf₁ hf₂)
  · rcases e₁ with ⟨_, _, _, h₁', _⟩; rcases e₂ with ⟨_, _, _, h₂', _⟩
    cases h₁'.trans h₂'.symm
  · rcases e₁ with ⟨_, _, _, h₁', _⟩; rcases e₂ with ⟨_, _, _, h₂', _⟩
    cases h₁'.trans h₂'.symm
  · rcases e₁ with ⟨a₁, t₁, hf₁, h₁', _⟩; rcases e₂ with ⟨a₂, t₂, hf₂, h₂', _⟩
    have ha : a₁ = a₂ := Sum.inr.inj (h₁'.trans h₂'.symm); subst ha
    exact congrArg Sum.inr (h₂ b₁ b₂ a₁ t₁ t₂ hf₁ hf₂)

/-! ### 2. Non-Duplicating Monomial Wiring (`MonomialWiring`) -/

/-- Non-duplicating wiring between circuit layers permitting entry reordering, sign changes, and
zero insertion, while forbidding any input coordinate from being routed to two distinct outputs. -/
structure MonomialWiring (n m : ℕ) where
  /-- For each output `j : Fin m`, either `none` (insert zero) or `some (i, neg)` reading input `i`
  with sign `(-1)^neg`. -/
  src : Fin m → Option (Fin n × Bool)
  /-- Non-duplication: each input coordinate `i : Fin n` feeds at most one output `j : Fin m`. -/
  noDup : ∀ j₁ j₂ : Fin m, ∀ i : Fin n, ∀ s₁ s₂ : Bool,
    src j₁ = some (i, s₁) → src j₂ = some (i, s₂) → j₁ = j₂

/-- Action of a `MonomialWiring` on a real vector `x : Fin n → ℝ`. -/
def MonomialWiring.eval {n m : ℕ} (w : MonomialWiring n m) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  evalOpt (w.src j) x

theorem MonomialWiring.eval_def {n m : ℕ} (w : MonomialWiring n m) (x : Fin n → ℝ) :
    w.eval x = fun j ↦ match w.src j with
      | none => 0
      | some (i, false) => x i
      | some (i, true) => -x i := by
  ext j
  dsimp only [MonomialWiring.eval, evalOpt]
  cases w.src j with
  | none => rfl
  | some p => rcases p with ⟨i, s⟩; cases s <;> rfl

/-- Identity wiring of length `n`. -/
def MonomialWiring.id (n : ℕ) : MonomialWiring n n where
  src j := some (j, false)
  noDup _ _ _ _ _ h₁ h₂ :=
    (Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm

@[simp]
theorem MonomialWiring.eval_id {n : ℕ} (x : Fin n → ℝ) : (MonomialWiring.id n).eval x = x := by
  ext j; rfl

/-- Permutation wiring induced by an equivalence `e : Fin m ≃ Fin n`, evaluating to `x ∘ e`. -/
def MonomialWiring.ofEquiv {n m : ℕ} (e : Fin m ≃ Fin n) : MonomialWiring n m where
  src j := some (e j, false)
  noDup _ _ _ _ _ h₁ h₂ :=
    e.injective ((Prod.mk.inj (Option.some.inj h₁)).1.trans
      (Prod.mk.inj (Option.some.inj h₂)).1.symm)

@[simp]
theorem MonomialWiring.eval_ofEquiv {n m : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℝ) (j : Fin m) :
    (MonomialWiring.ofEquiv e).eval x j = x (e j) := by rfl

/-- Partial-injection wiring with optional zero insertion and no sign negation. -/
def MonomialWiring.ofPartialInjective {n m : ℕ} (f : Fin m → Option (Fin n))
    (hf : ∀ j₁ j₂ i, f j₁ = some i → f j₂ = some i → j₁ = j₂) : MonomialWiring n m where
  src j := (f j).map fun i ↦ (i, false)
  noDup j₁ j₂ i s₁ s₂ h₁ h₂ := by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨i₁, hf₁, hi₁, _⟩; rcases h₂ with ⟨i₂, hf₂, hi₂, _⟩
    have hi : i₁ = i₂ := hi₁.trans hi₂.symm; subst hi
    exact hf j₁ j₂ i₁ hf₁ hf₂

@[simp]
theorem MonomialWiring.eval_ofPartialInjective {n m : ℕ} (f : Fin m → Option (Fin n))
    (hf : ∀ j₁ j₂ i, f j₁ = some i → f j₂ = some i → j₁ = j₂) (x : Fin n → ℝ) (j : Fin m) :
    (MonomialWiring.ofPartialInjective f hf).eval x j =
      match f j with | none => 0 | some i => x i := by
  dsimp [MonomialWiring.eval, MonomialWiring.ofPartialInjective, evalOpt]
  cases f j <;> rfl

/-- Composition `w₂ ∘ w₁` of two non-duplicating monomial wirings. -/
def MonomialWiring.comp {n k m : ℕ} (w₂ : MonomialWiring k m) (w₁ : MonomialWiring n k) :
    MonomialWiring n m where
  src := compOpt w₂.src w₁.src
  noDup := noDup_compOpt w₂.noDup w₁.noDup

@[simp]
theorem MonomialWiring.eval_comp {n k m : ℕ} (w₂ : MonomialWiring k m) (w₁ : MonomialWiring n k)
    (x : Fin n → ℝ) :
    (w₂.comp w₁).eval x = w₂.eval (w₁.eval x) := by
  ext j; exact evalOpt_compOpt w₂.src w₁.src x j

/-- Direct sum of two non-duplicating monomial wirings acting block-diagonally via
`finSumFinEquiv`. -/
def MonomialWiring.sum {n₁ m₁ n₂ m₂ : ℕ} (w₁ : MonomialWiring n₁ m₁) (w₂ : MonomialWiring n₂ m₂) :
    MonomialWiring (n₁ + n₂) (m₁ + m₂) where
  src j := (sumOpt w₁.src w₂.src (finSumFinEquiv.symm j)).map fun q ↦ (finSumFinEquiv q.1, q.2)
  noDup _ _ i s₁ s₂ h₁ h₂ := finSumFinEquiv.symm.injective <|
    noDup_map (noDup_sum w₁.noDup w₂.noDup) finSumFinEquiv.injective _ _ i s₁ s₂ h₁ h₂

theorem MonomialWiring.eval_sum_inl {n₁ m₁ n₂ m₂ : ℕ} (w₁ : MonomialWiring n₁ m₁)
    (w₂ : MonomialWiring n₂ m₂) (x : Fin (n₁ + n₂) → ℝ) (j₁ : Fin m₁) :
    (w₁.sum w₂).eval x (finSumFinEquiv (Sum.inl j₁)) =
      w₁.eval (fun i ↦ x (finSumFinEquiv (Sum.inl i))) j₁ := by
  dsimp only [MonomialWiring.eval, MonomialWiring.sum]
  rw [Equiv.symm_apply_apply]
  dsimp only [sumOpt]
  rw [evalOpt_map, evalOpt_map]

theorem MonomialWiring.eval_sum_inr {n₁ m₁ n₂ m₂ : ℕ} (w₁ : MonomialWiring n₁ m₁)
    (w₂ : MonomialWiring n₂ m₂) (x : Fin (n₁ + n₂) → ℝ) (j₂ : Fin m₂) :
    (w₁.sum w₂).eval x (finSumFinEquiv (Sum.inr j₂)) =
      w₂.eval (fun i ↦ x (finSumFinEquiv (Sum.inr i))) j₂ := by
  dsimp only [MonomialWiring.eval, MonomialWiring.sum]
  rw [Equiv.symm_apply_apply]
  dsimp only [sumOpt]
  rw [evalOpt_map, evalOpt_map]

/-- `k`-fold parallel replication of a `MonomialWiring` indexed by `mixedRadixEquiv`. -/
def MonomialWiring.replicate (k : ℕ) {n m : ℕ} (w : MonomialWiring n m) :
    MonomialWiring (k * n) (k * m) where
  src j :=
    let p := (mixedRadixEquiv k m).symm j
    (w.src p.2).map fun q ↦ (mixedRadixEquiv k n (p.1, q.1), q.2)
  noDup j₁ j₂ i s₁ s₂ h₁ h₂ := by
    apply (mixedRadixEquiv k m).symm.injective
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨a₁, t₁, hw₁, hi₁, _⟩; rcases h₂ with ⟨a₂, t₂, hw₂, hi₂, _⟩
    have heq := (mixedRadixEquiv k n).injective (hi₁.trans hi₂.symm)
    have ha : a₁ = a₂ := (Prod.mk.inj heq).2; subst ha
    exact Prod.ext (Prod.mk.inj heq).1 (w.noDup _ _ a₁ t₁ t₂ hw₁ hw₂)

theorem MonomialWiring.eval_replicate (k : ℕ) {n m : ℕ} (w : MonomialWiring n m)
    (x : Fin (k * n) → ℝ) (a : Fin k) (j : Fin m) :
    (w.replicate k).eval x (mixedRadixEquiv k m (a, j)) =
      w.eval (fun i ↦ x (mixedRadixEquiv k n (a, i))) j := by
  dsimp only [MonomialWiring.eval, MonomialWiring.replicate]
  rw [Equiv.symm_apply_apply]
  exact evalOpt_map (w.src j) (fun i ↦ mixedRadixEquiv k n (a, i)) x

/-! ### 3. Independent Real Block Layers (`BlockLayer`) -/

/-- A single parallel layer of independent real linear blocks with non-duplicating input and
output monomial wiring. -/
structure BlockLayer (n m : ℕ) where
  /-- Number of independent blocks in the layer. -/
  numBlocks : ℕ
  /-- Real input dimension of each block. -/
  inDim : Fin numBlocks → ℕ
  /-- Real output dimension of each block. -/
  outDim : Fin numBlocks → ℕ
  /-- Real linear matrix of each block. -/
  mat : (b : Fin numBlocks) → Matrix (Fin (outDim b)) (Fin (inDim b)) ℝ
  /-- Input wiring feeding each block input coordinate from at most one layer input. -/
  inSrc : (Σ b : Fin numBlocks, Fin (inDim b)) → Option (Fin n × Bool)
  /-- Non-duplication of layer inputs across all block inputs. -/
  inNoDup : ∀ p₁ p₂ i s₁ s₂,
    inSrc p₁ = some (i, s₁) → inSrc p₂ = some (i, s₂) → p₁ = p₂
  /-- Output wiring feeding each layer output from at most one block output coordinate. -/
  outSrc : Fin m → Option ((Σ b : Fin numBlocks, Fin (outDim b)) × Bool)
  /-- Non-duplication of block outputs across layer outputs. -/
  outNoDup : ∀ j₁ j₂ p s₁ s₂,
    outSrc j₁ = some (p, s₁) → outSrc j₂ = some (p, s₂) → j₁ = j₂

/-- Input vector routed to block `b` of a `BlockLayer`. -/
def BlockLayer.blockInput {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ)
    (b : Fin L.numBlocks) (k : Fin (L.inDim b)) : ℝ :=
  evalOpt (L.inSrc ⟨b, k⟩) x

/-- Output vector produced by block `b` of a `BlockLayer`. -/
def BlockLayer.blockOutput {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ)
    (b : Fin L.numBlocks) : Fin (L.outDim b) → ℝ :=
  (L.mat b).mulVec (L.blockInput x b)

/-- Evaluation of a `BlockLayer` on an input vector `x : Fin n → ℝ`. -/
def BlockLayer.eval {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  evalOpt (L.outSrc j) (fun p ↦ L.blockOutput x p.1 p.2)

theorem BlockLayer.blockInput_def {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ)
    (b : Fin L.numBlocks) (k : Fin (L.inDim b)) :
    L.blockInput x b k = match L.inSrc ⟨b, k⟩ with
      | none => 0
      | some (i, false) => x i
      | some (i, true) => -x i := by
  dsimp only [BlockLayer.blockInput, evalOpt]
  cases L.inSrc ⟨b, k⟩ with
  | none => rfl
  | some p => rcases p with ⟨i, s⟩; cases s <;> rfl

theorem BlockLayer.blockOutput_def {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ)
    (b : Fin L.numBlocks) :
    L.blockOutput x b = (L.mat b).mulVec (L.blockInput x b) := by rfl

theorem BlockLayer.eval_def {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ) (j : Fin m) :
    L.eval x j = match L.outSrc j with
      | none => 0
      | some (p, false) => L.blockOutput x p.1 p.2
      | some (p, true) => -L.blockOutput x p.1 p.2 := by
  dsimp only [BlockLayer.eval, evalOpt]
  cases L.outSrc j with
  | none => rfl
  | some q => rcases q with ⟨p, s⟩; cases s <;> rfl

/-- Maximum real block width `max (inDim b) (outDim b)` across all blocks in a layer. -/
def BlockLayer.maxWidth {n m : ℕ} (L : BlockLayer n m) : ℕ :=
  Finset.sup Finset.univ fun b ↦ max (L.inDim b) (L.outDim b)

theorem BlockLayer.maxWidth_def {n m : ℕ} (L : BlockLayer n m) :
    L.maxWidth = Finset.sup Finset.univ fun b ↦ max (L.inDim b) (L.outDim b) := by rfl

/-- Absorb a pre-layer `MonomialWiring` into a `BlockLayer` without changing its blocks or width. -/
def BlockLayer.precompWiring {n k m : ℕ} (w : MonomialWiring n k) (L : BlockLayer k m) :
    BlockLayer n m where
  numBlocks := L.numBlocks; inDim := L.inDim; outDim := L.outDim; mat := L.mat
  inSrc := compOpt L.inSrc w.src
  inNoDup := noDup_compOpt L.inNoDup w.noDup
  outSrc := L.outSrc; outNoDup := L.outNoDup

@[simp]
theorem BlockLayer.maxWidth_precompWiring {n k m : ℕ} (w : MonomialWiring n k)
    (L : BlockLayer k m) : (L.precompWiring w).maxWidth = L.maxWidth := by rfl

@[simp]
theorem BlockLayer.eval_precompWiring {n k m : ℕ} (w : MonomialWiring n k)
    (L : BlockLayer k m) (x : Fin n → ℝ) : (L.precompWiring w).eval x = L.eval (w.eval x) := by
  have hbo : ∀ b, (L.precompWiring w).blockOutput x b = L.blockOutput (w.eval x) b := fun b ↦
    congrArg (L.mat b).mulVec (funext fun idx ↦ evalOpt_compOpt L.inSrc w.src x ⟨b, idx⟩)
  ext j
  change evalOpt (L.outSrc j) (fun p ↦ (L.precompWiring w).blockOutput x p.1 p.2) =
    evalOpt (L.outSrc j) (fun p ↦ L.blockOutput (w.eval x) p.1 p.2)
  have hfn : (fun p : Σ b : Fin L.numBlocks, Fin (L.outDim b) ↦
      (L.precompWiring w).blockOutput x p.1 p.2) =
      fun p ↦ L.blockOutput (w.eval x) p.1 p.2 := funext fun p ↦ congrFun (hbo p.1) p.2
  rw [hfn]

/-- Absorb a post-layer `MonomialWiring` into a `BlockLayer` without changing its blocks or
width. -/
def BlockLayer.postcompWiring {n k m : ℕ} (L : BlockLayer n k) (w : MonomialWiring k m) :
    BlockLayer n m where
  numBlocks := L.numBlocks; inDim := L.inDim; outDim := L.outDim; mat := L.mat
  inSrc := L.inSrc; inNoDup := L.inNoDup
  outSrc := compOpt w.src L.outSrc
  outNoDup := noDup_compOpt w.noDup L.outNoDup

@[simp]
theorem BlockLayer.maxWidth_postcompWiring {n k m : ℕ} (L : BlockLayer n k)
    (w : MonomialWiring k m) : (L.postcompWiring w).maxWidth = L.maxWidth := by rfl

@[simp]
theorem BlockLayer.eval_postcompWiring {n k m : ℕ} (L : BlockLayer n k)
    (w : MonomialWiring k m) (x : Fin n → ℝ) : (L.postcompWiring w).eval x = w.eval (L.eval x) := by
  ext j; exact evalOpt_compOpt w.src L.outSrc (fun p ↦ L.blockOutput x p.1 p.2) j

/-- Identity block layer consisting of `n` independent `1 × 1` identity blocks (width `≤ 1`). -/
def BlockLayer.idBlocks (n : ℕ) : BlockLayer n n where
  numBlocks := n; inDim _ := 1; outDim _ := 1; mat _ := 1
  inSrc p := some (p.1, false)
  inNoDup p₁ p₂ _ _ _ h₁ h₂ := by
    rcases p₁ with ⟨b₁, k₁⟩; rcases p₂ with ⟨b₂, k₂⟩
    have hb : b₁ = b₂ :=
      (Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm
    subst hb; exact congrArg (Sigma.mk b₁) (Subsingleton.elim k₁ k₂)
  outSrc j := some (⟨j, ⟨0, Nat.zero_lt_one⟩⟩, false)
  outNoDup _ _ _ _ _ h₁ h₂ :=
    congrArg Sigma.fst ((Prod.mk.inj (Option.some.inj h₁)).1.trans
      (Prod.mk.inj (Option.some.inj h₂)).1.symm)

theorem BlockLayer.maxWidth_idBlocks_le (n : ℕ) : (BlockLayer.idBlocks n).maxWidth ≤ 1 :=
  Finset.sup_le fun _ _ ↦ by simp [BlockLayer.idBlocks]

@[simp]
theorem BlockLayer.eval_idBlocks {n : ℕ} (x : Fin n → ℝ) :
    (BlockLayer.idBlocks n).eval x = x := by
  ext j
  change ((1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec fun _ ↦ x j) ⟨0, Nat.zero_lt_one⟩ = x j
  rw [Matrix.one_mulVec]

/-- A single-block `BlockLayer` applying a real matrix `M : Matrix (Fin m) (Fin n) ℝ`. -/
def BlockLayer.singleBlock {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : BlockLayer n m where
  numBlocks := 1; inDim _ := n; outDim _ := m; mat _ := M
  inSrc p := some (p.2, false)
  inNoDup p₁ p₂ _ _ _ h₁ h₂ := by
    rcases p₁ with ⟨b₁, k₁⟩; rcases p₂ with ⟨b₂, k₂⟩
    have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂; subst hb
    have hk : k₁ = k₂ :=
      (Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm
    subst hk; rfl
  outSrc j := some (⟨⟨0, Nat.zero_lt_one⟩, j⟩, false)
  outNoDup _ _ _ _ _ h₁ h₂ :=
    eq_of_heq (Sigma.mk.inj_iff.mp ((Prod.mk.inj (Option.some.inj h₁)).1.trans
      (Prod.mk.inj (Option.some.inj h₂)).1.symm)).2

@[simp]
theorem BlockLayer.maxWidth_singleBlock {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (BlockLayer.singleBlock M).maxWidth = max n m :=
  le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin 1 ↦ max n m) (Finset.mem_univ ⟨0, Nat.zero_lt_one⟩))

@[simp]
theorem BlockLayer.eval_singleBlock {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    (BlockLayer.singleBlock M).eval x = M.mulVec x := by rfl

/-- A parallel block layer of `k` independent `m × n` real matrices acting on contiguous blocks
indexed by `mixedRadixEquiv`. -/
def BlockLayer.ofBlocks {k n m : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    BlockLayer (k * n) (k * m) where
  numBlocks := k; inDim _ := n; outDim _ := m; mat := M
  inSrc p := some (mixedRadixEquiv k n (p.1, p.2), false)
  inNoDup p₁ p₂ _ _ _ h₁ h₂ := by
    have heq := (mixedRadixEquiv k n).injective
      ((Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm)
    rcases p₁ with ⟨b₁, r₁⟩; rcases p₂ with ⟨b₂, r₂⟩
    have hb : b₁ = b₂ := (Prod.mk.inj heq).1; have hr : r₁ = r₂ := (Prod.mk.inj heq).2
    subst hb; subst hr; rfl
  outSrc j := let p := (mixedRadixEquiv k m).symm j; some (⟨p.1, p.2⟩, false)
  outNoDup _ _ _ _ _ h₁ h₂ := by
    apply (mixedRadixEquiv k m).symm.injective
    have h := (Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm
    exact Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem BlockLayer.maxWidth_ofBlocks_le {k n m : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    (BlockLayer.ofBlocks M).maxWidth ≤ max n m := Finset.sup_le fun _ _ ↦ le_rfl

theorem BlockLayer.eval_ofBlocks {k n m : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (x : Fin (k * n) → ℝ) (a : Fin k) (j : Fin m) :
    (BlockLayer.ofBlocks M).eval x (mixedRadixEquiv k m (a, j)) =
      (M a).mulVec (fun i ↦ x (mixedRadixEquiv k n (a, i))) j := by
  dsimp [BlockLayer.eval, BlockLayer.ofBlocks, evalOpt]; rw [Equiv.symm_apply_apply]; rfl

private def sumMatAux {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁) (L₂ : BlockLayer n₂ m₂) :
    (s : Fin L₁.numBlocks ⊕ Fin L₂.numBlocks) →
    Matrix (Fin (Sum.elim L₁.outDim L₂.outDim s)) (Fin (Sum.elim L₁.inDim L₂.inDim s)) ℝ
  | .inl b₁ => L₁.mat b₁
  | .inr b₂ => L₂.mat b₂

private def sumSigmaEquiv {ι₁ ι₂ : Type*} (d₁ : ι₁ → ℕ) (d₂ : ι₂ → ℕ) :
    (Σ s : ι₁ ⊕ ι₂, Fin (Sum.elim d₁ d₂ s)) ≃ (Σ a, Fin (d₁ a)) ⊕ (Σ b, Fin (d₂ b)) where
  toFun | ⟨.inl a, r⟩ => .inl ⟨a, r⟩ | ⟨.inr b, r⟩ => .inr ⟨b, r⟩
  invFun | .inl ⟨a, r⟩ => ⟨.inl a, r⟩ | .inr ⟨b, r⟩ => ⟨.inr b, r⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl

private def sumOutLift {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁) (L₂ : BlockLayer n₂ m₂) :
    ((Σ b, Fin (L₁.outDim b)) ⊕ (Σ b, Fin (L₂.outDim b))) →
    (Σ b : Fin (L₁.numBlocks + L₂.numBlocks),
      Fin (Sum.elim L₁.outDim L₂.outDim (finSumFinEquiv.symm b)))
  | .inl p₁ => ⟨finSumFinEquiv (.inl p₁.1), Fin.cast (by simp) p₁.2⟩
  | .inr p₂ => ⟨finSumFinEquiv (.inr p₂.1), Fin.cast (by simp) p₂.2⟩

private lemma sumOutLift_injective {n₁ m₁ n₂ m₂ : ℕ}
    (L₁ : BlockLayer n₁ m₁) (L₂ : BlockLayer n₂ m₂) :
    Function.Injective (sumOutLift L₁ L₂) := by
  rintro (⟨b₁, r₁⟩ | ⟨b₁, r₁⟩) (⟨b₂, r₂⟩ | ⟨b₂, r₂⟩) hu <;> dsimp only [sumOutLift] at hu
  · have hb : b₁ = b₂ := Sum.inl.inj (finSumFinEquiv.injective (Sigma.mk.inj_iff.mp hu).1)
    subst hb
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    have hval := congrArg Fin.val h2
    simp only [Fin.val_cast] at hval
    have hr : r₁ = r₂ := Fin.ext hval
    subst hr; rfl
  · exact absurd (finSumFinEquiv.injective (Sigma.mk.inj_iff.mp hu).1) (by simp)
  · exact absurd (finSumFinEquiv.injective (Sigma.mk.inj_iff.mp hu).1) (by simp)
  · have hb : b₁ = b₂ := Sum.inr.inj (finSumFinEquiv.injective (Sigma.mk.inj_iff.mp hu).1)
    subst hb
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    have hval := congrArg Fin.val h2
    simp only [Fin.val_cast] at hval
    have hr : r₁ = r₂ := Fin.ext hval
    subst hr; rfl

/-- Direct sum of two independent `BlockLayer`s acting block-diagonally via `finSumFinEquiv`. -/
def BlockLayer.sum {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁) (L₂ : BlockLayer n₂ m₂) :
    BlockLayer (n₁ + n₂) (m₁ + m₂) where
  numBlocks := L₁.numBlocks + L₂.numBlocks
  inDim b := Sum.elim L₁.inDim L₂.inDim (finSumFinEquiv.symm b)
  outDim b := Sum.elim L₁.outDim L₂.outDim (finSumFinEquiv.symm b)
  mat b := sumMatAux L₁ L₂ (finSumFinEquiv.symm b)
  inSrc p := (sumOpt L₁.inSrc L₂.inSrc
    (sumSigmaEquiv L₁.inDim L₂.inDim ⟨finSumFinEquiv.symm p.1, p.2⟩)).map
      fun q ↦ (finSumFinEquiv q.1, q.2)
  inNoDup p₁ p₂ i s₁ s₂ h₁ h₂ := by
    have heq := noDup_map (noDup_sum L₁.inNoDup L₂.inNoDup) finSumFinEquiv.injective _ _ i s₁ s₂
      h₁ h₂
    have hsig := (sumSigmaEquiv L₁.inDim L₂.inDim).injective heq
    rcases p₁ with ⟨b₁, r₁⟩; rcases p₂ with ⟨b₂, r₂⟩
    have hb : b₁ = b₂ := finSumFinEquiv.symm.injective (Sigma.mk.inj_iff.mp hsig).1
    subst hb; have hr : r₁ = r₂ := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2; subst hr; rfl
  outSrc j := (sumOpt L₁.outSrc L₂.outSrc (finSumFinEquiv.symm j)).map
    fun q ↦ (sumOutLift L₁ L₂ q.1, q.2)
  outNoDup _ _ p s₁ s₂ h₁ h₂ := finSumFinEquiv.symm.injective <|
    noDup_map (noDup_sum L₁.outNoDup L₂.outNoDup) (sumOutLift_injective L₁ L₂) _ _ p s₁ s₂ h₁ h₂

theorem BlockLayer.maxWidth_sum_le {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁)
    (L₂ : BlockLayer n₂ m₂) :
    (L₁.sum L₂).maxWidth ≤ max L₁.maxWidth L₂.maxWidth := by
  refine Finset.sup_le fun b _ ↦ ?_
  dsimp [BlockLayer.sum]
  cases finSumFinEquiv.symm b with
  | inl b₁ =>
    exact le_trans
      (Finset.le_sup (f := fun b ↦ max (L₁.inDim b) (L₁.outDim b)) (Finset.mem_univ b₁))
      (le_max_left _ _)
  | inr b₂ =>
    exact le_trans
      (Finset.le_sup (f := fun b ↦ max (L₂.inDim b) (L₂.outDim b)) (Finset.mem_univ b₂))
      (le_max_right _ _)

private lemma blockOutput_sum_inl_core {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁)
    (L₂ : BlockLayer n₂ m₂) (x : Fin (n₁ + n₂) → ℝ)
    (s : Fin L₁.numBlocks ⊕ Fin L₂.numBlocks) (b₁ : Fin L₁.numBlocks)
    (hs : s = .inl b₁) (r : Fin (Sum.elim L₁.outDim L₂.outDim s))
    (r₁ : Fin (L₁.outDim b₁)) (hr : r.val = r₁.val) :
    (∑ k : Fin (Sum.elim L₁.inDim L₂.inDim s),
      sumMatAux L₁ L₂ s r k *
        evalOpt ((sumOpt L₁.inSrc L₂.inSrc
          (sumSigmaEquiv L₁.inDim L₂.inDim ⟨s, k⟩)).map
            fun q ↦ (finSumFinEquiv q.1, q.2)) x) =
      L₁.blockOutput (fun i ↦ x (finSumFinEquiv (.inl i))) b₁ r₁ := by
  subst hs
  have hreq : r = r₁ := Fin.ext hr; subst hreq
  dsimp only [BlockLayer.blockOutput, BlockLayer.blockInput, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [sumMatAux, sumSigmaEquiv, sumOpt]
  congr 1
  exact (evalOpt_map _ _ _).trans (evalOpt_map _ _ _)

private lemma blockOutput_sum_inr_core {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁)
    (L₂ : BlockLayer n₂ m₂) (x : Fin (n₁ + n₂) → ℝ)
    (s : Fin L₁.numBlocks ⊕ Fin L₂.numBlocks) (b₂ : Fin L₂.numBlocks)
    (hs : s = .inr b₂) (r : Fin (Sum.elim L₁.outDim L₂.outDim s))
    (r₂ : Fin (L₂.outDim b₂)) (hr : r.val = r₂.val) :
    (∑ k : Fin (Sum.elim L₁.inDim L₂.inDim s),
      sumMatAux L₁ L₂ s r k *
        evalOpt ((sumOpt L₁.inSrc L₂.inSrc
          (sumSigmaEquiv L₁.inDim L₂.inDim ⟨s, k⟩)).map
            fun q ↦ (finSumFinEquiv q.1, q.2)) x) =
      L₂.blockOutput (fun i ↦ x (finSumFinEquiv (.inr i))) b₂ r₂ := by
  subst hs
  have hreq : r = r₂ := Fin.ext hr; subst hreq
  dsimp only [BlockLayer.blockOutput, BlockLayer.blockInput, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [sumMatAux, sumSigmaEquiv, sumOpt]
  congr 1
  exact (evalOpt_map _ _ _).trans (evalOpt_map _ _ _)

theorem BlockLayer.eval_sum_inl {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁)
    (L₂ : BlockLayer n₂ m₂) (x : Fin (n₁ + n₂) → ℝ) (j₁ : Fin m₁) :
    (L₁.sum L₂).eval x (finSumFinEquiv (Sum.inl j₁)) =
      L₁.eval (fun i ↦ x (finSumFinEquiv (Sum.inl i))) j₁ := by
  change evalOpt ((L₁.sum L₂).outSrc (finSumFinEquiv (.inl j₁)))
      (fun p ↦ (L₁.sum L₂).blockOutput x p.1 p.2) =
    evalOpt (L₁.outSrc j₁)
      (fun p ↦ L₁.blockOutput (fun i ↦ x (finSumFinEquiv (.inl i))) p.1 p.2)
  have hout : (L₁.sum L₂).outSrc (finSumFinEquiv (.inl j₁)) =
      (L₁.outSrc j₁).map fun q ↦ (sumOutLift L₁ L₂ (.inl q.1), q.2) := by
    dsimp only [BlockLayer.sum]
    rw [Equiv.symm_apply_apply]
    dsimp only [sumOpt]
    cases L₁.outSrc j₁ <;> rfl
  rw [hout]
  cases h : L₁.outSrc j₁ with
  | none => rfl
  | some q =>
    rcases q with ⟨⟨b₁, r₁⟩, s⟩
    have hbo : (L₁.sum L₂).blockOutput x (finSumFinEquiv (.inl b₁))
        (Fin.cast (by simp [BlockLayer.sum]) r₁) =
        L₁.blockOutput (fun i ↦ x (finSumFinEquiv (.inl i))) b₁ r₁ :=
      blockOutput_sum_inl_core L₁ L₂ x
        (finSumFinEquiv.symm (finSumFinEquiv (.inl b₁))) b₁
        (Equiv.symm_apply_apply _ _) _ r₁ (Fin.val_cast _ _)
    cases s with
    | false => exact hbo
    | true => exact congrArg Neg.neg hbo

theorem BlockLayer.eval_sum_inr {n₁ m₁ n₂ m₂ : ℕ} (L₁ : BlockLayer n₁ m₁)
    (L₂ : BlockLayer n₂ m₂) (x : Fin (n₁ + n₂) → ℝ) (j₂ : Fin m₂) :
    (L₁.sum L₂).eval x (finSumFinEquiv (Sum.inr j₂)) =
      L₂.eval (fun i ↦ x (finSumFinEquiv (Sum.inr i))) j₂ := by
  change evalOpt ((L₁.sum L₂).outSrc (finSumFinEquiv (.inr j₂)))
      (fun p ↦ (L₁.sum L₂).blockOutput x p.1 p.2) =
    evalOpt (L₂.outSrc j₂)
      (fun p ↦ L₂.blockOutput (fun i ↦ x (finSumFinEquiv (.inr i))) p.1 p.2)
  have hout : (L₁.sum L₂).outSrc (finSumFinEquiv (.inr j₂)) =
      (L₂.outSrc j₂).map fun q ↦ (sumOutLift L₁ L₂ (.inr q.1), q.2) := by
    dsimp only [BlockLayer.sum]
    rw [Equiv.symm_apply_apply]
    dsimp only [sumOpt]
    cases L₂.outSrc j₂ <;> rfl
  rw [hout]
  cases h : L₂.outSrc j₂ with
  | none => rfl
  | some q =>
    rcases q with ⟨⟨b₂, r₂⟩, s⟩
    have hbo : (L₁.sum L₂).blockOutput x (finSumFinEquiv (.inr b₂))
        (Fin.cast (by simp [BlockLayer.sum]) r₂) =
        L₂.blockOutput (fun i ↦ x (finSumFinEquiv (.inr i))) b₂ r₂ :=
      blockOutput_sum_inr_core L₁ L₂ x
        (finSumFinEquiv.symm (finSumFinEquiv (.inr b₂))) b₂
        (Equiv.symm_apply_apply _ _) _ r₂ (Fin.val_cast _ _)
    cases s with
    | false => exact hbo
    | true => exact congrArg Neg.neg hbo

/-- `k`-fold parallel replication of a `BlockLayer` indexed by `mixedRadixEquiv`. -/
def BlockLayer.replicate (k : ℕ) {n m : ℕ} (L : BlockLayer n m) :
    BlockLayer (k * n) (k * m) where
  numBlocks := k * L.numBlocks
  inDim b := L.inDim ((mixedRadixEquiv k L.numBlocks).symm b).2
  outDim b := L.outDim ((mixedRadixEquiv k L.numBlocks).symm b).2
  mat b := L.mat ((mixedRadixEquiv k L.numBlocks).symm b).2
  inSrc p :=
    let q := (mixedRadixEquiv k L.numBlocks).symm p.1
    (L.inSrc ⟨q.2, p.2⟩).map fun t ↦ (mixedRadixEquiv k n (q.1, t.1), t.2)
  inNoDup p₁ p₂ i s₁ s₂ h₁ h₂ := by
    rcases p₁ with ⟨b₁, r₁⟩; rcases p₂ with ⟨b₂, r₂⟩
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨a₁, u₁, hw₁, hi₁, _⟩; rcases h₂ with ⟨a₂, u₂, hw₂, hi₂, _⟩
    have heq := (mixedRadixEquiv k n).injective (hi₁.trans hi₂.symm)
    have ha : a₁ = a₂ := (Prod.mk.inj heq).2; subst ha
    have hp := L.inNoDup _ _ a₁ u₁ u₂ hw₁ hw₂
    have hb : b₁ = b₂ := (mixedRadixEquiv k L.numBlocks).symm.injective
      (Prod.ext (Prod.mk.inj heq).1 (Sigma.mk.inj_iff.mp hp).1)
    subst hb; have hr : r₁ = r₂ := eq_of_heq (Sigma.mk.inj_iff.mp hp).2; subst hr; rfl
  outSrc j :=
    let p := (mixedRadixEquiv k m).symm j
    (L.outSrc p.2).map fun t ↦
      (⟨mixedRadixEquiv k L.numBlocks (p.1, t.1.1), Fin.cast (by simp) t.1.2⟩, t.2)
  outNoDup j₁ j₂ p s₁ s₂ h₁ h₂ := by
    apply (mixedRadixEquiv k m).symm.injective
    generalize hq₁ : (mixedRadixEquiv k m).symm j₁ = q₁ at h₁ ⊢
    generalize hq₂ : (mixedRadixEquiv k m).symm j₂ = q₂ at h₂ ⊢
    rcases q₁ with ⟨a₁, c₁⟩; rcases q₂ with ⟨a₂, c₂⟩
    dsimp only at h₁ h₂
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨b₁, r₁⟩, u₁, hw₁, hp₁, _⟩; rcases h₂ with ⟨⟨b₂, r₂⟩, u₂, hw₂, hp₂, _⟩
    have hsig := hp₁.trans hp₂.symm
    have heq := (mixedRadixEquiv k L.numBlocks).injective (Sigma.mk.inj_iff.mp hsig).1
    have ha : a₁ = a₂ := (Prod.mk.inj heq).1; subst ha
    have hb : b₁ = b₂ := (Prod.mk.inj heq).2; subst hb
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    have hval := congrArg Fin.val h2
    simp only [Fin.val_cast] at hval
    have hr : r₁ = r₂ := Fin.ext hval
    subst hr
    exact Prod.ext rfl (L.outNoDup _ _ ⟨b₁, r₁⟩ u₁ u₂ hw₁ hw₂)

theorem BlockLayer.maxWidth_replicate_le (k : ℕ) {n m : ℕ} (L : BlockLayer n m) :
    (L.replicate k).maxWidth ≤ L.maxWidth :=
  Finset.sup_le fun _ _ ↦
    Finset.le_sup (f := fun b₀ ↦ max (L.inDim b₀) (L.outDim b₀)) (Finset.mem_univ _)

private lemma blockOutput_replicate_core (k : ℕ) {n m : ℕ} (L : BlockLayer n m)
    (x : Fin (k * n) → ℝ) (q : Fin k × Fin L.numBlocks) (a : Fin k) (b₀ : Fin L.numBlocks)
    (hq : q = (a, b₀)) (r : Fin (L.outDim q.2)) (r₀ : Fin (L.outDim b₀)) (hr : r.val = r₀.val) :
    (∑ idx : Fin (L.inDim q.2),
      L.mat q.2 r idx *
        evalOpt ((L.inSrc ⟨q.2, idx⟩).map fun t ↦ (mixedRadixEquiv k n (q.1, t.1), t.2)) x) =
      L.blockOutput (fun i ↦ x (mixedRadixEquiv k n (a, i))) b₀ r₀ := by
  subst hq
  have hreq : r = r₀ := Fin.ext hr; subst hreq
  dsimp only [BlockLayer.blockOutput, BlockLayer.blockInput, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1
  exact evalOpt_map (L.inSrc ⟨b₀, idx⟩) (fun i ↦ mixedRadixEquiv k n (a, i)) x

theorem BlockLayer.eval_replicate (k : ℕ) {n m : ℕ} (L : BlockLayer n m)
    (x : Fin (k * n) → ℝ) (a : Fin k) (j : Fin m) :
    (L.replicate k).eval x (mixedRadixEquiv k m (a, j)) =
      L.eval (fun i ↦ x (mixedRadixEquiv k n (a, i))) j := by
  change evalOpt ((L.replicate k).outSrc (mixedRadixEquiv k m (a, j)))
      (fun p ↦ (L.replicate k).blockOutput x p.1 p.2) =
    evalOpt (L.outSrc j) (fun p ↦ L.blockOutput (fun i ↦ x (mixedRadixEquiv k n (a, i))) p.1 p.2)
  have hout : (L.replicate k).outSrc (mixedRadixEquiv k m (a, j)) =
      (L.outSrc j).map fun t ↦
        (⟨mixedRadixEquiv k L.numBlocks (a, t.1.1),
          Fin.cast (by simp [BlockLayer.replicate]) t.1.2⟩, t.2) := by
    dsimp only [BlockLayer.replicate]
    simp only [Equiv.symm_apply_apply]
    cases L.outSrc j with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff]
      refine ⟨⟨by simp only [Equiv.symm_apply_apply], ?_⟩, trivial⟩
      exact (by rintro n _ rfl ⟨v, hv⟩ ⟨v', hv'⟩ rfl; rfl :
        ∀ {n₁ n₂ : ℕ}, n₁ = n₂ → ∀ (x : Fin n₁) (y : Fin n₂), x.val = y.val → HEq x y)
        (by simp) _ _ rfl
  rw [hout]
  cases h : L.outSrc j with
  | none => rfl
  | some t =>
    rcases t with ⟨⟨b₀, r₀⟩, s⟩
    have hbo : (L.replicate k).blockOutput x (mixedRadixEquiv k L.numBlocks (a, b₀))
        (Fin.cast (by simp [BlockLayer.replicate]) r₀) =
        L.blockOutput (fun i ↦ x (mixedRadixEquiv k n (a, i))) b₀ r₀ :=
      blockOutput_replicate_core k L x
        ((mixedRadixEquiv k L.numBlocks).symm (mixedRadixEquiv k L.numBlocks (a, b₀))) a b₀
        (Equiv.symm_apply_apply _ _) _ r₀ (Fin.val_cast _ _)
    cases s with
    | false => exact hbo
    | true => exact congrArg Neg.neg hbo

/-! ### 4. Sequential Layered Circuits (`LayeredCircuit`) -/

/-- A sequential layered circuit of independent real block layers separated by non-duplicating
monomial wiring. -/
inductive LayeredCircuit : ℕ → ℕ → Type
  | nil {n m : ℕ} (w : MonomialWiring n m) : LayeredCircuit n m
  | cons {n k m : ℕ} (layer : BlockLayer n k) (rest : LayeredCircuit k m) : LayeredCircuit n m

/-- Number of block-linear layers in a `LayeredCircuit`. -/
def LayeredCircuit.depth : {n m : ℕ} → LayeredCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + rest.depth

/-- Maximum real block width over all layers in a `LayeredCircuit`. -/
def LayeredCircuit.width : {n m : ℕ} → LayeredCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons layer rest => max layer.maxWidth rest.width

/-- Evaluation of a `LayeredCircuit` on a real input vector. -/
def LayeredCircuit.eval : {n m : ℕ} → LayeredCircuit n m → (Fin n → ℝ) → (Fin m → ℝ)
  | _, _, .nil w, x => w.eval x
  | _, _, .cons layer rest, x => rest.eval (layer.eval x)

@[simp] theorem LayeredCircuit.depth_nil {n m : ℕ} (w : MonomialWiring n m) :
    (LayeredCircuit.nil w).depth = 0 := by rfl

@[simp] theorem LayeredCircuit.depth_cons {n k m : ℕ} (layer : BlockLayer n k)
    (rest : LayeredCircuit k m) : (LayeredCircuit.cons layer rest).depth = 1 + rest.depth := by rfl

@[simp] theorem LayeredCircuit.width_nil {n m : ℕ} (w : MonomialWiring n m) :
    (LayeredCircuit.nil w).width = 0 := by rfl

@[simp] theorem LayeredCircuit.width_cons {n k m : ℕ} (layer : BlockLayer n k)
    (rest : LayeredCircuit k m) :
    (LayeredCircuit.cons layer rest).width = max layer.maxWidth rest.width := by rfl

@[simp] theorem LayeredCircuit.eval_nil {n m : ℕ} (w : MonomialWiring n m) (x : Fin n → ℝ) :
    (LayeredCircuit.nil w).eval x = w.eval x := by rfl

@[simp] theorem LayeredCircuit.eval_cons {n k m : ℕ} (layer : BlockLayer n k)
    (rest : LayeredCircuit k m) (x : Fin n → ℝ) :
    (LayeredCircuit.cons layer rest).eval x = rest.eval (layer.eval x) := by rfl

/-- Lift a single `BlockLayer` to a depth-1 `LayeredCircuit`. -/
def LayeredCircuit.single {n m : ℕ} (L : BlockLayer n m) : LayeredCircuit n m :=
  .cons L (.nil (.id m))

@[simp] theorem LayeredCircuit.depth_single {n m : ℕ} (L : BlockLayer n m) :
    (LayeredCircuit.single L).depth = 1 := by rfl

@[simp] theorem LayeredCircuit.width_single {n m : ℕ} (L : BlockLayer n m) :
    (LayeredCircuit.single L).width = L.maxWidth := by simp [LayeredCircuit.single]

@[simp] theorem LayeredCircuit.eval_single {n m : ℕ} (L : BlockLayer n m) (x : Fin n → ℝ) :
    (LayeredCircuit.single L).eval x = L.eval x := by simp [LayeredCircuit.single]

/-- Absorb pre-circuit monomial wiring without changing circuit depth or width. -/
def LayeredCircuit.precompWiring {n k m : ℕ} (w : MonomialWiring n k) :
    LayeredCircuit k m → LayeredCircuit n m
  | .nil w' => .nil (w'.comp w)
  | .cons layer rest => .cons (layer.precompWiring w) rest

@[simp] theorem LayeredCircuit.depth_precompWiring {n k m : ℕ} (w : MonomialWiring n k)
    (c : LayeredCircuit k m) : (c.precompWiring w).depth = c.depth := by cases c <;> rfl

@[simp] theorem LayeredCircuit.width_precompWiring {n k m : ℕ} (w : MonomialWiring n k)
    (c : LayeredCircuit k m) : (c.precompWiring w).width = c.width := by cases c <;> rfl

@[simp] theorem LayeredCircuit.eval_precompWiring {n k m : ℕ} (w : MonomialWiring n k)
    (c : LayeredCircuit k m) (x : Fin n → ℝ) :
    (c.precompWiring w).eval x = c.eval (w.eval x) := by cases c <;> simp [precompWiring]

/-- Absorb post-circuit monomial wiring without changing circuit depth or width. -/
def LayeredCircuit.postcompWiring {n k m : ℕ} :
    LayeredCircuit n k → MonomialWiring k m → LayeredCircuit n m
  | .nil w', w => .nil (w.comp w')
  | .cons layer rest, w => .cons layer (rest.postcompWiring w)

@[simp] theorem LayeredCircuit.depth_postcompWiring {n k m : ℕ} (c : LayeredCircuit n k)
    (w : MonomialWiring k m) : (c.postcompWiring w).depth = c.depth := by
  induction c with | nil _ => rfl | cons _ _ ih => simp [postcompWiring, ih]

@[simp] theorem LayeredCircuit.width_postcompWiring {n k m : ℕ} (c : LayeredCircuit n k)
    (w : MonomialWiring k m) : (c.postcompWiring w).width = c.width := by
  induction c with | nil _ => rfl | cons _ _ ih => simp [postcompWiring, ih]

@[simp] theorem LayeredCircuit.eval_postcompWiring {n k m : ℕ} (c : LayeredCircuit n k)
    (w : MonomialWiring k m) (x : Fin n → ℝ) :
    (c.postcompWiring w).eval x = w.eval (c.eval x) := by
  induction c with | nil _ => simp [postcompWiring] | cons _ _ ih => simp [postcompWiring, ih]

/-- Reindex input and output dimensions along equalities without changing depth or width. -/
def LayeredCircuit.castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : LayeredCircuit n₁ m₁) : LayeredCircuit n₂ m₂ :=
  (c.precompWiring (MonomialWiring.ofEquiv (finCongr hn))).postcompWiring
    (MonomialWiring.ofEquiv (finCongr hm.symm))

@[simp] theorem LayeredCircuit.depth_castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : LayeredCircuit n₁ m₁) : (c.castDims hn hm).depth = c.depth := by simp [castDims]

@[simp] theorem LayeredCircuit.width_castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : LayeredCircuit n₁ m₁) : (c.castDims hn hm).width = c.width := by simp [castDims]

theorem LayeredCircuit.eval_castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : LayeredCircuit n₁ m₁) (x : Fin n₂ → ℝ) (j : Fin m₂) :
    (c.castDims hn hm).eval x j = c.eval (fun i ↦ x (finCongr hn i)) (finCongr hm.symm j) := by
  simp only [castDims, eval_postcompWiring, eval_precompWiring, MonomialWiring.eval_ofEquiv]
  congr 1

/-- Sequential composition of two layered circuits (absorbing intermediate wiring at zero depth
cost). -/
def LayeredCircuit.comp {n k m : ℕ} :
    LayeredCircuit n k → LayeredCircuit k m → LayeredCircuit n m
  | .nil w, c₂ => c₂.precompWiring w
  | .cons layer rest, c₂ => .cons layer (rest.comp c₂)

@[simp] theorem LayeredCircuit.depth_comp {n k m : ℕ} (c₁ : LayeredCircuit n k)
    (c₂ : LayeredCircuit k m) : (c₁.comp c₂).depth = c₁.depth + c₂.depth := by
  induction c₁ with | nil _ => simp [comp] | cons _ _ ih => simp [comp, ih, Nat.add_assoc]

theorem LayeredCircuit.width_comp_le {n k m : ℕ} (c₁ : LayeredCircuit n k)
    (c₂ : LayeredCircuit k m) : (c₁.comp c₂).width ≤ max c₁.width c₂.width := by
  induction c₁ with
  | nil _ => simp [comp]
  | cons _ _ ih =>
    simp only [comp, width_cons]
    exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (ih c₂)
        (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))

@[simp] theorem LayeredCircuit.eval_comp {n k m : ℕ} (c₁ : LayeredCircuit n k)
    (c₂ : LayeredCircuit k m) (x : Fin n → ℝ) :
    (c₁.comp c₂).eval x = c₂.eval (c₁.eval x) := by
  induction c₁ with | nil _ => simp [comp] | cons _ _ ih => simp [comp, ih]

/-- A depth-`d` identity circuit composed of `d` layers of `1 × 1` identity blocks. -/
def LayeredCircuit.idLayers (n : ℕ) : ℕ → LayeredCircuit n n
  | 0 => .nil (.id n)
  | d + 1 => .cons (.idBlocks n) (idLayers n d)

@[simp] theorem LayeredCircuit.depth_idLayers (n d : ℕ) :
    (LayeredCircuit.idLayers n d).depth = d := by
  induction d with | zero => rfl | succ _ ih => simp [idLayers, ih, Nat.add_comm]

theorem LayeredCircuit.width_idLayers_le (n d : ℕ) :
    (LayeredCircuit.idLayers n d).width ≤ 1 := by
  induction d with
  | zero => simp [idLayers]
  | succ _ ih => exact max_le (BlockLayer.maxWidth_idBlocks_le n) ih

@[simp] theorem LayeredCircuit.eval_idLayers (n d : ℕ) (x : Fin n → ℝ) :
    (LayeredCircuit.idLayers n d).eval x = x := by
  induction d with | zero => simp [idLayers] | succ _ ih => simp [idLayers, ih]

/-- Pad a `LayeredCircuit` with `D - c.depth` identity layers to reach target depth `D`. -/
def LayeredCircuit.padToDepth {n m : ℕ} (c : LayeredCircuit n m) (D : ℕ) :
    LayeredCircuit n m := c.comp (LayeredCircuit.idLayers m (D - c.depth))

theorem LayeredCircuit.depth_padToDepth {n m : ℕ} (c : LayeredCircuit n m) {D : ℕ}
    (h : c.depth ≤ D) : (c.padToDepth D).depth = D := by
  simp [padToDepth, Nat.add_sub_of_le h]

theorem LayeredCircuit.width_padToDepth_le {n m : ℕ} (c : LayeredCircuit n m) (D : ℕ) :
    (c.padToDepth D).width ≤ max c.width 1 :=
  le_trans (width_comp_le _ _)
    (max_le (le_max_left _ _) (le_trans (width_idLayers_le _ _) (le_max_right _ _)))

@[simp] theorem LayeredCircuit.eval_padToDepth {n m : ℕ} (c : LayeredCircuit n m) (D : ℕ)
    (x : Fin n → ℝ) : (c.padToDepth D).eval x = c.eval x := by simp [padToDepth]

/-- Parallel direct sum of two equal-depth `LayeredCircuit`s acting block-diagonally via
`finSumFinEquiv`. -/
def LayeredCircuit.sum {n₁ m₁ n₂ m₂ : ℕ} :
    (c₁ : LayeredCircuit n₁ m₁) → (c₂ : LayeredCircuit n₂ m₂) →
    c₁.depth = c₂.depth → LayeredCircuit (n₁ + n₂) (m₁ + m₂)
  | .nil w₁, .nil w₂, _ => .nil (w₁.sum w₂)
  | .cons L₁ r₁, .cons L₂ r₂, h =>
    .cons (L₁.sum L₂) (r₁.sum r₂ (by simp only [depth_cons] at h; omega))
  | .nil _, .cons _ _, h => absurd h (by simp only [depth_nil, depth_cons]; omega)
  | .cons _ _, .nil _, h => absurd h (by simp only [depth_nil, depth_cons]; omega)

@[simp] theorem LayeredCircuit.depth_sum {n₁ m₁ n₂ m₂ : ℕ} (c₁ : LayeredCircuit n₁ m₁)
    (c₂ : LayeredCircuit n₂ m₂) (h : c₁.depth = c₂.depth) : (c₁.sum c₂ h).depth = c₁.depth := by
  induction c₁ generalizing n₂ m₂ with
  | nil _ =>
    cases c₂ with
    | nil _ => rfl
    | cons _ _ => simp only [depth_nil, depth_cons] at h; omega
  | cons _ _ ih =>
    cases c₂ with
    | nil _ => simp only [depth_nil, depth_cons] at h; omega
    | cons _ _ => simp [sum, ih]

theorem LayeredCircuit.width_sum_le {n₁ m₁ n₂ m₂ : ℕ} (c₁ : LayeredCircuit n₁ m₁)
    (c₂ : LayeredCircuit n₂ m₂) (h : c₁.depth = c₂.depth) :
    (c₁.sum c₂ h).width ≤ max c₁.width c₂.width := by
  induction c₁ generalizing n₂ m₂ with
  | nil _ =>
    cases c₂ with
    | nil _ => simp [sum]
    | cons _ _ => simp only [depth_nil, depth_cons] at h; omega
  | cons L₁ _ ih =>
    cases c₂ with
    | nil _ => simp only [depth_nil, depth_cons] at h; omega
    | cons L₂ r₂ =>
      simp only [sum, width_cons]
      exact max_le
        (le_trans (BlockLayer.maxWidth_sum_le L₁ L₂)
          (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans (le_max_left _ _) (le_max_right _ _))))
        (le_trans (ih r₂ (by simp only [depth_cons] at h; omega))
          (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
            (le_trans (le_max_right _ _) (le_max_right _ _))))

theorem LayeredCircuit.eval_sum_inl {n₁ m₁ n₂ m₂ : ℕ} (c₁ : LayeredCircuit n₁ m₁)
    (c₂ : LayeredCircuit n₂ m₂) (h : c₁.depth = c₂.depth) (x : Fin (n₁ + n₂) → ℝ) (j₁ : Fin m₁) :
    (c₁.sum c₂ h).eval x (finSumFinEquiv (Sum.inl j₁)) =
      c₁.eval (fun i ↦ x (finSumFinEquiv (Sum.inl i))) j₁ := by
  induction c₁ generalizing n₂ m₂ with
  | nil w₁ =>
    cases c₂ with
    | nil w₂ => exact MonomialWiring.eval_sum_inl w₁ w₂ x j₁
    | cons _ _ => simp only [depth_nil, depth_cons] at h; omega
  | cons L₁ _ ih =>
    cases c₂ with
    | nil _ => simp only [depth_nil, depth_cons] at h; omega
    | cons L₂ r₂ =>
      simp only [sum, eval_cons]
      rw [ih r₂ (by simp only [depth_cons] at h; omega)]
      exact congrFun (congrArg _ (funext fun i ↦ BlockLayer.eval_sum_inl L₁ L₂ x i)) j₁

theorem LayeredCircuit.eval_sum_inr {n₁ m₁ n₂ m₂ : ℕ} (c₁ : LayeredCircuit n₁ m₁)
    (c₂ : LayeredCircuit n₂ m₂) (h : c₁.depth = c₂.depth) (x : Fin (n₁ + n₂) → ℝ) (j₂ : Fin m₂) :
    (c₁.sum c₂ h).eval x (finSumFinEquiv (Sum.inr j₂)) =
      c₂.eval (fun i ↦ x (finSumFinEquiv (Sum.inr i))) j₂ := by
  induction c₁ generalizing n₂ m₂ with
  | nil w₁ =>
    cases c₂ with
    | nil w₂ => exact MonomialWiring.eval_sum_inr w₁ w₂ x j₂
    | cons _ _ => simp only [depth_nil, depth_cons] at h; omega
  | cons L₁ _ ih =>
    cases c₂ with
    | nil _ => simp only [depth_nil, depth_cons] at h; omega
    | cons L₂ r₂ =>
      simp only [sum, eval_cons]
      rw [ih r₂ (by simp only [depth_cons] at h; omega)]
      exact congrFun (congrArg _ (funext fun i ↦ BlockLayer.eval_sum_inr L₁ L₂ x i)) j₂

/-- `k`-fold parallel replication of a `LayeredCircuit` on `k` contiguous blocks indexed by
`mixedRadixEquiv`. -/
def LayeredCircuit.parallel (k : ℕ) {n m : ℕ} :
    LayeredCircuit n m → LayeredCircuit (k * n) (k * m)
  | .nil w => .nil (w.replicate k)
  | .cons layer rest => .cons (layer.replicate k) (rest.parallel k)

@[simp] theorem LayeredCircuit.depth_parallel (k : ℕ) {n m : ℕ} (c : LayeredCircuit n m) :
    (c.parallel k).depth = c.depth := by
  induction c with | nil _ => rfl | cons _ _ ih => simp [parallel, ih]

theorem LayeredCircuit.width_parallel_le (k : ℕ) {n m : ℕ} (c : LayeredCircuit n m) :
    (c.parallel k).width ≤ c.width := by
  induction c with
  | nil _ => simp [parallel]
  | cons layer _ ih =>
    simp only [parallel, width_cons]
    exact max_le (le_trans (BlockLayer.maxWidth_replicate_le k layer) (le_max_left _ _))
      (le_trans ih (le_max_right _ _))

theorem LayeredCircuit.eval_parallel (k : ℕ) {n m : ℕ} (c : LayeredCircuit n m)
    (x : Fin (k * n) → ℝ) (a : Fin k) (j : Fin m) :
    (c.parallel k).eval x (mixedRadixEquiv k m (a, j)) =
      c.eval (fun i ↦ x (mixedRadixEquiv k n (a, i))) j := by
  induction c with
  | nil w => exact MonomialWiring.eval_replicate k w x a j
  | cons layer _ ih =>
    simp only [parallel, eval_cons]
    rw [ih]
    exact congrFun (congrArg _ (funext fun i ↦ BlockLayer.eval_replicate k layer x a i)) j

private def directSumListAux {ι : Type*} (dim : ι → ℕ)
    (circ : (a : ι) → LayeredCircuit (dim a) (dim a)) (D : ℕ) :
    (l : List ι) → (∀ a ∈ l, (circ a).depth ≤ D) →
    { c : LayeredCircuit (l.map dim).sum (l.map dim).sum // c.depth = D }
  | [], _ => ⟨LayeredCircuit.idLayers (([].map dim).sum) D, LayeredCircuit.depth_idLayers _ D⟩
  | a :: rest, h =>
    let cHead := (circ a).padToDepth D
    have hHead : cHead.depth = D :=
      LayeredCircuit.depth_padToDepth (circ a) (h a List.mem_cons_self)
    let cTail := directSumListAux dim circ D rest (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    let cSum := (cHead.sum cTail.1 (hHead.trans cTail.2.symm)).castDims (by simp) (by simp)
    ⟨cSum, by simp [cSum, hHead]⟩

/-- Direct sum of a list of square circuits padded to a common depth `D`, acting independently on
each contiguous slice of the concatenated dimension `(l.map dim).sum`. -/
def LayeredCircuit.directSumList {ι : Type*} (dim : ι → ℕ)
    (circ : (a : ι) → LayeredCircuit (dim a) (dim a)) (D : ℕ)
    (l : List ι) (h : ∀ a ∈ l, (circ a).depth ≤ D) :
    LayeredCircuit (l.map dim).sum (l.map dim).sum :=
  (directSumListAux dim circ D l h).1

@[simp]
theorem LayeredCircuit.depth_directSumList {ι : Type*} (dim : ι → ℕ)
    (circ : (a : ι) → LayeredCircuit (dim a) (dim a)) (D : ℕ)
    (l : List ι) (h : ∀ a ∈ l, (circ a).depth ≤ D) :
    (LayeredCircuit.directSumList dim circ D l h).depth = D :=
  (directSumListAux dim circ D l h).2

theorem LayeredCircuit.width_directSumList_le {ι : Type*} (dim : ι → ℕ)
    (circ : (a : ι) → LayeredCircuit (dim a) (dim a)) (D W : ℕ)
    (l : List ι) (h : ∀ a ∈ l, (circ a).depth ≤ D) (hW : ∀ a ∈ l, (circ a).width ≤ W) :
    (LayeredCircuit.directSumList dim circ D l h).width ≤ max W 1 := by
  induction l with
  | nil => exact le_trans (width_idLayers_le _ D) (le_max_right W 1)
  | cons a rest ih =>
    dsimp [directSumList, directSumListAux]
    rw [width_castDims]
    refine le_trans (width_sum_le _ _ _) (max_le ?_ ?_)
    · exact le_trans (width_padToDepth_le (circ a) D)
        (max_le (le_trans (hW a List.mem_cons_self) (le_max_left W 1)) (le_max_right W 1))
    · exact ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hW b (List.mem_cons_of_mem a hb))

/-- Offset of slice `i` in the concatenated list dimension `(l.map dim).sum`. -/
def sliceOffset {ι : Type*} (l : List ι) (dim : ι → ℕ) (i : ℕ) : ℕ :=
  ((l.take i).map dim).sum

theorem sliceOffset_def {ι : Type*} (l : List ι) (dim : ι → ℕ) (i : ℕ) :
    sliceOffset l dim i = ((l.take i).map dim).sum := by
  rfl

theorem sliceOffset_add_lt {ι : Type*} (l : List ι) (dim : ι → ℕ)
    (i : Fin l.length) (j : Fin (dim l[i])) :
    sliceOffset l dim i.val + j.val < (l.map dim).sum := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [sliceOffset, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.map_cons, List.sum_cons] at j ⊢
      exact lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
    | succ i' =>
      have h' := ih ⟨i', Nat.lt_of_succ_lt_succ hi⟩ j
      simp only [sliceOffset, List.take_succ_cons, List.map_cons, List.sum_cons] at h' ⊢
      omega

theorem LayeredCircuit.eval_directSumList_slice {ι : Type*} (dim : ι → ℕ)
    (circ : (a : ι) → LayeredCircuit (dim a) (dim a)) (D : ℕ)
    (l : List ι) (h : ∀ a ∈ l, (circ a).depth ≤ D)
    (x : Fin (l.map dim).sum → ℝ) (i : Fin l.length) (j : Fin (dim l[i])) :
    (LayeredCircuit.directSumList dim circ D l h).eval x
        ⟨sliceOffset l dim i.val + j.val, sliceOffset_add_lt l dim i j⟩ =
      (circ l[i]).eval
        (fun k ↦ x ⟨sliceOffset l dim i.val + k.val, sliceOffset_add_lt l dim i k⟩) j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      dsimp [directSumList, directSumListAux]
      rw [eval_castDims]
      have hdim : dim a + (rest.map dim).sum = ((a :: rest).map dim).sum := by simp
      have hj : finCongr hdim.symm
          ⟨sliceOffset (a :: rest) dim 0 + j.val, sliceOffset_add_lt (a :: rest) dim ⟨0, hi⟩ j⟩ =
          finSumFinEquiv (Sum.inl j) := by
        ext; rw [finSumFinEquiv_apply_left]; simp [sliceOffset]; rfl
      rw [hj, eval_sum_inl, eval_padToDepth]
      congr 1; ext k; congr 1; ext
      rw [finSumFinEquiv_apply_left]; simp [sliceOffset]
    | succ i' =>
      let iFin : Fin rest.length := ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      let jTail : Fin ((rest.map dim).sum) :=
        ⟨sliceOffset rest dim i' + j.val, sliceOffset_add_lt rest dim iFin j⟩
      dsimp [directSumList, directSumListAux]
      rw [eval_castDims]
      have hdim : dim a + (rest.map dim).sum = ((a :: rest).map dim).sum := by simp
      have hj : finCongr hdim.symm
          ⟨sliceOffset (a :: rest) dim (i' + 1) + j.val,
            sliceOffset_add_lt (a :: rest) dim ⟨i' + 1, hi⟩ j⟩ =
          finSumFinEquiv (Sum.inr jTail) := by
        ext; rw [finSumFinEquiv_apply_right]; simp [jTail, sliceOffset, Nat.add_assoc]
      rw [hj, eval_sum_inr]
      have hrec := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
        (fun k ↦ x (finCongr hdim (finSumFinEquiv (Sum.inr k)))) iFin j
      dsimp only [directSumList] at hrec
      dsimp only [jTail]
      rw [hrec]
      congr 1; ext k; congr 1; ext
      rw [finSumFinEquiv_apply_right]; simp [iFin, sliceOffset, Nat.add_assoc]

/-! ### 5. Real Matrix Embeddings of Complex and Conjugate-Linear Maps -/

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    (∑ c : Fin (2 * n), f c) =
      ∑ j : Fin n, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  have heq : (∑ c : Fin (2 * n), f c) =
      ∑ p : Fin n × Fin 2, f ((unpackIndexEquiv n).symm p) :=
    Fintype.sum_equiv (unpackIndexEquiv n) _ _ fun c ↦ by simp
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]; rfl

/-- The `2m × 2n` real matrix representing a complex-linear map `z ↦ M *ᵥ z` in packed real
coordinates. -/
def complexToRealMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) ℝ :=
  Matrix.of fun r c ↦
    let z := M ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩
    if r.val % 2 = 0 then (if c.val % 2 = 0 then z.re else -z.im)
    else (if c.val % 2 = 0 then z.im else z.re)

/-- The `2m × 2n` real matrix representing a conjugate-linear map `z ↦ A *ᵥ z + B *ᵥ (star z)` in
packed real coordinates. -/
def conjLinearToRealMatrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * n)) ℝ :=
  Matrix.of fun r c ↦
    let a := A ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩
    let b := B ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩
    if r.val % 2 = 0 then (if c.val % 2 = 0 then a.re + b.re else b.im - a.im)
    else (if c.val % 2 = 0 then a.im + b.im else a.re - b.re)

theorem complexToRealMatrix_eq_conjLinearToRealMatrix_zero {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    complexToRealMatrix M = conjLinearToRealMatrix M 0 := by
  ext r c; dsimp [complexToRealMatrix, conjLinearToRealMatrix]; split_ifs <;> simp

/-- Exact action of `conjLinearToRealMatrix A B` on unpacked complex vectors:
`P ((conjLinearToRealMatrix A B) *ᵥ P⁻¹ z) = A *ᵥ z + B *ᵥ (star z)`. -/
theorem packSignal_conjLinearToRealMatrix_mulVec {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) :
    packSignal ((conjLinearToRealMatrix A B).mulVec (unpackSignal z)) =
      A.mulVec z + B.mulVec (star z) := by
  ext i
  apply Complex.ext
  · rw [packSignal_re, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec,
      dotProduct, dotProduct, dotProduct, sum_fin_two_mul, Complex.add_re, Complex.re_sum,
      Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : (2 * j.val) % 2 = 0 := by omega
    have h2 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hi0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin m) = i := by ext; dsimp; omega
    have hj0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := by ext; dsimp; omega
    have hj1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := by ext; dsimp; omega
    simp only [conjLinearToRealMatrix, Matrix.of_apply, unpackSignal_even, unpackSignal_odd,
      h0, h1, h2, ↓reduceIte, hi0, hj0, hj1, Pi.star_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  · rw [packSignal_im, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec,
      dotProduct, dotProduct, dotProduct, sum_fin_two_mul, Complex.add_im, Complex.im_sum,
      Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have h1 : (2 * j.val) % 2 = 0 := by omega
    have h2 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hi0 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin m) = i := by ext; dsimp; omega
    have hj0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := by ext; dsimp; omega
    have hj1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := by ext; dsimp; omega
    simp only [conjLinearToRealMatrix, Matrix.of_apply, unpackSignal_even, unpackSignal_odd,
      h0, h1, h2, ↓reduceIte, hi0, hj0, hj1, Pi.star_apply, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring

/-- Exact action of `complexToRealMatrix M` on unpacked complex vectors:
`P ((complexToRealMatrix M) *ᵥ P⁻¹ z) = M *ᵥ z`. -/
theorem packSignal_complexToRealMatrix_mulVec {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) :
    packSignal ((complexToRealMatrix M).mulVec (unpackSignal z)) = M.mulVec z := by
  rw [complexToRealMatrix_eq_conjLinearToRealMatrix_zero,
    packSignal_conjLinearToRealMatrix_mulVec, Matrix.zero_mulVec, add_zero]


end Papers.arxiv_2609_29119
