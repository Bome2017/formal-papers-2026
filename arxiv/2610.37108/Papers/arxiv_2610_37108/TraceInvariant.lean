module

/- Source paper attribution (adapted work):
   Adapted from Takuma Imamura (https://arxiv.org/abs/2610.37108v1); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2610_37108/README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2610_37108.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# The Trace Invariant and Infinite Trace $\mathbf{BMI}$-Algebra $\mathcal{A}_{\mathbf{BMI}}$

This module formalizes the trace invariant $\mathrm{Tr}_x$ and the infinite $\mathbf{BMI}$-algebra
$\mathcal{A}_{\mathbf{BMI}}$ from Takuma Imamura, *Finite $\mathbf{BM}$--algebras and fixed-point
combinators*: desynchronized tail equivalence $\sim_{\mathrm{tail}}$ (`CombinatoryLogic.TailEquiv`),
quotient traces `CombinatoryLogic.QTrace` with shifts `CombinatoryLogic.shiftSeq` and
`CombinatoryLogic.shiftQ`, normal terms `CombinatoryLogic.NTerm`, leftmost-innermost reduction
(`CombinatoryLogic.BMITerm.liStep?`, `CombinatoryLogic.BMITerm.liStepInfo`), $\mathbf{M}$-step
indices `CombinatoryLogic.BMITerm.mStepIndex` and $x$-traces `CombinatoryLogic.BMITerm.trace`, and
the trace algebra `CombinatoryLogic.ABMI` with `CombinatoryLogic.traceInv` ($\mathrm{Tr}_x$) and
`CombinatoryLogic.mulABMI` ($\star_x$), proving multiplicativity, the $\mathbf{BMI}$-algebra laws,
and $=_w$-invariance.

## Main declarations

- `CombinatoryLogic.TailEquiv`, `CombinatoryLogic.tailSetoid`, `CombinatoryLogic.QTrace`,
  `CombinatoryLogic.shiftSeq`, `CombinatoryLogic.shiftQ`,
  `CombinatoryLogic.not_tailEquiv_shiftSeq_of_bounded`,
  `CombinatoryLogic.shiftQ_constZero_ne_self`: tail equivalence, quotient traces, and shifts.
- `CombinatoryLogic.BMITerm.countVar`, `CombinatoryLogic.BMITerm.IsRootRedex`,
  `CombinatoryLogic.BMITerm.IsNormal`, `CombinatoryLogic.NTerm`: variable counts and normal terms.
- `CombinatoryLogic.BMITerm.liStep?`, `CombinatoryLogic.BMITerm.liStepInfo`,
  `CombinatoryLogic.BMITerm.LIStep`, `CombinatoryLogic.BMITerm.liIterate`,
  `CombinatoryLogic.BMITerm.HasLINormal`, `CombinatoryLogic.BMITerm.mStepIndex`,
  `CombinatoryLogic.BMITerm.trace`: leftmost-innermost reduction and $x$-traces.
- `CombinatoryLogic.ABMI`, `CombinatoryLogic.traceInv`, `CombinatoryLogic.mulABMI`,
  `CombinatoryLogic.ABMI.instBMIAlgebra`, `CombinatoryLogic.traceInv_mul`,
  `CombinatoryLogic.traceInv_eq_of_weakEq`, `CombinatoryLogic.traceInvHom`: the trace algebra
  $\mathcal{A}_{\mathbf{BMI}}$ and trace invariant $\mathrm{Tr}_x$.

## Source correspondence

Corresponds to `main.tex`:

- `\label{sec:trace-invariant-revisited}`: `CombinatoryLogic.TailEquiv`,
  `CombinatoryLogic.QTrace`, `CombinatoryLogic.shiftSeq`, `CombinatoryLogic.shiftQ`,
  `CombinatoryLogic.BMITerm.countVar`, `CombinatoryLogic.BMITerm.IsNormal`,
  `CombinatoryLogic.NTerm`, `CombinatoryLogic.BMITerm.liStep?`,
  `CombinatoryLogic.BMITerm.liStepInfo`, `CombinatoryLogic.BMITerm.LIStep`,
  `CombinatoryLogic.BMITerm.mStepIndex`, `CombinatoryLogic.BMITerm.trace`,
  `CombinatoryLogic.ABMI`, `CombinatoryLogic.traceInv`, `CombinatoryLogic.mulABMI`,
  `CombinatoryLogic.ABMI.instBMIAlgebra`, `CombinatoryLogic.traceInv_mul`,
  `CombinatoryLogic.traceInv_eq_of_weakEq`, `CombinatoryLogic.traceInvHom`,
  `CombinatoryLogic.traceInv_mComb_mul_mComb`, `CombinatoryLogic.shiftQ_constZero_ne_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

/-! ### Tail equivalence and shift operators on trace sequences -/

/-- Tail equivalence $\alpha \sim_{\mathrm{tail}} \beta$ on
$(\mathbb{N} \times \mathbb{N})^{\mathbb{N}}$: there exist $i, j \in \mathbb{N}$ such that
$\alpha_{i + k} = \beta_{j + k}$ for all $k \in \mathbb{N}$. -/
def TailEquiv (α β : ℕ → ℕ × ℕ) : Prop := ∃ i j : ℕ, ∀ k : ℕ, α (i + k) = β (j + k)
theorem tailEquiv_def (α β : ℕ → ℕ × ℕ) :
    TailEquiv α β = ∃ i j : ℕ, ∀ k : ℕ, α (i + k) = β (j + k) := rfl
@[simp, grind =] theorem tailEquiv_iff {α β : ℕ → ℕ × ℕ} :
    TailEquiv α β ↔ ∃ i j : ℕ, ∀ k : ℕ, α (i + k) = β (j + k) := Iff.rfl

/-- Reflexivity of `TailEquiv`. -/
@[refl] theorem TailEquiv.refl (α : ℕ → ℕ × ℕ) : TailEquiv α α := ⟨0, 0, fun _ ↦ rfl⟩
/-- Symmetry of `TailEquiv`. -/
@[symm] theorem TailEquiv.symm {α β : ℕ → ℕ × ℕ} (h : TailEquiv α β) : TailEquiv β α :=
  let ⟨i, j, h⟩ := h; ⟨j, i, fun k ↦ (h k).symm⟩
/-- Transitivity of `TailEquiv`. -/
@[trans] theorem TailEquiv.trans {α β γ : ℕ → ℕ × ℕ} (h₁ : TailEquiv α β) (h₂ : TailEquiv β γ) :
    TailEquiv α γ := by
  rcases h₁ with ⟨i₁, j₁, h₁⟩; rcases h₂ with ⟨i₂, j₂, h₂⟩
  refine ⟨i₁ + i₂, j₂ + j₁, fun k ↦ ?_⟩
  rw [Nat.add_assoc, h₁ (i₂ + k), Nat.add_left_comm, h₂ (j₁ + k), ← Nat.add_assoc]

/-- `TailEquiv` is an equivalence relation on `ℕ → ℕ × ℕ`. -/
theorem equivalence_tailEquiv : Equivalence TailEquiv :=
  ⟨TailEquiv.refl, TailEquiv.symm, TailEquiv.trans⟩
/-- Dropping a finite prefix of length $d$ yields a tail-equivalent sequence. -/
theorem tailEquiv_add_left (α : ℕ → ℕ × ℕ) (d : ℕ) : TailEquiv (fun k ↦ α (d + k)) α :=
  ⟨0, d, fun k ↦ by rw [Nat.zero_add]⟩
/-- The setoid on `ℕ → ℕ × ℕ` induced by tail equivalence `TailEquiv`. -/
def tailSetoid : Setoid (ℕ → ℕ × ℕ) := ⟨TailEquiv, equivalence_tailEquiv⟩
@[simp, grind =]
theorem tailSetoid_rel_iff {α β : ℕ → ℕ × ℕ} : tailSetoid.r α β ↔ TailEquiv α β := Iff.rfl

/-- The quotient $(\mathbb{N} \times \mathbb{N})^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$ of trace
sequences modulo tail equivalence. -/
def QTrace : Type := Quotient tailSetoid

namespace QTrace

/-- Canonical quotient projection $(\mathbb{N} \times \mathbb{N})^{\mathbb{N}} \to \mathrm{QTrace}$.
-/
def mk (α : ℕ → ℕ × ℕ) : QTrace := Quotient.mk tailSetoid α
theorem mk_def (α : ℕ → ℕ × ℕ) : mk α = Quotient.mk tailSetoid α := rfl
/-- Quotient induction principle for `QTrace`. -/
theorem ind {p : QTrace → Prop} (h : ∀ α : ℕ → ℕ × ℕ, p (mk α)) (q : QTrace) : p q :=
  Quotient.ind h q
/-- Surjectivity of `QTrace.mk`. -/
theorem surjective_mk : Function.Surjective mk := Quotient.mk_surjective
@[simp, grind =] theorem mk_eq_mk_iff {α β : ℕ → ℕ × ℕ} : mk α = mk β ↔ TailEquiv α β :=
  Quotient.eq (r := tailSetoid)
/-- The constant-zero trace class $[((0, 0))_{i \in \mathbb{N}}] \in \mathrm{QTrace}$. -/
def constZero : QTrace := mk fun _ ↦ (0, 0)
theorem constZero_def : constZero = mk fun _ ↦ (0, 0) := rfl
/-- `QTrace` is nonempty, witnessed by `QTrace.constZero`. -/
instance instNonempty : Nonempty QTrace := ⟨constZero⟩

end QTrace

/-- Sequence-level shift operator $\mathcal{S}_c : (\mathbb{N} \times \mathbb{N})^{\mathbb{N}} \to
(\mathbb{N} \times \mathbb{N})^{\mathbb{N}}$ adding $c$ to every first coordinate. -/
def shiftSeq (c : ℕ) (α : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ := fun i ↦ ((α i).1 + c, (α i).2)
theorem shiftSeq_def (c : ℕ) (α : ℕ → ℕ × ℕ) :
    shiftSeq c α = fun i ↦ ((α i).1 + c, (α i).2) := rfl
@[simp, grind =] theorem shiftSeq_apply (c : ℕ) (α : ℕ → ℕ × ℕ) (i : ℕ) :
    shiftSeq c α i = ((α i).1 + c, (α i).2) := rfl
@[simp, grind =] theorem shiftSeq_zero (α : ℕ → ℕ × ℕ) : shiftSeq 0 α = α := by
  funext i; simp [shiftSeq]

/-- Additive action law $\mathcal{S}_{c_1}(\mathcal{S}_{c_2}(\alpha)) =
\mathcal{S}_{c_1 + c_2}(\alpha)$. -/
theorem shiftSeq_add (c₁ c₂ : ℕ) (α : ℕ → ℕ × ℕ) :
    shiftSeq c₁ (shiftSeq c₂ α) = shiftSeq (c₁ + c₂) α := by
  funext i; ext <;> simp [Nat.add_assoc, Nat.add_comm c₁ c₂]
/-- Sequence shift `shiftSeq c` preserves `TailEquiv`. -/
theorem TailEquiv.shiftSeq (c : ℕ) {α β : ℕ → ℕ × ℕ} (h : TailEquiv α β) :
    TailEquiv (CombinatoryLogic.shiftSeq c α) (CombinatoryLogic.shiftSeq c β) := by
  rcases h with ⟨i, j, h⟩; exact ⟨i, j, fun k ↦ by simp [h k]⟩
/-- Coordinatewise characterization of `TailEquiv (shiftSeq r α) β`. -/
theorem tailEquiv_shiftSeq_iff {r : ℕ} {α β : ℕ → ℕ × ℕ} :
    TailEquiv (shiftSeq r α) β ↔
      ∃ i j : ℕ, ∀ k : ℕ, (α (i + k)).1 + r = (β (j + k)).1 ∧ (α (i + k)).2 = (β (j + k)).2 := by
  simp [TailEquiv, Prod.ext_iff]

/-- No trace sequence whose first coordinates are eventually bounded above can be tail-equivalent
to a nontrivial shift `shiftSeq r α` ($r > 0$) of itself. -/
theorem not_tailEquiv_shiftSeq_of_bounded {r K B : ℕ} {α : ℕ → ℕ × ℕ}
    (hr : 0 < r) (hB : ∀ i ≥ K, (α i).1 ≤ B) : ¬ TailEquiv (shiftSeq r α) α := by
  rw [tailEquiv_shiftSeq_iff]; rintro ⟨i, j, h⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨d, _, rfl⟩ : ∃ d > 0, j = i + d := ⟨j - i, by omega, by omega⟩
    have hiter : ∀ m : ℕ, (α (i + K + m * d)).1 = (α (i + K)).1 + m * r := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := (h (K + m * d)).1
        rw [show i + d + (K + m * d) = i + K + (m + 1) * d by rw [Nat.succ_mul]; omega,
          show i + (K + m * d) = i + K + m * d by omega] at hstep
        rw [← hstep, ih, Nat.succ_mul m r]; omega
    have hbound := hB (i + K + (B + 1) * d) (by omega)
    have hmul := Nat.le_mul_of_pos_right (B + 1) hr
    rw [hiter (B + 1)] at hbound; omega
  · have := (h 0).1; omega
  · obtain ⟨d, _, rfl⟩ : ∃ d > 0, i = j + d := ⟨i - j, by omega, by omega⟩
    have hiter : ∀ m : ℕ, (α (j + K)).1 = (α (j + K + m * d)).1 + m * r := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := (h (K + m * d)).1
        rw [show j + d + (K + m * d) = j + K + (m + 1) * d by rw [Nat.succ_mul]; omega,
          show j + (K + m * d) = j + K + m * d by omega] at hstep
        rw [ih, ← hstep, Nat.succ_mul m r]; omega
    let M := (α (j + K)).1 + 1
    have hM := hiter M; have hmul := Nat.le_mul_of_pos_right M hr; omega

/-- No trace sequence whose second coordinate is eventually strictly increasing can be
tail-equivalent to a nontrivial shift `shiftSeq r α` ($r > 0$) of itself. -/
theorem not_tailEquiv_shiftSeq_of_eventually_strictMono_snd {r K : ℕ} {α : ℕ → ℕ × ℕ}
    (hr : 0 < r) (hmono : ∀ m n : ℕ, K ≤ m → m < n → (α m).2 < (α n).2) :
    ¬ TailEquiv (shiftSeq r α) α := by
  rw [tailEquiv_shiftSeq_iff]; rintro ⟨i, j, h⟩; have hsnd := (h K).2
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hsnd (ne_of_lt (hmono (i + K) (j + K) (by omega) (by omega)))
    · rfl
    · exact absurd hsnd (ne_of_gt (hmono (j + K) (i + K) (by omega) (by omega)))
  subst hij; have := (h K).1; omega
/-- Quotient shift operator $\mathcal{S}_c : \mathrm{QTrace} \to \mathrm{QTrace}$ induced by
`shiftSeq c`. -/
def shiftQ (c : ℕ) : QTrace → QTrace := Quotient.map (shiftSeq c) fun _ _ h ↦ h.shiftSeq c
@[simp, grind =]
theorem shiftQ_mk (c : ℕ) (α : ℕ → ℕ × ℕ) : shiftQ c (QTrace.mk α) = QTrace.mk (shiftSeq c α) := rfl
@[simp, grind =] theorem shiftQ_zero (q : QTrace) : shiftQ 0 q = q :=
  QTrace.ind (p := fun q ↦ shiftQ 0 q = q) (fun α ↦ by rw [shiftQ_mk, shiftSeq_zero]) q
/-- Additive action law $\mathcal{S}_{c_1}(\mathcal{S}_{c_2}(q)) = \mathcal{S}_{c_1 + c_2}(q)$ on
`QTrace`. -/
theorem shiftQ_add (c₁ c₂ : ℕ) (q : QTrace) : shiftQ c₁ (shiftQ c₂ q) = shiftQ (c₁ + c₂) q :=
  QTrace.ind (p := fun q ↦ shiftQ c₁ (shiftQ c₂ q) = shiftQ (c₁ + c₂) q)
    (fun α ↦ by simp [shiftSeq_add]) q
/-- For every $c > 0$, shifting the constant-zero trace class produces a distinct equivalence
class: $\mathcal{S}_c([((0, 0))_{i \in \mathbb{N}}]) \neq [((0, 0))_{i \in \mathbb{N}}]$. -/
theorem shiftQ_constZero_ne_self {c : ℕ} (hc : 0 < c) :
    shiftQ c QTrace.constZero ≠ QTrace.constZero := by
  simp only [ne_eq, QTrace.constZero_def, shiftQ_mk, QTrace.mk_eq_mk_iff]
  exact not_tailEquiv_shiftSeq_of_bounded (K := 0) (B := 0) hc fun _ _ ↦ le_rfl

/-! ### Variable occurrence counts, normal terms, and leftmost-innermost reduction -/

namespace BMITerm

section Countable

private def encodeTerm {V : Type*} : BMITerm V → List (V ⊕ Fin 4)
  | .var x => [Sum.inl x] | .bConst => [Sum.inr 0] | .mConst => [Sum.inr 1] | .iConst => [Sum.inr 2]
  | .app u v => Sum.inr 3 :: (encodeTerm u ++ encodeTerm v)
private lemma encodeTerm_append_inj {V : Type*} (t₁ : BMITerm V) :
    ∀ (t₂ : BMITerm V) (r₁ r₂ : List (V ⊕ Fin 4)),
      encodeTerm t₁ ++ r₁ = encodeTerm t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  induction t₁ with
  | var x =>
    intro t₂ r₁ r₂ h; cases t₂ <;> simp only [encodeTerm, List.cons_append, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg var h.1, h.2⟩
  | bConst | mConst | iConst =>
    intro t₂ r₁ r₂ h; cases t₂ <;> simp only [encodeTerm, List.cons_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    exact ⟨rfl, h⟩
  | app u₁ v₁ ihu ihv =>
    intro t₂ r₁ r₂ h; cases t₂ with
    | var _ | bConst | mConst | iConst => simp [encodeTerm] at h
    | app u₂ v₂ =>
      simp only [encodeTerm, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      rcases ihu u₂ _ _ h with ⟨rfl, hv⟩; rcases ihv v₂ r₁ r₂ hv with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
/-- `BMITerm V` is countable whenever the variable type `V` is countable. -/
instance instCountable {V : Type*} [Countable V] : Countable (BMITerm V) :=
  Function.Injective.countable (f := @encodeTerm V) fun t₁ t₂ h ↦
    (encodeTerm_append_inj t₁ t₂ [] [] (by simp [h])).1
end Countable

section CountVar

variable {V : Type*} [DecidableEq V]

/-- Number of syntactic occurrences $|t|_x$ of a variable symbol $x \in V$ in a $\mathbf{BMI}$-term
$t$. -/
def countVar (x : V) : BMITerm V → ℕ
  | .var y => if y = x then 1 else 0
  | .bConst | .mConst | .iConst => 0
  | .app u v => u.countVar x + v.countVar x
theorem countVar_var (x y : V) : (var y).countVar x = if y = x then 1 else 0 := rfl
@[simp, grind =] theorem countVar_var_self (x : V) : (var x).countVar x = 1 := by simp [countVar]
@[simp, grind =] theorem countVar_var_of_ne {x y : V} (h : y ≠ x) : (var y).countVar x = 0 := by
  simp [countVar, h]
@[simp, grind =] theorem countVar_bConst (x : V) : (bConst : BMITerm V).countVar x = 0 := rfl
@[simp, grind =] theorem countVar_mConst (x : V) : (mConst : BMITerm V).countVar x = 0 := rfl
@[simp, grind =] theorem countVar_iConst (x : V) : (iConst : BMITerm V).countVar x = 0 := rfl
@[simp, grind =] theorem countVar_mul (x : V) (u v : BMITerm V) :
    (u * v).countVar x = u.countVar x + v.countVar x := rfl
@[simp, grind =] theorem countVar_iterMulLeft (x : V) (u : BMITerm V) (n : ℕ) (v : BMITerm V) :
    (iterMulLeft u n v).countVar x = n * u.countVar x + v.countVar x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterMulLeft_succ, countVar_mul, ih, Nat.succ_mul]; omega
@[simp, grind =] theorem countVar_castEmpty (x : V) (t : BMITerm Empty) :
    (t.castEmpty : BMITerm V).countVar x = 0 := by
  induction t with
  | var y => exact y.elim
  | bConst | mConst | iConst => rfl
  | app u v ihu ihv => simp [ihu, ihv]
/-- One-step weak reduction never decreases variable occurrence counts $|t|_x$. -/
theorem countVar_le_of_weakStep (x : V) {u v : BMITerm V} (h : WeakStep u v) :
    u.countVar x ≤ v.countVar x := by
  induction h with
  | stepB a b c => simp [Nat.add_assoc]
  | stepM a | stepI a => simp
  | appLeft _ ih | appRight _ ih => simp only [countVar_mul]; omega
/-- Multi-step weak reduction never decreases variable occurrence counts $|t|_x$. -/
theorem countVar_le_of_weakRed (x : V) {u v : BMITerm V} (h : WeakRed u v) :
    u.countVar x ≤ v.countVar x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (countVar_le_of_weakStep x hs)

end CountVar

section NormalAndLIStep

variable {V : Type*}

/-- Predicate asserting that a $\mathbf{BMI}$-term is a root weak redex $\mathbf{M}u$,
$\mathbf{I}u$, or $((\mathbf{B}u)v)w$. -/
def IsRootRedex : BMITerm V → Prop
  | .app .mConst _ | .app .iConst _ | .app (.app (.app .bConst _) _) _ => True
  | _ => False
/-- Decidability of `BMITerm.IsRootRedex`. -/
instance instDecidablePredIsRootRedex : DecidablePred (@IsRootRedex V)
  | .app .mConst _ | .app .iConst _ | .app (.app (.app .bConst _) _) _ => isTrue trivial
  | .var _ | .bConst | .mConst | .iConst | .app (.var _) _ | .app .bConst _
  | .app (.app (.var _) _) _ | .app (.app .bConst _) _ | .app (.app .mConst _) _
  | .app (.app .iConst _) _ | .app (.app (.app (.var _) _) _) _ | .app (.app (.app .mConst _) _) _
  | .app (.app (.app .iConst _) _) _ | .app (.app (.app (.app _ _) _) _) _ => isFalse not_false
@[simp] theorem not_isRootRedex_var (x : V) : ¬ (var x).IsRootRedex := not_false
@[simp] theorem not_isRootRedex_bConst : ¬ (bConst : BMITerm V).IsRootRedex := not_false
@[simp] theorem not_isRootRedex_mConst : ¬ (mConst : BMITerm V).IsRootRedex := not_false
@[simp] theorem not_isRootRedex_iConst : ¬ (iConst : BMITerm V).IsRootRedex := not_false
@[simp] theorem isRootRedex_mConst_mul (u : BMITerm V) : (mConst * u).IsRootRedex := trivial
@[simp] theorem isRootRedex_iConst_mul (u : BMITerm V) : (iConst * u).IsRootRedex := trivial
@[simp] theorem isRootRedex_bConst_mul_mul_mul (u v w : BMITerm V) :
    (bConst * u * v * w).IsRootRedex := trivial
@[simp] theorem not_isRootRedex_var_mul (x : V) (u : BMITerm V) : ¬ (var x * u).IsRootRedex :=
  not_false
@[simp] theorem not_isRootRedex_bConst_mul (u : BMITerm V) : ¬ (bConst * u).IsRootRedex :=
  not_false
@[simp] theorem not_isRootRedex_bConst_mul_mul (u v : BMITerm V) :
    ¬ (bConst * u * v).IsRootRedex := not_false
/-- Characterization of root weak redexes in `BMITerm V`. -/
theorem isRootRedex_iff {t : BMITerm V} :
    t.IsRootRedex ↔
      (∃ u, t = mConst * u) ∨ (∃ u, t = iConst * u) ∨ (∃ u v w, t = bConst * u * v * w) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, w, rfl⟩ <;> trivial⟩
  match t with
  | .app .mConst u => exact Or.inl ⟨u, rfl⟩
  | .app .iConst u => exact Or.inr (Or.inl ⟨u, rfl⟩)
  | .app (.app (.app .bConst u) v) w => exact Or.inr (Or.inr ⟨u, v, w, rfl⟩)
  | .var _ | .bConst | .mConst | .iConst | .app (.var _) _ | .app .bConst _
  | .app (.app (.var _) _) _ | .app (.app .bConst _) _ | .app (.app .mConst _) _
  | .app (.app .iConst _) _ | .app (.app (.app (.var _) _) _) _ | .app (.app (.app .mConst _) _) _
  | .app (.app (.app .iConst _) _) _ | .app (.app (.app (.app _ _) _) _) _ =>
    exact absurd h not_false

/-- Predicate asserting that a $\mathbf{BMI}$-term is in weak normal form. -/
def IsNormal : BMITerm V → Prop
  | .var _ | .bConst | .mConst | .iConst => True
  | .app u v => ¬ IsRootRedex (.app u v) ∧ u.IsNormal ∧ v.IsNormal
/-- Decidability of `BMITerm.IsNormal`. -/
instance instDecidablePredIsNormal : DecidablePred (@IsNormal V)
  | .var _ | .bConst | .mConst | .iConst => isTrue trivial
  | .app u v =>
    let _ := instDecidablePredIsNormal u; let _ := instDecidablePredIsNormal v
    inferInstanceAs (Decidable (¬ IsRootRedex (.app u v) ∧ u.IsNormal ∧ v.IsNormal))
@[simp] theorem isNormal_var (x : V) : (var x).IsNormal := trivial
@[simp] theorem isNormal_bConst : (bConst : BMITerm V).IsNormal := trivial
@[simp] theorem isNormal_mConst : (mConst : BMITerm V).IsNormal := trivial
@[simp] theorem isNormal_iConst : (iConst : BMITerm V).IsNormal := trivial
@[simp, grind =] theorem isNormal_mul_iff {u v : BMITerm V} :
    (u * v).IsNormal ↔ ¬ (u * v).IsRootRedex ∧ u.IsNormal ∧ v.IsNormal := Iff.rfl
/-- Iterated left application of a variable preserves weak normality. -/
theorem isNormal_iterMulLeft_var (x : V) (r : ℕ) {t : BMITerm V} (ht : t.IsNormal) :
    (iterMulLeft (var x) r t).IsNormal := by
  induction r with | zero => exact ht | succ _ ih => simp [ih]
/-- A $\mathbf{BMI}$-term is normal if and only if it admits no one-step weak reduction. -/
theorem isNormal_iff_forall_not_weakStep {t : BMITerm V} :
    t.IsNormal ↔ ∀ t' : BMITerm V, ¬ WeakStep t t' := by
  refine ⟨fun hn t' hs ↦ ?_, fun h ↦ ?_⟩
  · induction hs with
    | stepB _ _ _ | stepM _ | stepI _ => exact hn.1 trivial
    | appLeft _ ih => exact ih hn.2.1
    | appRight _ ih => exact ih hn.2.2
  · induction t with
    | var _ | bConst | mConst | iConst => trivial
    | app u v ihu ihv =>
      refine ⟨fun hr ↦ ?_, ihu fun u' hs ↦ h (u' * v) (.appLeft hs),
        ihv fun v' hs ↦ h (u * v') (.appRight hs)⟩
      rw [app_eq_mul] at h hr
      rcases isRootRedex_iff.mp hr with ⟨w, heq⟩ | ⟨w, heq⟩ | ⟨a, b, c, heq⟩ <;> rw [heq] at h
      · exact h (w * w) (.stepM w)
      · exact h w (.stepI w)
      · exact h (a * (b * c)) (.stepB a b c)

/-- Deterministic one-step leftmost-innermost weak reduction on `BMITerm V`, returning `none` on
normal terms. -/
def liStep? : BMITerm V → Option (BMITerm V)
  | .var _ | .bConst | .mConst | .iConst => none
  | .app u v =>
    if ¬ u.IsNormal then (u.liStep?).map (· * v)
    else if ¬ v.IsNormal then (v.liStep?).map (u * ·)
    else match u with
      | .iConst => some v | .mConst => some (v * v)
      | .app (.app .bConst a) b => some (a * (b * v)) | _ => none
private def rootStep? (u v : BMITerm V) : Option (BMITerm V) :=
  match u with
  | .iConst => some v | .mConst => some (v * v)
  | .app (.app .bConst a) b => some (a * (b * v)) | _ => none
@[simp, grind =] theorem liStep?_var (x : V) : (var x).liStep? = none := rfl
@[simp, grind =] theorem liStep?_bConst : (bConst : BMITerm V).liStep? = none := rfl
@[simp, grind =] theorem liStep?_mConst : (mConst : BMITerm V).liStep? = none := rfl
@[simp, grind =] theorem liStep?_iConst : (iConst : BMITerm V).liStep? = none := rfl
theorem liStep?_mul_of_not_isNormal_left {u : BMITerm V} (hu : ¬ u.IsNormal) (v : BMITerm V) :
    (u * v).liStep? = (u.liStep?).map (· * v) := by
  change (if ¬ u.IsNormal then _ else _) = _; simp [hu]
theorem liStep?_mul_of_isNormal_left_of_not_isNormal_right {u v : BMITerm V}
    (hu : u.IsNormal) (hv : ¬ v.IsNormal) : (u * v).liStep? = (v.liStep?).map (u * ·) := by
  change (if ¬ u.IsNormal then _ else if ¬ v.IsNormal then _ else _) = _; simp [hu, hv]
private lemma liStep?_mul_of_isNormal_both {u v : BMITerm V}
    (hu : u.IsNormal) (hv : v.IsNormal) : (u * v).liStep? = rootStep? u v := by
  change (if ¬ u.IsNormal then _ else if ¬ v.IsNormal then _ else rootStep? u v) = _; simp [hu, hv]
theorem liStep?_iConst_mul_of_isNormal {v : BMITerm V} (hv : v.IsNormal) :
    (iConst * v).liStep? = some v := liStep?_mul_of_isNormal_both isNormal_iConst hv
theorem liStep?_mConst_mul_of_isNormal {v : BMITerm V} (hv : v.IsNormal) :
    (mConst * v).liStep? = some (v * v) := liStep?_mul_of_isNormal_both isNormal_mConst hv
theorem liStep?_bConst_mul_of_isNormal {a b v : BMITerm V}
    (ha : a.IsNormal) (hb : b.IsNormal) (hv : v.IsNormal) :
    (bConst * a * b * v).liStep? = some (a * (b * v)) :=
  liStep?_mul_of_isNormal_both (by simp [ha, hb]) hv
private lemma rootStep?_eq_none_of_not_isRootRedex {u v : BMITerm V} (h : ¬ (u * v).IsRootRedex) :
    rootStep? u v = none := by
  match u with
  | .iConst | .mConst | .app (.app .bConst _) _ => exact absurd trivial h
  | .var _ | .bConst | .app (.var _) _ | .app .bConst _ | .app .mConst _ | .app .iConst _
  | .app (.app (.var _) _) _ | .app (.app .mConst _) _ | .app (.app .iConst _) _
  | .app (.app (.app _ _) _) _ => rfl
private lemma rootStep?_cases {u v t' : BMITerm V} (h : rootStep? u v = some t') :
    (u = .mConst ∧ t' = v * v) ∨ (u = .iConst ∧ t' = v) ∨
      (∃ a b, u = .bConst * a * b ∧ t' = a * (b * v)) := by
  by_cases hred : (u * v).IsRootRedex
  · rcases isRootRedex_iff.mp hred with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨a, b, c, hw⟩ <;> rw [mul_inj] at hw
    · rcases hw with ⟨rfl, rfl⟩; injection h with ht'; exact Or.inl ⟨rfl, ht'.symm⟩
    · rcases hw with ⟨rfl, rfl⟩; injection h with ht'; exact Or.inr (Or.inl ⟨rfl, ht'.symm⟩)
    · rcases hw with ⟨rfl, rfl⟩; injection h with ht'; exact Or.inr (Or.inr ⟨a, b, rfl, ht'.symm⟩)
  · rw [rootStep?_eq_none_of_not_isRootRedex hred] at h; nomatch h
/-- `liStep? t` returns `none` if and only if `t` is normal. -/
@[simp, grind =]
theorem liStep?_eq_none_iff_isNormal {t : BMITerm V} : t.liStep? = none ↔ t.IsNormal := by
  induction t with
  | var _ | bConst | mConst | iConst => simp
  | app u v ihu ihv =>
    rw [app_eq_mul]; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [liStep?_mul_of_isNormal_both hu hv, isNormal_mul_iff]
        refine ⟨fun hnone ↦ ⟨fun hred ↦ ?_, hu, hv⟩,
          fun ⟨hnred, _, _⟩ ↦ rootStep?_eq_none_of_not_isRootRedex hnred⟩
        rcases isRootRedex_iff.mp hred with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨a, b, c, hw⟩ <;>
          { rw [mul_inj] at hw; rcases hw with ⟨rfl, rfl⟩; nomatch hnone }
      · rw [liStep?_mul_of_isNormal_left_of_not_isNormal_right hu hv, Option.map_eq_none_iff, ihv]
        simp [hu, hv]
    · rw [liStep?_mul_of_not_isNormal_left hu v, Option.map_eq_none_iff, ihu]; simp [hu]
/-- Every non-normal $\mathbf{BMI}$-term admits a unique one-step leftmost-innermost reduct. -/
theorem exists_liStep?_of_not_isNormal {t : BMITerm V} (ht : ¬ t.IsNormal) :
    ∃ t' : BMITerm V, t.liStep? = some t' :=
  Option.ne_none_iff_exists'.mp (mt liStep?_eq_none_iff_isNormal.mp ht)
/-- One-step leftmost-innermost reduction relation $u \to_{\mathrm{li}} v$ on `BMITerm V`. -/
def LIStep (u v : BMITerm V) : Prop := u.liStep? = some v
theorem liStep_def (u v : BMITerm V) : LIStep u v = (u.liStep? = some v) := rfl
@[simp, grind =] theorem liStep_iff {u v : BMITerm V} : LIStep u v ↔ u.liStep? = some v := Iff.rfl
/-- Every leftmost-innermost step $u \to_{\mathrm{li}} v$ is a one-step weak reduction
$u \to_w v$. -/
theorem LIStep.weakStep {u v : BMITerm V} (h : LIStep u v) : WeakStep u v := by
  induction u generalizing v with
  | var _ | bConst | mConst | iConst => nomatch h
  | app u₁ u₂ ih₁ ih₂ =>
    rw [app_eq_mul, liStep_iff] at h; rw [app_eq_mul]; by_cases hu₁ : u₁.IsNormal
    · by_cases hu₂ : u₂.IsNormal
      · rw [liStep?_mul_of_isNormal_both hu₁ hu₂] at h
        rcases rootStep?_cases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨a, b, rfl, hv⟩
        · exact hv ▸ .stepM u₂
        · exact hv ▸ .stepI u₂
        · exact hv ▸ .stepB a b u₂
      · rw [liStep?_mul_of_isNormal_left_of_not_isNormal_right hu₁ hu₂, Option.map_eq_some_iff] at h
        rcases h with ⟨v₂, hv₂, rfl⟩; exact .appRight (ih₂ hv₂)
    · rw [liStep?_mul_of_not_isNormal_left hu₁ u₂, Option.map_eq_some_iff] at h
      rcases h with ⟨v₁, hv₁, rfl⟩; exact .appLeft (ih₁ hv₁)
/-- Boolean test for whether the next leftmost-innermost contraction of a `BMITerm V` is an
$\mathbf{M}$-contraction $\mathbf{M} A \to A A$. -/
def isMStep : BMITerm V → Bool
  | .var _ | .bConst | .mConst | .iConst => false
  | .app u v =>
    if ¬ u.IsNormal then u.isMStep else if ¬ v.IsNormal then v.isMStep
    else match u with | .mConst => true | _ => false
private def rootIsMStep : BMITerm V → Bool | .mConst => true | _ => false
@[simp, grind =] theorem isMStep_var (x : V) : (var x).isMStep = false := rfl
@[simp, grind =] theorem isMStep_bConst : (bConst : BMITerm V).isMStep = false := rfl
@[simp, grind =] theorem isMStep_mConst : (mConst : BMITerm V).isMStep = false := rfl
@[simp, grind =] theorem isMStep_iConst : (iConst : BMITerm V).isMStep = false := rfl
theorem isMStep_mul_of_not_isNormal_left {u : BMITerm V} (hu : ¬ u.IsNormal) (v : BMITerm V) :
    (u * v).isMStep = u.isMStep := by change (if ¬ u.IsNormal then _ else _) = _; simp [hu]
theorem isMStep_mul_of_isNormal_left_of_not_isNormal_right {u v : BMITerm V}
    (hu : u.IsNormal) (hv : ¬ v.IsNormal) : (u * v).isMStep = v.isMStep := by
  change (if ¬ u.IsNormal then _ else if ¬ v.IsNormal then _ else _) = _; simp [hu, hv]
private lemma isMStep_mul_of_isNormal_both {u v : BMITerm V}
    (hu : u.IsNormal) (hv : v.IsNormal) : (u * v).isMStep = rootIsMStep u := by
  change (if ¬ u.IsNormal then _ else if ¬ v.IsNormal then _ else rootIsMStep u) = _; simp [hu, hv]
theorem isMStep_eq_false_of_isNormal {t : BMITerm V} (ht : t.IsNormal) : t.isMStep = false := by
  cases t with
  | var _ | bConst | mConst | iConst => rfl
  | app u v =>
    rw [app_eq_mul] at ht ⊢; rcases ht with ⟨hnred, hu, hv⟩; rw [isMStep_mul_of_isNormal_both hu hv]
    cases u with | mConst => exact absurd trivial hnred | _ => rfl

/-- $n$-step leftmost-innermost reduction iterate starting at $u$ (stabilizing once normal). -/
def liIterate : BMITerm V → ℕ → BMITerm V
  | u, 0 => u
  | u, n + 1 => match u.liStep? with | some u' => liIterate u' n | none => u

@[simp, grind =] theorem liIterate_zero (u : BMITerm V) : u.liIterate 0 = u := rfl
theorem liIterate_succ_of_liStep? {u u' : BMITerm V} (h : u.liStep? = some u') (n : ℕ) :
    u.liIterate (n + 1) = u'.liIterate n := by simp [liIterate, h]
theorem liIterate_of_isNormal {u : BMITerm V} (hu : u.IsNormal) (n : ℕ) : u.liIterate n = u := by
  cases n with | zero => rfl | succ n => simp [liIterate, liStep?_eq_none_iff_isNormal.mpr hu]

/-- Addition law for `BMITerm.liIterate`. -/
theorem liIterate_add (u : BMITerm V) (m n : ℕ) :
    u.liIterate (m + n) = (u.liIterate m).liIterate n := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add]; cases h : u.liStep? with
    | none => simp [liIterate_of_isNormal (liStep?_eq_none_iff_isNormal.mp h)]
    | some u' => rw [liIterate_succ_of_liStep? h, liIterate_succ_of_liStep? h, ih]
/-- Step-at-the-end recurrence for `BMITerm.liIterate`. -/
theorem liIterate_succ (u : BMITerm V) (n : ℕ) :
    u.liIterate (n + 1) = ((u.liIterate n).liStep?).getD (u.liIterate n) := by
  rw [liIterate_add u n 1]; cases h : (u.liIterate n).liStep? <;> simp [liIterate, h]
theorem liIterate_succ_eq_of_liStep? {u v : BMITerm V} {n : ℕ}
    (h : (u.liIterate n).liStep? = some v) : u.liIterate (n + 1) = v := by
  rw [liIterate_succ, h, Option.getD_some]
/-- Every iterate `u.liIterate n` is reachable from `u` via multi-step weak reduction. -/
theorem weakRed_liIterate (u : BMITerm V) (n : ℕ) : WeakRed u (u.liIterate n) := by
  induction n generalizing u with
  | zero => exact .refl u
  | succ n ih =>
    cases h : u.liStep? with
    | none => rw [liIterate_of_isNormal (liStep?_eq_none_iff_isNormal.mp h)]
    | some u' => rw [liIterate_succ_of_liStep? h]; exact .head (LIStep.weakStep h) (ih u')

/-- Predicate asserting that `u` reaches a normal term under leftmost-innermost reduction. -/
def HasLINormal (u : BMITerm V) : Prop := ∃ n : ℕ, (u.liIterate n).IsNormal
theorem hasLINormal_def (u : BMITerm V) : HasLINormal u = ∃ n : ℕ, (u.liIterate n).IsNormal := rfl
@[simp, grind =] theorem hasLINormal_iff {u : BMITerm V} :
    u.HasLINormal ↔ ∃ n : ℕ, (u.liIterate n).IsNormal := Iff.rfl
/-- Every normal term trivially satisfies `HasLINormal`. -/
theorem HasLINormal.of_isNormal {u : BMITerm V} (hu : u.IsNormal) : u.HasLINormal := ⟨0, hu⟩
/-- Any two normal iterates of the same term `u` coincide. -/
theorem liIterate_eq_of_isNormal {u : BMITerm V} {m n : ℕ}
    (hm : (u.liIterate m).IsNormal) (hn : (u.liIterate n).IsNormal) :
    u.liIterate m = u.liIterate n := by
  rcases le_total m n with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [liIterate_add, liIterate_of_isNormal hm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [liIterate_add, liIterate_of_isNormal hn]
/-- Leftmost-innermost steps preserve and reflect `HasLINormal`. -/
theorem hasLINormal_iff_of_liStep {u u' : BMITerm V} (h : LIStep u u') :
    u.HasLINormal ↔ u'.HasLINormal := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n + 1, by rwa [liIterate_succ_of_liStep? h]⟩⟩
  cases n with
  | zero =>
    rw [liIterate_zero] at hn
    exact absurd (liStep?_eq_none_iff_isNormal.mpr hn) (by rw [liStep_iff.mp h]; simp)
  | succ n => exact ⟨n, by rwa [liIterate_succ_of_liStep? h] at hn⟩
/-- Congruence of `liIterate` in a non-normalizing left argument of an application. -/
theorem liIterate_mul_of_not_hasLINormal_left {u : BMITerm V} (hu : ¬ u.HasLINormal)
    (v : BMITerm V) (k : ℕ) : (u * v).liIterate k = u.liIterate k * v := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hun : ¬ u.IsNormal := fun h ↦ hu (.of_isNormal h)
    rcases exists_liStep?_of_not_isNormal hun with ⟨u', hu'⟩
    have hstep : (u * v).liStep? = some (u' * v) := by
      rw [liStep?_mul_of_not_isNormal_left hun v, hu', Option.map_some]
    rw [liIterate_succ_of_liStep? hstep, liIterate_succ_of_liStep? hu',
      ih (mt (hasLINormal_iff_of_liStep hu').mpr hu)]
/-- Congruence of `liIterate` in the left argument up to the first step where it normalizes. -/
theorem liIterate_mul_of_liIterate_isNormal_left {u v : BMITerm V} {n : ℕ}
    (hmin : ∀ m < n, ¬ (u.liIterate m).IsNormal) (k : ℕ) :
    (u * v).liIterate (n + k) = (u.liIterate n * v).liIterate k := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hu0 : ¬ u.IsNormal := hmin 0 (Nat.zero_lt_succ n)
    rcases exists_liStep?_of_not_isNormal hu0 with ⟨u', hu'⟩
    have hstep : (u * v).liStep? = some (u' * v) := by
      rw [liStep?_mul_of_not_isNormal_left hu0 v, hu', Option.map_some]
    rw [Nat.succ_add, liIterate_succ_of_liStep? hstep, liIterate_succ_of_liStep? hu']
    exact ih fun m hm ↦ by
      simpa [liIterate_succ_of_liStep? hu'] using hmin (m + 1) (Nat.succ_lt_succ hm)
/-- Congruence of `liIterate` in a non-normalizing right argument when the left is normal. -/
theorem liIterate_mul_of_isNormal_left_of_not_hasLINormal_right {u v : BMITerm V}
    (hu : u.IsNormal) (hv : ¬ v.HasLINormal) (k : ℕ) :
    (u * v).liIterate k = u * v.liIterate k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have hvn : ¬ v.IsNormal := fun h ↦ hv (.of_isNormal h)
    rcases exists_liStep?_of_not_isNormal hvn with ⟨v', hv'⟩
    have hstep : (u * v).liStep? = some (u * v') := by
      rw [liStep?_mul_of_isNormal_left_of_not_isNormal_right hu hvn, hv', Option.map_some]
    rw [liIterate_succ_of_liStep? hstep, liIterate_succ_of_liStep? hv',
      ih (mt (hasLINormal_iff_of_liStep hv').mpr hv)]
/-- Congruence of `liIterate` in the right argument up to its normalization when left is normal. -/
theorem liIterate_mul_of_isNormal_left_of_liIterate_isNormal_right {u v : BMITerm V}
    (hu : u.IsNormal) {n : ℕ} (hmin : ∀ m < n, ¬ (v.liIterate m).IsNormal) (k : ℕ) :
    (u * v).liIterate (n + k) = (u * v.liIterate n).liIterate k := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have hv0 : ¬ v.IsNormal := hmin 0 (Nat.zero_lt_succ n)
    rcases exists_liStep?_of_not_isNormal hv0 with ⟨v', hv'⟩
    have hstep : (u * v).liStep? = some (u * v') := by
      rw [liStep?_mul_of_isNormal_left_of_not_isNormal_right hu hv0, hv', Option.map_some]
    rw [Nat.succ_add, liIterate_succ_of_liStep? hstep, liIterate_succ_of_liStep? hv']
    exact ih fun m hm ↦ by
      simpa [liIterate_succ_of_liStep? hv'] using hmin (m + 1) (Nat.succ_lt_succ hm)

private def spineWeight : BMITerm V → ℕ
  | .var _ | .bConst | .mConst | .iConst => 1
  | .app u v => 2 * spineWeight u + spineWeight v

private lemma spineWeight_pos (t : BMITerm V) : 0 < spineWeight t := by
  induction t with
  | var _ | bConst | mConst | iConst => exact Nat.one_pos
  | app u v ihu ihv => change 0 < 2 * spineWeight u + spineWeight v; omega

private lemma spineWeight_lt_of_liStep?_of_isMStep_eq_false {t t' : BMITerm V}
    (hs : t.liStep? = some t') (hm : t.isMStep = false) :
    spineWeight t' < spineWeight t := by
  induction t generalizing t' with
  | var _ | bConst | mConst | iConst => nomatch hs
  | app u v ihu ihv =>
    rw [app_eq_mul] at hs hm; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [liStep?_mul_of_isNormal_both hu hv] at hs
        rw [isMStep_mul_of_isNormal_both hu hv] at hm
        rcases rootStep?_cases hs with ⟨rfl, ht'⟩ | ⟨rfl, ht'⟩ | ⟨a, b, rfl, ht'⟩
        · nomatch hm
        · rw [ht']; change spineWeight v < 2 * 1 + spineWeight v; omega
        · rw [ht']; change 2 * spineWeight a + (2 * spineWeight b + spineWeight v) <
            2 * (2 * (2 * 1 + spineWeight a) + spineWeight b) + spineWeight v; omega
      · rw [liStep?_mul_of_isNormal_left_of_not_isNormal_right hu hv, Option.map_eq_some_iff] at hs
        rw [isMStep_mul_of_isNormal_left_of_not_isNormal_right hu hv] at hm
        rcases hs with ⟨v', hv', rfl⟩; have := ihv hv' hm
        change 2 * spineWeight u + spineWeight v' < 2 * spineWeight u + spineWeight v; omega
    · rw [liStep?_mul_of_not_isNormal_left hu v, Option.map_eq_some_iff] at hs
      rw [isMStep_mul_of_not_isNormal_left hu v] at hm
      rcases hs with ⟨u', hu', rfl⟩; have := ihu hu' hm
      change 2 * spineWeight u' + spineWeight v < 2 * spineWeight u + spineWeight v; omega

/-- Every non-normalizing $\mathbf{BMI}$-term performs infinitely many $\mathbf{M}$-contractions
along leftmost-innermost reduction. -/
theorem exists_isMStep_of_not_hasLINormal {u : BMITerm V} (hu : ¬ u.HasLINormal) (start : ℕ) :
    ∃ k ≥ start, (u.liIterate k).isMStep = true := by
  by_contra hall; push Not at hall
  have hnoM : ∀ d : ℕ, (u.liIterate (start + d)).isMStep = false := fun d ↦
    Bool.eq_false_iff.mpr (hall (start + d) (Nat.le_add_right start d))
  have hbound : ∀ d : ℕ, spineWeight (u.liIterate (start + d)) + d ≤
      spineWeight (u.liIterate start) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rcases exists_liStep?_of_not_isNormal (fun h ↦ hu ⟨start + d, h⟩) with ⟨v, hv⟩
      have heq : u.liIterate (start + (d + 1)) = v := by
        rw [← Nat.add_assoc]; exact liIterate_succ_eq_of_liStep? hv
      have hlt := spineWeight_lt_of_liStep?_of_isMStep_eq_false hv (hnoM d); rw [heq]; omega
  let W := spineWeight (u.liIterate start)
  have := hbound W; have := spineWeight_pos (u.liIterate (start + W)); omega

/-- Index $k_i$ of the $i$-th $\mathbf{M}$-contraction along the leftmost-innermost reduction
sequence of `u`. -/
noncomputable def mStepIndex (u : BMITerm V) : ℕ → ℕ
  | 0 => @dite _ (∃ k, (u.liIterate k).isMStep = true) (Classical.propDecidable _)
      (fun h ↦ Nat.find h) (fun _ ↦ 0)
  | i + 1 => @dite _ (∃ k > u.mStepIndex i, (u.liIterate k).isMStep = true)
      (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ u.mStepIndex i + 1)

/-- Strict growth $k_i < k_{i + 1}$ of `mStepIndex`. -/
theorem mStepIndex_lt_succ (u : BMITerm V) (i : ℕ) : u.mStepIndex i < u.mStepIndex (i + 1) := by
  change u.mStepIndex i < @dite _ (∃ k > u.mStepIndex i, (u.liIterate k).isMStep = true)
    (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ u.mStepIndex i + 1)
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.lt_succ_self _
/-- `mStepIndex u` is strictly increasing. -/
theorem strictMono_mStepIndex (u : BMITerm V) : StrictMono u.mStepIndex :=
  strictMono_nat_of_lt_succ (mStepIndex_lt_succ u)

private lemma mStepIndex_zero_eq_find {u : BMITerm V}
    (hex : ∃ m, (u.liIterate m).isMStep = true) : u.mStepIndex 0 = Nat.find hex := by
  change @dite _ _ (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0) = _
  simp only [hex, ↓reduceDIte]
private lemma mStepIndex_succ_eq_find {u : BMITerm V} {i : ℕ}
    (hex : ∃ m > u.mStepIndex i, (u.liIterate m).isMStep = true) :
    u.mStepIndex (i + 1) = Nat.find hex := by
  change @dite _ _ (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ _) = _
  simp only [hex, ↓reduceDIte]
/-- Every `mStepIndex u i` of a non-normalizing term `u` is an $\mathbf{M}$-contraction step. -/
theorem isMStep_liIterate_mStepIndex {u : BMITerm V} (hu : ¬ u.HasLINormal) (i : ℕ) :
    (u.liIterate (u.mStepIndex i)).isMStep = true := by
  cases i with
  | zero =>
    rcases exists_isMStep_of_not_hasLINormal hu 0 with ⟨k, _, hk⟩
    have hex : ∃ m, (u.liIterate m).isMStep = true := ⟨k, hk⟩
    rw [mStepIndex_zero_eq_find hex]; exact Nat.find_spec hex
  | succ i =>
    rcases exists_isMStep_of_not_hasLINormal hu (u.mStepIndex i + 1) with ⟨k, hk_ge, hk⟩
    have hex : ∃ m > u.mStepIndex i, (u.liIterate m).isMStep = true := ⟨k, hk_ge, hk⟩
    rw [mStepIndex_succ_eq_find hex]; exact (Nat.find_spec hex).2
/-- No $\mathbf{M}$-contraction occurs strictly before `u.mStepIndex 0`. -/
theorem isMStep_eq_false_of_lt_mStepIndex_zero {u : BMITerm V} (hu : ¬ u.HasLINormal) {k : ℕ}
    (hk : k < u.mStepIndex 0) : (u.liIterate k).isMStep = false := by
  rcases exists_isMStep_of_not_hasLINormal hu 0 with ⟨k₀, _, hk₀⟩
  have hex : ∃ m, (u.liIterate m).isMStep = true := ⟨k₀, hk₀⟩
  rw [mStepIndex_zero_eq_find hex] at hk; exact Bool.eq_false_iff.mpr (Nat.find_min hex hk)
/-- No $\mathbf{M}$-contraction occurs strictly between `u.mStepIndex i` and
`u.mStepIndex (i + 1)`. -/
theorem isMStep_eq_false_of_mStepIndex_lt {u : BMITerm V} (hu : ¬ u.HasLINormal) {i k : ℕ}
    (h₁ : u.mStepIndex i < k) (h₂ : k < u.mStepIndex (i + 1)) :
    (u.liIterate k).isMStep = false := by
  rcases exists_isMStep_of_not_hasLINormal hu (u.mStepIndex i + 1) with ⟨k₀, hk₀_ge, hk₀⟩
  have hex : ∃ m > u.mStepIndex i, (u.liIterate m).isMStep = true := ⟨k₀, hk₀_ge, hk₀⟩
  rw [mStepIndex_succ_eq_find hex] at h₂
  exact Bool.eq_false_iff.mpr fun hk ↦ Nat.find_min hex h₂ ⟨h₁, hk⟩
/-- Every $\mathbf{M}$-contraction index along a non-normalizing term `u` equals `u.mStepIndex i`
for some `i : ℕ`. -/
theorem exists_mStepIndex_eq_of_isMStep {u : BMITerm V} (hu : ¬ u.HasLINormal) {k : ℕ}
    (hk : (u.liIterate k).isMStep = true) : ∃ i : ℕ, u.mStepIndex i = k := by
  have hle : k + 1 ≤ u.mStepIndex (k + 1) := (strictMono_mStepIndex u).id_le (k + 1)
  have hex : ∃ j, k < u.mStepIndex j := ⟨k + 1, by omega⟩
  classical
  let j := Nat.find hex; have hj : k < u.mStepIndex j := Nat.find_spec hex
  cases hjeq : j with
  | zero =>
    rw [hjeq] at hj; exact absurd hk (by rw [isMStep_eq_false_of_lt_mStepIndex_zero hu hj]; decide)
  | succ i =>
    have hnot : ¬ k < u.mStepIndex i := Nat.find_min hex (by omega)
    rcases lt_or_eq_of_le (Nat.not_lt.mp hnot) with hlt | rfl
    · rw [hjeq] at hj
      exact absurd hk (by rw [isMStep_eq_false_of_mStepIndex_lt hu hlt hj]; decide)
    · exact ⟨i, rfl⟩
/-- Uniqueness characterization of `mStepIndex u`. -/
theorem eq_mStepIndex_of_strictMono {u : BMITerm V} (hu : ¬ u.HasLINormal) {f : ℕ → ℕ}
    (hf_mono : StrictMono f) (hf_mem : ∀ i, (u.liIterate (f i)).isMStep = true)
    (hf_surj : ∀ k, (u.liIterate k).isMStep = true → ∃ i, f i = k) :
    f = u.mStepIndex := by
  funext i; induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero =>
      rcases exists_mStepIndex_eq_of_isMStep hu (hf_mem 0) with ⟨j₁, hj₁⟩
      rcases hf_surj (u.mStepIndex 0) (isMStep_liIterate_mStepIndex hu 0) with ⟨j₂, hj₂⟩
      have h₁ : u.mStepIndex 0 ≤ f 0 := hj₁ ▸ (strictMono_mStepIndex u).monotone (Nat.zero_le j₁)
      have h₂ : f 0 ≤ u.mStepIndex 0 := hj₂ ▸ hf_mono.monotone (Nat.zero_le j₂); omega
    | succ i =>
      have hi_eq : f i = u.mStepIndex i := ih i (Nat.lt_succ_self i)
      have hgt₁ : u.mStepIndex i < f (i + 1) := hi_eq ▸ hf_mono (Nat.lt_succ_self i)
      rcases exists_mStepIndex_eq_of_isMStep hu (hf_mem (i + 1)) with ⟨j₁, hj₁⟩
      have hj₁_gt : i < j₁ := by
        by_contra hle; have := (strictMono_mStepIndex u).monotone (Nat.not_lt.mp hle); omega
      have hle₁ : u.mStepIndex (i + 1) ≤ f (i + 1) :=
        hj₁ ▸ (strictMono_mStepIndex u).monotone hj₁_gt
      rcases hf_surj (u.mStepIndex (i + 1)) (isMStep_liIterate_mStepIndex hu (i + 1)) with
        ⟨j₂, hj₂⟩
      have hj₂_gt : i < j₂ := by
        by_contra hle; have := mStepIndex_lt_succ u i
        have := hf_mono.monotone (Nat.not_lt.mp hle); omega
      have hle₂ : f (i + 1) ≤ u.mStepIndex (i + 1) := hj₂ ▸ hf_mono.monotone hj₂_gt; omega
theorem mStepIndex_of_liStep?_of_isMStep_eq_false {u u' : BMITerm V}
    (hu : ¬ u.HasLINormal) (hs : u.liStep? = some u') (hm : u.isMStep = false) (i : ℕ) :
    u.mStepIndex i = u'.mStepIndex i + 1 := by
  have hu' : ¬ u'.HasLINormal := mt (hasLINormal_iff_of_liStep hs).mpr hu
  refine (congrFun (eq_mStepIndex_of_strictMono hu (fun a b hab ↦ Nat.add_lt_add_right
    (strictMono_mStepIndex u' hab) 1) (fun j ↦ ?_) (fun k hk ↦ ?_)) i).symm
  · rw [liIterate_succ_of_liStep? hs]; exact isMStep_liIterate_mStepIndex hu' j
  · cases k with
    | zero => rw [liIterate_zero, hm] at hk; nomatch hk
    | succ k =>
      rw [liIterate_succ_of_liStep? hs] at hk
      rcases exists_mStepIndex_eq_of_isMStep hu' hk with ⟨j, rfl⟩; exact ⟨j, rfl⟩
theorem mStepIndex_succ_of_liStep?_of_isMStep_eq_true {u u' : BMITerm V}
    (hu : ¬ u.HasLINormal) (hs : u.liStep? = some u') (hm : u.isMStep = true) (i : ℕ) :
    u.mStepIndex (i + 1) = u'.mStepIndex i + 1 := by
  have hu' : ¬ u'.HasLINormal := mt (hasLINormal_iff_of_liStep hs).mpr hu
  let f : ℕ → ℕ := fun | 0 => 0 | j + 1 => u'.mStepIndex j + 1
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun
    | 0 => Nat.succ_pos _ | j + 1 => Nat.add_lt_add_right (mStepIndex_lt_succ u' j) 1
  refine (congrFun (eq_mStepIndex_of_strictMono (f := f) hu hf_mono
    (fun | 0 => hm | j + 1 => ?_)
    (fun | 0 => fun _ ↦ ⟨0, rfl⟩ | k + 1 => fun hk ↦ ?_)) (i + 1)).symm
  · change (u.liIterate (u'.mStepIndex j + 1)).isMStep = true
    rw [liIterate_succ_of_liStep? hs]; exact isMStep_liIterate_mStepIndex hu' j
  · rw [liIterate_succ_of_liStep? hs] at hk
    rcases exists_mStepIndex_eq_of_isMStep hu' hk with ⟨j, rfl⟩; exact ⟨j + 1, rfl⟩
private lemma mStepIndex_eq_of_isMStep_liIterate_eq {u w : BMITerm V}
    (hu : ¬ u.HasLINormal) (hw : ¬ w.HasLINormal)
    (heq : ∀ k : ℕ, (w.liIterate k).isMStep = (u.liIterate k).isMStep) :
    u.mStepIndex = w.mStepIndex := by
  refine eq_mStepIndex_of_strictMono hw (strictMono_mStepIndex u)
    (fun i ↦ by rw [heq]; exact isMStep_liIterate_mStepIndex hu i) (fun k hk ↦ ?_)
  rw [heq] at hk; exact exists_mStepIndex_eq_of_isMStep hu hk

end NormalAndLIStep

end BMITerm

/-- The type $\mathcal{N}_{\mathbf{BMI}}(V)$ of weak-normal $\mathbf{BMI}$-terms over $V$. -/
@[ext]
structure NTerm (V : Type*) where
  /-- Underlying syntactic $\mathbf{BMI}$-term. -/
  val : BMITerm V
  /-- Proof that `val` is in weak normal form. -/
  isNormal : val.IsNormal
  deriving DecidableEq

namespace NTerm

variable {V : Type*}

/-- Coercion of a normal term in `NTerm V` to `BMITerm V`. -/
instance instCoeOut : CoeOut (NTerm V) (BMITerm V) := ⟨NTerm.val⟩
/-- `NTerm V` is countable whenever `V` is countable. -/
instance instCountable [Countable V] : Countable (NTerm V) :=
  Function.Injective.countable (f := NTerm.val) fun _ _ ↦ NTerm.ext
/-- Variable symbol as a normal $\mathbf{BMI}$-term. -/
def var (x : V) : NTerm V := ⟨.var x, BMITerm.isNormal_var x⟩
/-- Constant $\mathbf{B}$ as a normal $\mathbf{BMI}$-term. -/
def bConst : NTerm V := ⟨.bConst, BMITerm.isNormal_bConst⟩
/-- Constant $\mathbf{M}$ as a normal $\mathbf{BMI}$-term. -/
def mConst : NTerm V := ⟨.mConst, BMITerm.isNormal_mConst⟩
/-- Constant $\mathbf{I}$ as a normal $\mathbf{BMI}$-term. -/
def iConst : NTerm V := ⟨.iConst, BMITerm.isNormal_iConst⟩
@[simp, grind =] theorem val_var (x : V) : (var x : NTerm V).val = .var x := rfl
@[simp, grind =] theorem val_bConst : (bConst : NTerm V).val = .bConst := rfl
@[simp, grind =] theorem val_mConst : (mConst : NTerm V).val = .mConst := rfl
@[simp, grind =] theorem val_iConst : (iConst : NTerm V).val = .iConst := rfl
/-- `NTerm V` is nonempty, witnessed by `NTerm.bConst`. -/
instance instNonempty : Nonempty (NTerm V) := ⟨bConst⟩
private def bChain : ℕ → NTerm V
  | 0 => bConst
  | n + 1 => ⟨.bConst * (bChain n).val, by simp [(bChain n).isNormal]⟩
private lemma size_bChain (n : ℕ) : (bChain n : NTerm V).val.size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BMITerm.bConst * (bChain n).val).size = 2 * (n + 1) + 1
    rw [BMITerm.size_mul, BMITerm.size_bConst, ih]; omega
/-- `NTerm V` is infinite for every variable type `V`. -/
instance instInfinite : Infinite (NTerm V) :=
  Infinite.of_injective (bChain (V := V)) fun m n h ↦ by
    have := congrArg (fun t : NTerm V ↦ t.val.size) h; rw [size_bChain, size_bChain] at this; omega

end NTerm

namespace BMITerm

/-- Canonical normal form `N : NTerm V` reached by leftmost-innermost reduction when
`h : u.HasLINormal`. -/
noncomputable def liNormalOf {V : Type*} {u : BMITerm V} (h : u.HasLINormal) : NTerm V :=
  ⟨u.liIterate (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h),
    @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h⟩
/-- The underlying term of `u.liNormalOf h` agrees with any normal iterate `u.liIterate n`. -/
theorem val_liNormalOf_eq {V : Type*} {u : BMITerm V} (h : u.HasLINormal) {n : ℕ}
    (hn : (u.liIterate n).IsNormal) : (u.liNormalOf h).val = u.liIterate n :=
  liIterate_eq_of_isNormal (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h) hn
/-- Existence of the minimal step index `n` at which `u` reaches `u.liNormalOf h`. -/
theorem exists_liIterate_eq_liNormalOf {V : Type*} {u : BMITerm V} (h : u.HasLINormal) :
    ∃ n : ℕ, (∀ m < n, ¬ (u.liIterate m).IsNormal) ∧ u.liIterate n = (u.liNormalOf h).val :=
  ⟨@Nat.find _ (fun _ ↦ Classical.propDecidable _) h,
    fun m hm ↦ @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) h m hm, rfl⟩

section LIStepInfoAndTrace

variable {V : Type*} [DecidableEq V]

/-- Trace-instrumented one-step leftmost-innermost reduction on `BMITerm V`. -/
def liStepInfo (x : V) (beforeX : ℕ) : BMITerm V → Option (BMITerm V × Option (ℕ × ℕ))
  | .var _ | .bConst | .mConst | .iConst => none
  | .app u v =>
    if ¬ u.IsNormal then (u.liStepInfo x beforeX).map fun ⟨u', info⟩ ↦ (u' * v, info)
    else if ¬ v.IsNormal then
      (v.liStepInfo x (beforeX + u.countVar x)).map fun ⟨v', info⟩ ↦ (u * v', info)
    else match u with
      | .iConst => some (v, none) | .mConst => some (v * v, some (beforeX, v.countVar x))
      | .app (.app .bConst a) b => some (a * (b * v), none) | _ => none

private def rootStepInfo (x : V) (beforeX : ℕ) (u v : BMITerm V) :
    Option (BMITerm V × Option (ℕ × ℕ)) :=
  match u with
  | .iConst => some (v, none) | .mConst => some (v * v, some (beforeX, v.countVar x))
  | .app (.app .bConst a) b => some (a * (b * v), none) | _ => none

@[simp, grind =] theorem liStepInfo_var (x : V) (beforeX : ℕ) (y : V) :
    (var y).liStepInfo x beforeX = none := rfl
@[simp, grind =] theorem liStepInfo_bConst (x : V) (beforeX : ℕ) :
    (bConst : BMITerm V).liStepInfo x beforeX = none := rfl
@[simp, grind =] theorem liStepInfo_mConst (x : V) (beforeX : ℕ) :
    (mConst : BMITerm V).liStepInfo x beforeX = none := rfl
@[simp, grind =] theorem liStepInfo_iConst (x : V) (beforeX : ℕ) :
    (iConst : BMITerm V).liStepInfo x beforeX = none := rfl

theorem liStepInfo_mul_of_not_isNormal_left (x : V) (beforeX : ℕ) {u : BMITerm V}
    (hu : ¬ u.IsNormal) (v : BMITerm V) : (u * v).liStepInfo x beforeX =
      (u.liStepInfo x beforeX).map fun ⟨u', info⟩ ↦ (u' * v, info) := by
  change (if ¬ u.IsNormal then _ else _) = _; simp [hu]
theorem liStepInfo_mul_of_isNormal_left_of_not_isNormal_right (x : V) (beforeX : ℕ)
    {u v : BMITerm V} (hu : u.IsNormal) (hv : ¬ v.IsNormal) : (u * v).liStepInfo x beforeX =
      (v.liStepInfo x (beforeX + u.countVar x)).map fun ⟨v', info⟩ ↦ (u * v', info) := by
  change (if ¬ u.IsNormal then _ else if ¬ v.IsNormal then _ else _) = _; simp [hu, hv]
private lemma liStepInfo_mul_of_isNormal_both (x : V) (beforeX : ℕ) {u v : BMITerm V}
    (hu : u.IsNormal) (hv : v.IsNormal) : (u * v).liStepInfo x beforeX =
      rootStepInfo x beforeX u v := by
  change (if ¬ u.IsNormal then _ else if ¬ v.IsNormal then _ else rootStepInfo x beforeX u v) = _
  simp [hu, hv]
theorem liStepInfo_iConst_mul_of_isNormal (x : V) (beforeX : ℕ) {v : BMITerm V}
    (hv : v.IsNormal) : (iConst * v).liStepInfo x beforeX = some (v, none) :=
  liStepInfo_mul_of_isNormal_both x beforeX isNormal_iConst hv
theorem liStepInfo_mConst_mul_of_isNormal (x : V) (beforeX : ℕ) {v : BMITerm V}
    (hv : v.IsNormal) :
    (mConst * v).liStepInfo x beforeX = some (v * v, some (beforeX, v.countVar x)) :=
  liStepInfo_mul_of_isNormal_both x beforeX isNormal_mConst hv
theorem liStepInfo_bConst_mul_of_isNormal (x : V) (beforeX : ℕ) {a b v : BMITerm V}
    (ha : a.IsNormal) (hb : b.IsNormal) (hv : v.IsNormal) :
    (bConst * a * b * v).liStepInfo x beforeX = some (a * (b * v), none) :=
  liStepInfo_mul_of_isNormal_both x beforeX (by simp [ha, hb]) hv

private lemma rootStepInfo_eq_none_of_not_isRootRedex (x : V) (beforeX : ℕ) {u v : BMITerm V}
    (h : ¬ (u * v).IsRootRedex) : rootStepInfo x beforeX u v = none := by
  match u with
  | .iConst | .mConst | .app (.app .bConst _) _ => exact absurd trivial h
  | .var _ | .bConst | .app (.var _) _ | .app .bConst _ | .app .mConst _ | .app .iConst _
  | .app (.app (.var _) _) _ | .app (.app .mConst _) _ | .app (.app .iConst _) _
  | .app (.app (.app _ _) _) _ => rfl

private lemma rootStepInfo_cases (x : V) (beforeX : ℕ) {u v t' : BMITerm V}
    {info : Option (ℕ × ℕ)} (h : rootStepInfo x beforeX u v = some (t', info)) :
    (u = .mConst ∧ t' = v * v ∧ info = some (beforeX, v.countVar x)) ∨
      (u = .iConst ∧ t' = v ∧ info = none) ∨
      (∃ a b, u = .bConst * a * b ∧ t' = a * (b * v) ∧ info = none) := by
  by_cases hred : (u * v).IsRootRedex
  · rcases isRootRedex_iff.mp hred with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨a, b, c, hw⟩ <;> rw [mul_inj] at hw
    · rcases hw with ⟨rfl, rfl⟩; simp only [rootStepInfo, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
    · rcases hw with ⟨rfl, rfl⟩; simp only [rootStepInfo, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    · rcases hw with ⟨rfl, rfl⟩; simp only [rootStepInfo, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr ⟨a, b, rfl, h.1.symm, h.2.symm⟩)
  · rw [rootStepInfo_eq_none_of_not_isRootRedex x beforeX hred] at h; nomatch h

/-- Projecting the first component of `liStepInfo x beforeX t` recovers `liStep? t`. -/
theorem liStep?_eq_map_fst_liStepInfo (x : V) (beforeX : ℕ) (t : BMITerm V) :
    t.liStep? = (t.liStepInfo x beforeX).map Prod.fst := by
  induction t generalizing beforeX with
  | var _ | bConst | mConst | iConst => rfl
  | app u v ihu ihv =>
    rw [app_eq_mul]; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [liStep?_mul_of_isNormal_both hu hv, liStepInfo_mul_of_isNormal_both x beforeX hu hv]
        by_cases hred : (u * v).IsRootRedex
        · rcases isRootRedex_iff.mp hred with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨a, b, c, hw⟩ <;>
            { rw [mul_inj] at hw; rcases hw with ⟨rfl, rfl⟩; rfl }
        · rw [rootStep?_eq_none_of_not_isRootRedex hred,
            rootStepInfo_eq_none_of_not_isRootRedex x beforeX hred]; rfl
      · rw [liStep?_mul_of_isNormal_left_of_not_isNormal_right hu hv,
          liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x beforeX hu hv,
          ihv (beforeX + u.countVar x), Option.map_map, Option.map_map]
        exact Option.map_congr fun ⟨_, _⟩ _ ↦ rfl
    · rw [liStep?_mul_of_not_isNormal_left hu v,
        liStepInfo_mul_of_not_isNormal_left x beforeX hu v, ihu beforeX, Option.map_map,
        Option.map_map]
      exact Option.map_congr fun ⟨_, _⟩ _ ↦ rfl

@[simp, grind =] theorem liStepInfo_eq_none_iff_isNormal (x : V) (beforeX : ℕ) {t : BMITerm V} :
    t.liStepInfo x beforeX = none ↔ t.IsNormal := by
  rw [← liStep?_eq_none_iff_isNormal, liStep?_eq_map_fst_liStepInfo x beforeX t,
    Option.map_eq_none_iff]

/-- Shifting `beforeX` by `+ c` adds `c` to any emitted $\mathbf{M}$-contraction prefix count. -/
theorem liStepInfo_add_beforeX (x : V) (beforeX c : ℕ) (t : BMITerm V) :
    t.liStepInfo x (beforeX + c) =
      (t.liStepInfo x beforeX).map fun ⟨t', info⟩ ↦
        (t', info.map fun pq ↦ (pq.1 + c, pq.2)) := by
  induction t generalizing beforeX with
  | var _ | bConst | mConst | iConst => rfl
  | app u v ihu ihv =>
    rw [app_eq_mul]; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [liStepInfo_mul_of_isNormal_both x (beforeX + c) hu hv,
          liStepInfo_mul_of_isNormal_both x beforeX hu hv]
        by_cases hred : (u * v).IsRootRedex
        · rcases isRootRedex_iff.mp hred with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨a, b, c, hw⟩ <;>
            { rw [mul_inj] at hw; rcases hw with ⟨rfl, rfl⟩; rfl }
        · rw [rootStepInfo_eq_none_of_not_isRootRedex x (beforeX + c) hred,
            rootStepInfo_eq_none_of_not_isRootRedex x beforeX hred]; rfl
      · rw [liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x (beforeX + c) hu hv,
          liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x beforeX hu hv,
          show beforeX + c + u.countVar x = beforeX + u.countVar x + c by omega,
          ihv (beforeX + u.countVar x), Option.map_map, Option.map_map]
        exact Option.map_congr fun ⟨_, _⟩ _ ↦ rfl
    · rw [liStepInfo_mul_of_not_isNormal_left x (beforeX + c) hu v,
        liStepInfo_mul_of_not_isNormal_left x beforeX hu v, ihu beforeX,
        Option.map_map, Option.map_map]
      exact Option.map_congr fun ⟨_, _⟩ _ ↦ rfl
/-- `t.isMStep = true` if and only if `t.liStepInfo x beforeX` emits `some (t', some pq)`. -/
theorem isMStep_eq_true_iff_liStepInfo (x : V) (beforeX : ℕ) (t : BMITerm V) :
    t.isMStep = true ↔ ∃ t' pq, t.liStepInfo x beforeX = some (t', some pq) := by
  induction t generalizing beforeX with
  | var _ | bConst | mConst | iConst => simp
  | app u v ihu ihv =>
    rw [app_eq_mul]; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [isMStep_mul_of_isNormal_both hu hv, liStepInfo_mul_of_isNormal_both x beforeX hu hv]
        refine ⟨fun hm ↦ ?_, fun ⟨t', pq, hinfo⟩ ↦ ?_⟩
        · cases u with | mConst => exact ⟨v * v, (beforeX, v.countVar x), rfl⟩ | _ => nomatch hm
        · rcases rootStepInfo_cases x beforeX hinfo with
            ⟨rfl, _, _⟩ | ⟨_, _, hnone⟩ | ⟨_, _, _, _, hnone⟩
          · rfl
          · nomatch hnone
          · nomatch hnone
      · rw [isMStep_mul_of_isNormal_left_of_not_isNormal_right hu hv,
          liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x beforeX hu hv,
          ihv (beforeX + u.countVar x)]
        refine ⟨fun ⟨v', pq, h⟩ ↦ ⟨u * v', pq, by simp [h]⟩, fun ⟨t', pq, h⟩ ↦ ?_⟩
        rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨v', info⟩, hv', hpair⟩
        simp only [Prod.mk.injEq] at hpair; exact ⟨v', pq, hpair.2 ▸ hv'⟩
    · rw [isMStep_mul_of_not_isNormal_left hu v,
        liStepInfo_mul_of_not_isNormal_left x beforeX hu v, ihu beforeX]
      refine ⟨fun ⟨u', pq, h⟩ ↦ ⟨u' * v, pq, by simp [h]⟩, fun ⟨t', pq, h⟩ ↦ ?_⟩
      rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨u', info⟩, hu', hpair⟩
      simp only [Prod.mk.injEq] at hpair; exact ⟨u', pq, hpair.2 ▸ hu'⟩
/-- Exact evolution of `countVar x` across a single `liStepInfo` step. -/
theorem countVar_of_liStepInfo_eq_some (x : V) {beforeX : ℕ} {t t' : BMITerm V}
    {info : Option (ℕ × ℕ)} (h : t.liStepInfo x beforeX = some (t', info)) :
    t'.countVar x = t.countVar x + (info.map Prod.snd).getD 0 := by
  induction t generalizing beforeX t' info with
  | var _ | bConst | mConst | iConst => nomatch h
  | app u v ihu ihv =>
    rw [app_eq_mul] at h ⊢; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [liStepInfo_mul_of_isNormal_both x beforeX hu hv] at h
        rcases rootStepInfo_cases x beforeX h with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> simp [Nat.add_assoc]
      · rw [liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x beforeX hu hv,
          Option.map_eq_some_iff] at h
        rcases h with ⟨⟨v', info'⟩, hv', hpair⟩; simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩; have hrec := ihv hv'; simp only [countVar_mul, hrec]; omega
    · rw [liStepInfo_mul_of_not_isNormal_left x beforeX hu v, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨u', info'⟩, hu', hpair⟩; simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩; have hrec := ihu hu'; simp only [countVar_mul, hrec]; omega
/-- Bounds `beforeX ≤ p` and `p + q ≤ beforeX + t.countVar x` at any emitted $\mathbf{M}$-step. -/
theorem bounds_of_liStepInfo_eq_some_some (x : V) {beforeX : ℕ} {t t' : BMITerm V} {p q : ℕ}
    (h : t.liStepInfo x beforeX = some (t', some (p, q))) :
    beforeX ≤ p ∧ p + q ≤ beforeX + t.countVar x := by
  induction t generalizing beforeX t' with
  | var _ | bConst | mConst | iConst => nomatch h
  | app u v ihu ihv =>
    rw [app_eq_mul] at h ⊢; by_cases hu : u.IsNormal
    · by_cases hv : v.IsNormal
      · rw [liStepInfo_mul_of_isNormal_both x beforeX hu hv] at h
        rcases rootStepInfo_cases x beforeX h with
          ⟨rfl, rfl, hpq⟩ | ⟨_, _, hnone⟩ | ⟨_, _, _, _, hnone⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpq; rcases hpq with ⟨rfl, rfl⟩; simp
        · nomatch hnone
        · nomatch hnone
      · rw [liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x beforeX hu hv,
          Option.map_eq_some_iff] at h
        rcases h with ⟨⟨v', info'⟩, hv', hpair⟩; simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩; rcases ihv hv' with ⟨_, _⟩; simp only [countVar_mul]; omega
    · rw [liStepInfo_mul_of_not_isNormal_left x beforeX hu v, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨u', info'⟩, hu', hpair⟩; simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩; rcases ihu hu' with ⟨_, _⟩; simp only [countVar_mul]; omega
/-- The $x$-trace $\tau_x(u) \in (\mathbb{N} \times \mathbb{N})^{\mathbb{N}}$ of a
$\mathbf{BMI}$-term $u$. -/
noncomputable def trace (x : V) (u : BMITerm V) (i : ℕ) : ℕ × ℕ :=
  match (u.liIterate (u.mStepIndex i)).liStepInfo x 0 with
  | some (_, some pq) => pq
  | _ => (0, 0)
theorem trace_def (x : V) (u : BMITerm V) (i : ℕ) :
    u.trace x i = match (u.liIterate (u.mStepIndex i)).liStepInfo x 0 with
      | some (_, some pq) => pq | _ => (0, 0) := rfl
/-- Exact specification of `liStepInfo` at `u.mStepIndex i` of a non-normalizing term `u`. -/
theorem liStepInfo_mStepIndex (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) (i : ℕ) :
    (u.liIterate (u.mStepIndex i)).liStepInfo x 0 =
      some (u.liIterate (u.mStepIndex i + 1), some (u.trace x i)) := by
  rcases (isMStep_eq_true_iff_liStepInfo x 0 (u.liIterate (u.mStepIndex i))).mp
    (isMStep_liIterate_mStepIndex hu i) with ⟨t', pq, hinfo⟩
  have hstep : (u.liIterate (u.mStepIndex i)).liStep? = some t' := by
    rw [liStep?_eq_map_fst_liStepInfo x 0, hinfo, Option.map_some]
  have htr : u.trace x i = pq := by rw [trace_def, hinfo]
  rw [liIterate_succ_eq_of_liStep? hstep, htr, hinfo]
/-- Every step of a non-normalizing term `u` with `isMStep = false` emits `none`. -/
theorem liStepInfo_of_isMStep_eq_false (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) {k : ℕ}
    (hm : (u.liIterate k).isMStep = false) :
    (u.liIterate k).liStepInfo x 0 = some (u.liIterate (k + 1), none) := by
  have hn : ¬ (u.liIterate k).IsNormal := fun h ↦ hu ⟨k, h⟩
  rcases Option.ne_none_iff_exists'.mp (mt (liStepInfo_eq_none_iff_isNormal x 0).mp hn) with
    ⟨⟨t', info⟩, hinfo⟩
  have hstep : (u.liIterate k).liStep? = some t' := by
    rw [liStep?_eq_map_fst_liStepInfo x 0, hinfo, Option.map_some]
  cases info with
  | none => rw [liIterate_succ_eq_of_liStep? hstep, hinfo]
  | some pq =>
    have htrue := (isMStep_eq_true_iff_liStepInfo x 0 (u.liIterate k)).mpr ⟨t', pq, hinfo⟩
    rw [hm] at htrue; nomatch htrue
/-- No $\mathbf{M}$-contraction metadata is emitted strictly before `u.mStepIndex 0`. -/
theorem liStepInfo_of_lt_mStepIndex_zero (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) {k : ℕ}
    (hk : k < u.mStepIndex 0) :
    (u.liIterate k).liStepInfo x 0 = some (u.liIterate (k + 1), none) :=
  liStepInfo_of_isMStep_eq_false x hu (isMStep_eq_false_of_lt_mStepIndex_zero hu hk)
/-- No $\mathbf{M}$-contraction metadata is emitted strictly between `u.mStepIndex i` and
`u.mStepIndex (i + 1)`. -/
theorem liStepInfo_of_mStepIndex_lt (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) {i k : ℕ}
    (h₁ : u.mStepIndex i < k) (h₂ : k < u.mStepIndex (i + 1)) :
    (u.liIterate k).liStepInfo x 0 = some (u.liIterate (k + 1), none) :=
  liStepInfo_of_isMStep_eq_false x hu (isMStep_eq_false_of_mStepIndex_lt hu h₁ h₂)
/-- `countVar x` is preserved up to the first $\mathbf{M}$-contraction `u.mStepIndex 0`. -/
theorem countVar_liIterate_mStepIndex_zero (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) :
    (u.liIterate (u.mStepIndex 0)).countVar x = u.countVar x := by
  suffices ∀ k ≤ u.mStepIndex 0, (u.liIterate k).countVar x = u.countVar x from
    this (u.mStepIndex 0) le_rfl
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hcv := countVar_of_liStepInfo_eq_some x
      (liStepInfo_of_lt_mStepIndex_zero x hu (Nat.lt_of_succ_le hk))
    simp only [Option.map_none, Option.getD_none, Nat.add_zero] at hcv
    exact hcv.trans (ih (Nat.le_of_succ_le hk))
/-- Across consecutive $\mathbf{M}$-contractions, `countVar x` increases by `(u.trace x i).2`. -/
theorem countVar_liIterate_mStepIndex_succ (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) (i : ℕ) :
    (u.liIterate (u.mStepIndex (i + 1))).countVar x =
      (u.liIterate (u.mStepIndex i)).countVar x + (u.trace x i).2 := by
  have hstepM : (u.liIterate (u.mStepIndex i + 1)).countVar x =
      (u.liIterate (u.mStepIndex i)).countVar x + (u.trace x i).2 := by
    simpa using countVar_of_liStepInfo_eq_some x (liStepInfo_mStepIndex x hu i)
  have hconst : ∀ d : ℕ, u.mStepIndex i + 1 + d ≤ u.mStepIndex (i + 1) →
      (u.liIterate (u.mStepIndex i + 1 + d)).countVar x =
        (u.liIterate (u.mStepIndex i + 1)).countVar x := fun d hd ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      have hcv := countVar_of_liStepInfo_eq_some x
        (liStepInfo_of_mStepIndex_lt (i := i) (k := u.mStepIndex i + 1 + d) x hu
          (by omega) (by omega))
      simp only [Option.map_none, Option.getD_none, Nat.add_zero] at hcv
      rw [show u.mStepIndex i + 1 + (d + 1) = u.mStepIndex i + 1 + d + 1 by omega, hcv]
      exact ih (by omega)
  have hlt := mStepIndex_lt_succ u i
  let d := u.mStepIndex (i + 1) - (u.mStepIndex i + 1)
  have hd_eq : u.mStepIndex (i + 1) = u.mStepIndex i + 1 + d := by omega
  rw [hd_eq, hconst d (by omega), hstepM]
/-- At every $\mathbf{M}$-contraction of a non-normalizing term `u`, $p_i + q_i \le |u_{k_i}|_x$. -/
theorem trace_fst_add_snd_le_countVar (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) (i : ℕ) :
    (u.trace x i).1 + (u.trace x i).2 ≤ (u.liIterate (u.mStepIndex i)).countVar x := by
  have hb := (bounds_of_liStepInfo_eq_some_some x (liStepInfo_mStepIndex x hu i)).2
  rwa [Nat.zero_add] at hb
/-- A single leftmost-innermost step preserves `trace x` up to `TailEquiv`. -/
theorem tailEquiv_trace_of_liStep (x : V) {u u' : BMITerm V} (hu : ¬ u.HasLINormal)
    (hs : LIStep u u') : TailEquiv (u.trace x) (u'.trace x) := by
  rw [liStep_iff] at hs; cases hm : u.isMStep with
  | false =>
    refine ⟨0, 0, fun k ↦ ?_⟩; simp only [Nat.zero_add, trace_def,
      mStepIndex_of_liStep?_of_isMStep_eq_false hu hs hm k, liIterate_succ_of_liStep? hs]
  | true =>
    refine ⟨1, 0, fun k ↦ ?_⟩; rw [Nat.add_comm 1 k, Nat.zero_add]; simp only [trace_def,
      mStepIndex_succ_of_liStep?_of_isMStep_eq_true hu hs hm k, liIterate_succ_of_liStep? hs]
end LIStepInfoAndTrace

end BMITerm

/-! ### The trace algebra `ABMI`, trace invariant `traceInv`, and $\mathbf{BMI}$-algebra laws -/

/-- The trace algebra carrier
$\mathcal{A}_{\mathbf{BMI}} = \mathcal{N}_{\mathbf{BMI}}(V) \sqcup
((\mathbb{N} \times \mathbb{N})^{\mathbb{N}} / {\sim_{\mathrm{tail}}})$ indexed by a distinguished
variable symbol $x \in V$. -/
inductive ABMI {V : Type*} (_x : V) : Type _
  /-- Inclusion of a normal $\mathbf{BMI}$-term $a \in \mathcal{N}_{\mathbf{BMI}}(V)$. -/
  | inl (a : NTerm V) : ABMI _x
  /-- Inclusion of a tail-equivalence class $q \in \mathrm{QTrace}$. -/
  | inr (q : QTrace) : ABMI _x

namespace ABMI

/-- Canonical equivalence identifying `ABMI x` with `NTerm V ⊕ QTrace`. -/
def equivSum {V : Type*} (x : V) : ABMI x ≃ NTerm V ⊕ QTrace where
  toFun | .inl a => Sum.inl a | .inr q => Sum.inr q
  invFun | Sum.inl a => .inl a | Sum.inr q => .inr q
  left_inv a := by cases a <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] theorem equivSum_inl {V : Type*} (x : V) (a : NTerm V) :
    equivSum x (.inl a) = Sum.inl a := rfl
@[simp, grind =] theorem equivSum_inr {V : Type*} (x : V) (q : QTrace) :
    equivSum x (.inr q) = Sum.inr q := rfl
@[simp, grind =] theorem equivSum_symm_inl {V : Type*} (x : V) (a : NTerm V) :
    (equivSum x).symm (Sum.inl a) = .inl a := rfl
@[simp, grind =] theorem equivSum_symm_inr {V : Type*} (x : V) (q : QTrace) :
    (equivSum x).symm (Sum.inr q) = .inr q := rfl

end ABMI

section TraceInvAndAlgebra

variable {V : Type*} [DecidableEq V]

/-- The $x$-trace invariant
$\mathrm{Tr}_x : \mathcal{T}_{\mathbf{BMI}}(V) \to \mathcal{A}_{\mathbf{BMI}}$. -/
noncomputable def traceInv (x : V) (u : BMITerm V) : ABMI x :=
  @dite _ u.HasLINormal (Classical.propDecidable _)
    (fun h ↦ .inl (u.liNormalOf h)) (fun _ ↦ .inr (QTrace.mk (u.trace x)))
theorem traceInv_def (x : V) (u : BMITerm V) :
    traceInv x u = @dite _ u.HasLINormal (Classical.propDecidable _)
      (fun h ↦ .inl (u.liNormalOf h)) (fun _ ↦ .inr (QTrace.mk (u.trace x))) := rfl

/-- On normal terms `u`, `traceInv x u` is `ABMI.inl ⟨u, hu⟩`. -/
theorem traceInv_of_isNormal (x : V) {u : BMITerm V} (hu : u.IsNormal) :
    traceInv x u = .inl ⟨u, hu⟩ := by
  have h : u.HasLINormal := .of_isNormal hu
  rw [traceInv_def]; split_ifs; congr 1; ext; exact u.val_liNormalOf_eq h (n := 0) hu
/-- On non-normalizing terms `u`, `traceInv x u` is `ABMI.inr (QTrace.mk (u.trace x))`. -/
theorem traceInv_of_not_hasLINormal (x : V) {u : BMITerm V} (hu : ¬ u.HasLINormal) :
    traceInv x u = .inr (QTrace.mk (u.trace x)) := by rw [traceInv_def]; split_ifs; rfl

/-- Characterization of when `traceInv x u` lies in `NTerm V`. -/
theorem traceInv_eq_inl_iff (x : V) {u : BMITerm V} {N : NTerm V} :
    traceInv x u = .inl N ↔ ∃ n : ℕ, u.liIterate n = N.val := by
  by_cases h : u.HasLINormal
  · rcases u.exists_liIterate_eq_liNormalOf h with ⟨n₀, _, hn₀⟩
    have heq : traceInv x u = .inl (u.liNormalOf h) := by rw [traceInv_def]; split_ifs; rfl
    rw [heq, ABMI.inl.injEq]
    refine ⟨fun hN ↦ ⟨n₀, hn₀.trans (congrArg NTerm.val hN)⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    ext; exact (u.val_liNormalOf_eq h (by rw [hn]; exact N.isNormal)).trans hn
  · rw [traceInv_of_not_hasLINormal x h]; simp only [reduceCtorEq, false_iff]
    rintro ⟨n, hn⟩; exact h ⟨n, by rw [hn]; exact N.isNormal⟩
/-- Characterization of when `traceInv x u` lies in `QTrace`. -/
theorem traceInv_eq_inr_iff (x : V) {u : BMITerm V} {q : QTrace} :
    traceInv x u = .inr q ↔ ¬ u.HasLINormal ∧ QTrace.mk (u.trace x) = q := by
  by_cases h : u.HasLINormal
  · have heq : traceInv x u = .inl (u.liNormalOf h) := by rw [traceInv_def]; split_ifs; rfl
    rw [heq]; exact ⟨fun hc ↦ (by nomatch hc), fun ⟨hna, _⟩ ↦ absurd h hna⟩
  · rw [traceInv_of_not_hasLINormal x h, ABMI.inr.injEq]; exact ⟨fun hq ↦ ⟨h, hq⟩, And.right⟩
/-- Invariance of `traceInv x` under a single leftmost-innermost step $u \to_{\mathrm{li}} v$. -/
theorem traceInv_eq_of_liStep (x : V) {u v : BMITerm V} (hs : u.LIStep v) :
    traceInv x u = traceInv x v := by
  by_cases hu : u.HasLINormal
  · rcases u.exists_liIterate_eq_liNormalOf hu with ⟨n, _, hn⟩
    cases n with
    | zero =>
      have hnorm : u.IsNormal := by
        have := (u.liNormalOf hu).isNormal; rwa [← hn, BMITerm.liIterate_zero] at this
      exact absurd (BMITerm.liStep?_eq_none_iff_isNormal.mpr hnorm) (by rw [hs]; simp)
    | succ n =>
      have hueq : traceInv x u = .inl (u.liNormalOf hu) := (traceInv_eq_inl_iff x).mpr ⟨n + 1, hn⟩
      rw [BMITerm.liIterate_succ_of_liStep? hs] at hn
      exact hueq.trans ((traceInv_eq_inl_iff x).mpr ⟨n, hn⟩).symm
  · have hv : ¬ v.HasLINormal := mt (BMITerm.hasLINormal_iff_of_liStep hs).mpr hu
    rw [traceInv_of_not_hasLINormal x hu, traceInv_of_not_hasLINormal x hv, ABMI.inr.injEq,
      QTrace.mk_eq_mk_iff]
    exact BMITerm.tailEquiv_trace_of_liStep x hu hs
/-- Invariance of `traceInv x` along leftmost-innermost iterates `u.liIterate n`. -/
theorem traceInv_liIterate (x : V) (u : BMITerm V) (n : ℕ) :
    traceInv x (u.liIterate n) = traceInv x u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    cases h : u.liStep? with
    | none => rw [BMITerm.liIterate_of_isNormal (BMITerm.liStep?_eq_none_iff_isNormal.mp h)]
    | some u' =>
      rw [BMITerm.liIterate_succ_of_liStep? h, ih u']; exact (traceInv_eq_of_liStep x h).symm
/-- Binary operation $\star_x : \mathcal{A}_{\mathbf{BMI}} \times \mathcal{A}_{\mathbf{BMI}} \to
\mathcal{A}_{\mathbf{BMI}}$ on the trace algebra `ABMI x`. -/
noncomputable def mulABMI (x : V) : ABMI x → ABMI x → ABMI x
  | .inr q, _ => .inr q
  | .inl a, .inr q => .inr (shiftQ (a.val.countVar x) q)
  | .inl a, .inl b => traceInv x (a.val * b.val)
@[simp, grind =] theorem mulABMI_inr (x : V) (q : QTrace) (b : ABMI x) :
    mulABMI x (.inr q) b = .inr q := rfl
@[simp, grind =] theorem mulABMI_inl_inr (x : V) (a : NTerm V) (q : QTrace) :
    mulABMI x (.inl a) (.inr q) = .inr (shiftQ (a.val.countVar x) q) := rfl
@[simp, grind =] theorem mulABMI_inl_inl (x : V) (a b : NTerm V) :
    mulABMI x (.inl a) (.inl b) = traceInv x (a.val * b.val) := rfl
/-- Multiplicativity of the trace invariant:
$\mathrm{Tr}_x(u v) = \mathrm{Tr}_x(u) \star_x \mathrm{Tr}_x(v)$ for all
$u, v \in \mathcal{T}_{\mathbf{BMI}}(V)$. -/
theorem traceInv_mul (x : V) (u v : BMITerm V) :
    traceInv x (u * v) = mulABMI x (traceInv x u) (traceInv x v) := by
  by_cases hu : u.HasLINormal
  · rcases u.exists_liIterate_eq_liNormalOf hu with ⟨n, hmin_u, hnu⟩
    let N := u.liNormalOf hu
    have hu_eq : traceInv x u = .inl N := (traceInv_eq_inl_iff x).mpr ⟨n, hnu⟩
    have hstep_u : traceInv x (u * v) = traceInv x (N.val * v) := by
      rw [← traceInv_liIterate x (u * v) n]
      have hiter := BMITerm.liIterate_mul_of_liIterate_isNormal_left (v := v) hmin_u 0
      rw [Nat.add_zero, hnu, BMITerm.liIterate_zero] at hiter; rw [hiter]
    rw [hu_eq, hstep_u]; by_cases hv : v.HasLINormal
    · rcases v.exists_liIterate_eq_liNormalOf hv with ⟨m, hmin_v, hmv⟩
      let N' := v.liNormalOf hv
      have hv_eq : traceInv x v = .inl N' := (traceInv_eq_inl_iff x).mpr ⟨m, hmv⟩
      rw [hv_eq, mulABMI_inl_inl, ← traceInv_liIterate x (N.val * v) m]
      have hiter := BMITerm.liIterate_mul_of_isNormal_left_of_liIterate_isNormal_right
        N.isNormal hmin_v 0
      rw [Nat.add_zero, hmv, BMITerm.liIterate_zero] at hiter; rw [hiter]
    · rw [traceInv_of_not_hasLINormal x hv, mulABMI_inl_inr]
      have hnv : ¬ (N.val * v).HasLINormal := fun ⟨k, hk⟩ ↦ by
        rw [BMITerm.liIterate_mul_of_isNormal_left_of_not_hasLINormal_right N.isNormal hv k,
          BMITerm.isNormal_mul_iff] at hk
        exact hv ⟨k, hk.2.2⟩
      rw [traceInv_of_not_hasLINormal x hnv, ABMI.inr.injEq, shiftQ_mk, QTrace.mk_eq_mk_iff]
      have hm_eq := BMITerm.mStepIndex_eq_of_isMStep_liIterate_eq hv hnv fun k ↦ by
        rw [BMITerm.liIterate_mul_of_isNormal_left_of_not_hasLINormal_right N.isNormal hv,
          BMITerm.isMStep_mul_of_isNormal_left_of_not_isNormal_right N.isNormal
            (fun h ↦ hv ⟨k, h⟩)]
      have htr_eq : (N.val * v).trace x = shiftSeq (N.val.countVar x) (v.trace x) := by
        funext i; have hidx : (N.val * v).mStepIndex i = v.mStepIndex i := (congrFun hm_eq i).symm
        have hvn : ¬ (v.liIterate (v.mStepIndex i)).IsNormal := fun h ↦ hv ⟨v.mStepIndex i, h⟩
        have hmul_info : ((N.val * v).liIterate ((N.val * v).mStepIndex i)).liStepInfo x 0 =
            some (N.val * v.liIterate (v.mStepIndex i + 1),
              some ((v.trace x i).1 + N.val.countVar x, (v.trace x i).2)) := by
          rw [hidx, BMITerm.liIterate_mul_of_isNormal_left_of_not_hasLINormal_right N.isNormal hv,
            BMITerm.liStepInfo_mul_of_isNormal_left_of_not_isNormal_right x 0 N.isNormal hvn,
            BMITerm.liStepInfo_add_beforeX x 0 (N.val.countVar x),
            BMITerm.liStepInfo_mStepIndex x hv i]; rfl
        rw [BMITerm.trace_def, hmul_info, shiftSeq_apply]
      rw [htr_eq]
  · rw [traceInv_of_not_hasLINormal x hu, mulABMI_inr]
    have hnuv : ¬ (u * v).HasLINormal := fun ⟨k, hk⟩ ↦ by
      rw [BMITerm.liIterate_mul_of_not_hasLINormal_left hu v k, BMITerm.isNormal_mul_iff] at hk
      exact hu ⟨k, hk.2.1⟩
    rw [traceInv_of_not_hasLINormal x hnuv, ABMI.inr.injEq, QTrace.mk_eq_mk_iff]
    have hm_eq := BMITerm.mStepIndex_eq_of_isMStep_liIterate_eq hu hnuv fun k ↦ by
      rw [BMITerm.liIterate_mul_of_not_hasLINormal_left hu v,
        BMITerm.isMStep_mul_of_not_isNormal_left (fun h ↦ hu ⟨k, h⟩)]
    have htr_eq : (u * v).trace x = u.trace x := by
      funext i; have hidx : (u * v).mStepIndex i = u.mStepIndex i := (congrFun hm_eq i).symm
      have hun : ¬ (u.liIterate (u.mStepIndex i)).IsNormal := fun h ↦ hu ⟨u.mStepIndex i, h⟩
      have hmul_info : ((u * v).liIterate ((u * v).mStepIndex i)).liStepInfo x 0 =
          some (u.liIterate (u.mStepIndex i + 1) * v, some (u.trace x i)) := by
        rw [hidx, BMITerm.liIterate_mul_of_not_hasLINormal_left hu v,
          BMITerm.liStepInfo_mul_of_not_isNormal_left x 0 hun v,
          BMITerm.liStepInfo_mStepIndex x hu i]; rfl
      rw [BMITerm.trace_def, hmul_info]
    rw [htr_eq]

namespace ABMI

/-- Binary multiplication $\star_x$ on `ABMI x`. -/
noncomputable instance instMul (x : V) : Mul (ABMI x) := ⟨mulABMI x⟩
theorem mul_def (x : V) (a b : ABMI x) : a * b = mulABMI x a b := rfl
@[simp, grind =] theorem inr_mul (x : V) (q : QTrace) (b : ABMI x) :
    (.inr q : ABMI x) * b = .inr q := rfl
@[simp, grind =] theorem inl_mul_inr (x : V) (a : NTerm V) (q : QTrace) :
    (.inl a : ABMI x) * .inr q = .inr (shiftQ (a.val.countVar x) q) := rfl
theorem inl_mul_inl (x : V) (a b : NTerm V) :
    (.inl a : ABMI x) * .inl b = traceInv x (a.val * b.val) := rfl
/-- $\mathbf{B}$-algebra structure on `ABMI x` with composition combinator `ABMI.inl NTerm.bConst`.
-/
noncomputable instance instBAlgebra (x : V) : BAlgebra (ABMI x) where
  bComb := .inl .bConst
  mul_bComb a b c := by
    rcases a with na | qa
    · have hba_norm : (BMITerm.bConst * na.val).IsNormal := by simp [na.isNormal]
      have hba : (.inl .bConst : ABMI x) * .inl na = .inl ⟨.bConst * na.val, hba_norm⟩ :=
        traceInv_of_isNormal x hba_norm
      rw [hba]; rcases b with nb | qb
      · have hbab_norm : (BMITerm.bConst * na.val * nb.val).IsNormal := by
          simp [na.isNormal, nb.isNormal]
        have hbab : (.inl ⟨.bConst * na.val, hba_norm⟩ : ABMI x) * .inl nb =
            .inl ⟨.bConst * na.val * nb.val, hbab_norm⟩ := traceInv_of_isNormal x hbab_norm
        rw [hbab]; rcases c with nc | qc
        · rw [inl_mul_inl, traceInv_eq_of_liStep x
              (BMITerm.liStep?_bConst_mul_of_isNormal na.isNormal nb.isNormal nc.isNormal),
            traceInv_mul, traceInv_mul, traceInv_of_isNormal x na.isNormal,
            traceInv_of_isNormal x nb.isNormal, traceInv_of_isNormal x nc.isNormal]; rfl
        · simp [shiftQ_add]
      · simp
    · simp
/-- $\mathbf{BM}$-algebra structure on `ABMI x` with self-application combinator
`ABMI.inl NTerm.mConst`. -/
noncomputable instance instBMAlgebra (x : V) : BMAlgebra (ABMI x) where
  mComb := .inl .mConst
  mul_mComb a := by
    rcases a with na | qa
    · rw [inl_mul_inl, inl_mul_inl]
      exact traceInv_eq_of_liStep x (BMITerm.liStep?_mConst_mul_of_isNormal na.isNormal)
    · simp
/-- $\mathbf{BI}$-algebra structure on `ABMI x` with identity combinator `ABMI.inl NTerm.iConst`. -/
noncomputable instance instBIAlgebra (x : V) : BIAlgebra (ABMI x) where
  iComb := .inl .iConst
  mul_iComb a := by
    rcases a with na | qa
    · rw [inl_mul_inl, NTerm.val_iConst,
        traceInv_eq_of_liStep x (BMITerm.liStep?_iConst_mul_of_isNormal na.isNormal),
        traceInv_of_isNormal x na.isNormal]
    · simp
/-- $(\mathcal{A}_{\mathbf{BMI}}, \star_x, \mathbf{B}, \mathbf{M}, \mathbf{I})$ forms a
$\mathbf{BMI}$-algebra. -/
noncomputable instance instBMIAlgebra (x : V) : BMIAlgebra (ABMI x) := {}
theorem bComb_eq (x : V) : (bComb : ABMI x) = .inl .bConst := rfl
theorem mComb_eq (x : V) : (mComb : ABMI x) = .inl .mConst := rfl
theorem iComb_eq (x : V) : (iComb : ABMI x) = .inl .iConst := rfl
/-- Left-multiplying $r \ge 1$ times by `ABMI.inr q` absorbs any right argument to `ABMI.inr q`. -/
theorem iterMulLeft_inr (x : V) (q : QTrace) {r : ℕ} (hr : 0 < r) (b : ABMI x) :
    iterMulLeft (.inr q : ABMI x) r b = .inr q := by
  cases r with | zero => omega | succ _ => simp
/-- Iterated left application of `ABMI.inl (NTerm.var x)` to `ABMI.inr q` shifts `q` by $r$. -/
@[simp, grind =] theorem iterMulLeft_var_inr (x : V) (r : ℕ) (q : QTrace) :
    iterMulLeft (.inl (.var x) : ABMI x) r (.inr q) = .inr (shiftQ r q) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterMulLeft_succ, ih, inl_mul_inr, NTerm.val_var, BMITerm.countVar_var_self, shiftQ_add,
      Nat.add_comm 1 r]
end ABMI

@[simp, grind =] theorem traceInv_var (x y : V) : traceInv x (.var y) = .inl (.var y) :=
  traceInv_of_isNormal x (BMITerm.isNormal_var y)
@[simp, grind =] theorem traceInv_bConst (x : V) : traceInv x (.bConst : BMITerm V) = bComb :=
  traceInv_of_isNormal x BMITerm.isNormal_bConst
@[simp, grind =] theorem traceInv_mConst (x : V) : traceInv x (.mConst : BMITerm V) = mComb :=
  traceInv_of_isNormal x BMITerm.isNormal_mConst
@[simp, grind =] theorem traceInv_iConst (x : V) : traceInv x (.iConst : BMITerm V) = iComb :=
  traceInv_of_isNormal x BMITerm.isNormal_iConst
/-- Multiplicativity of `traceInv x` written with magma multiplication `*` on `ABMI x`. -/
@[simp, grind =] theorem traceInv_mul_eq (x : V) (u v : BMITerm V) :
    traceInv x (u * v) = traceInv x u * traceInv x v := traceInv_mul x u v
/-- `traceInv x` coincides with algebraic evaluation `BMITerm.eval` in `ABMI x` under the variable
valuation `y ↦ ABMI.inl (NTerm.var y)`. -/
theorem traceInv_eq_eval (x : V) (t : BMITerm V) :
    traceInv x t = t.eval (fun y ↦ (.inl (.var y) : ABMI x)) := by
  induction t with | var _ | bConst | mConst | iConst => simp | app u v ihu ihv => simp [ihu, ihv]
/-- One-step weak reduction preserves the trace invariant `traceInv x`. -/
theorem traceInv_eq_of_weakStep (x : V) {u v : BMITerm V} (h : u.WeakStep v) :
    traceInv x u = traceInv x v := by
  rw [traceInv_eq_eval, traceInv_eq_eval]; exact BMITerm.eval_eq_of_weakStep _ h
/-- Multi-step weak reduction preserves the trace invariant `traceInv x`. -/
theorem traceInv_eq_of_weakRed (x : V) {u v : BMITerm V} (h : u.WeakRed v) :
    traceInv x u = traceInv x v := by
  rw [traceInv_eq_eval, traceInv_eq_eval]; exact BMITerm.eval_eq_of_weakRed _ h
/-- Invariance of the trace invariant under weak equivalence: if $u =_w v$, then
$\mathrm{Tr}_x(u) = \mathrm{Tr}_x(v)$. -/
theorem traceInv_eq_of_weakEq (x : V) {u v : BMITerm V} (h : u.WeakEq v) :
    traceInv x u = traceInv x v := by
  rw [traceInv_eq_eval, traceInv_eq_eval]; exact BMITerm.eval_eq_of_weakEq _ h
/-- Bundled $\mathbf{BMI}$-algebra homomorphism $\mathcal{T}_{\mathbf{BMI}}(V) / {=_w} \to
\mathcal{A}_{\mathbf{BMI}}$ induced by `traceInv x`. -/
noncomputable def traceInvHom (x : V) : BMIHom (BMIQuot V) (ABMI x) :=
  BMIQuot.lift fun y ↦ .inl (.var y)
@[simp, grind =] theorem traceInvHom_mk (x : V) (t : BMITerm V) :
    traceInvHom x (BMIQuot.mk t) = traceInv x t := (traceInv_eq_eval x t).symm
/-- Action of `traceInv x` on left-multiplication by `.var x`. -/
theorem traceInv_var_mul (x : V) (t : BMITerm V) :
    traceInv x (.var x * t) = (.inl (.var x) : ABMI x) * traceInv x t := by
  rw [traceInv_mul_eq, traceInv_var]
/-- Action of `traceInv x` on $r$-fold left-multiplication `iterMulLeft (.var x) r t`. -/
theorem traceInv_iterMulLeft_var (x : V) (r : ℕ) (t : BMITerm V) :
    traceInv x (iterMulLeft (.var x) r t) =
      iterMulLeft (.inl (.var x) : ABMI x) r (traceInv x t) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterMulLeft_succ, traceInv_var_mul, ih, iterMulLeft_succ]
/-- Explicit value of `traceInv x (iterMulLeft (.var x) r t)` when `traceInv x t = ABMI.inl N`. -/
theorem traceInv_iterMulLeft_var_of_eq_inl (x : V) {t : BMITerm V} {N : NTerm V}
    (h : traceInv x t = .inl N) (r : ℕ) :
    traceInv x (iterMulLeft (.var x) r t) =
      .inl ⟨iterMulLeft (.var x) r N.val, BMITerm.isNormal_iterMulLeft_var x r N.isNormal⟩ := by
  rw [traceInv_iterMulLeft_var, h]; induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterMulLeft_succ, ih, ABMI.inl_mul_inl, NTerm.val_var]; dsimp only
    rw [← iterMulLeft_succ,
      traceInv_of_isNormal x (BMITerm.isNormal_iterMulLeft_var x (r + 1) N.isNormal)]
/-- Explicit value of `traceInv x (iterMulLeft (.var x) r t)` when `traceInv x t = ABMI.inr q`. -/
theorem traceInv_iterMulLeft_var_of_eq_inr (x : V) {t : BMITerm V} {q : QTrace}
    (h : traceInv x t = .inr q) (r : ℕ) :
    traceInv x (iterMulLeft (.var x) r t) = .inr (shiftQ r q) := by
  rw [traceInv_iterMulLeft_var, h, ABMI.iterMulLeft_var_inr]
/-- The non-terminating self-application $\mathbf{M}\mathbf{M}$ has trace invariant equal to the
constant-zero trace class `ABMI.inr QTrace.constZero`. -/
theorem traceInv_mComb_mul_mComb (x : V) :
    traceInv x (.mConst * .mConst : BMITerm V) = .inr QTrace.constZero := by
  let omegaTerm : BMITerm V := .mConst * .mConst
  have hstep : omegaTerm.liStep? = some omegaTerm :=
    BMITerm.liStep?_mConst_mul_of_isNormal BMITerm.isNormal_mConst
  have hiter : ∀ n : ℕ, omegaTerm.liIterate n = omegaTerm := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [BMITerm.liIterate_succ_of_liStep? hstep, ih]
  have hnot_norm : ¬ omegaTerm.HasLINormal := fun ⟨n, hn⟩ ↦ by
    rw [hiter n] at hn; exact hn.1 trivial
  rw [traceInv_of_not_hasLINormal x hnot_norm, ABMI.inr.injEq, QTrace.constZero_def]
  congr 1; funext i
  rw [BMITerm.trace_def, hiter,
    BMITerm.liStepInfo_mConst_mul_of_isNormal x 0 BMITerm.isNormal_mConst,
    BMITerm.countVar_mConst]

end TraceInvAndAlgebra

end CombinatoryLogic
