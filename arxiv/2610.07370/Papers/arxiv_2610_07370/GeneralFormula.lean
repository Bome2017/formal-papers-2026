module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07370.Defs
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# General Expectation Formula for Coverage Depth

Formalizes maximal dimension-increasing subspace chains (`FlagChain`, `TailFlagChain`), the
single-step transition probability (`dimension_increasing_prob`), chain probability and joint
waiting-time product formulas, the general coverage depth expectation formula
(`coverageDepth_eq_sum_flagChain`), and chain marginal identities for optimality proofs.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Function

section FlagChains
private lemma finrank_chain_add_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {m : ℕ} (f : Fin (m + 1) → Submodule F V)
    (hlt : ∀ i : Fin m, f i.castSucc < f i.succ) :
    ∀ {a b : ℕ} (_ : a ≤ b) (hb : b ≤ m),
      Module.finrank F (f ⟨a, by omega⟩) + (b - a) ≤ Module.finrank F (f ⟨b, by omega⟩) := by
  intro a b hab hb; induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab'
    · simp
    · have ihb := ih (Nat.lt_succ_iff.mp hab') (Nat.le_of_succ_le hb)
      have hstep := Submodule.finrank_lt_finrank_of_lt (hlt ⟨b, hb⟩)
      change Module.finrank F (f ⟨b, by omega⟩) < Module.finrank F (f ⟨b + 1, by omega⟩) at hstep
      omega
private lemma finrank_chain_eq_add {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {m : ℕ} (f : Fin (m + 1) → Submodule F V)
    (hlt : ∀ i : Fin m, f i.castSucc < f i.succ)
    (hlast : Module.finrank F (f (Fin.last m)) = Module.finrank F (f 0) + m) (i : Fin (m + 1)) :
    Module.finrank F (f i) = Module.finrank F (f 0) + i := by
  have h1 := finrank_chain_add_le f hlt (Nat.zero_le i.1) (Nat.le_of_lt_succ i.2)
  have h2 := finrank_chain_add_le f hlt (Nat.le_of_lt_succ i.2) le_rfl
  change Module.finrank F (f 0) + (i.1 - 0) ≤ Module.finrank F (f i) at h1
  change Module.finrank F (f i) + (m - i.1) ≤ Module.finrank F (f (Fin.last m)) at h2
  have hi := Nat.le_of_lt_succ i.2; omega
/-- A maximal chain of dimension-increasing subspaces `⊥ = V_0 < V_1 < ... < V_k = ⊤` in `V`. -/
structure FlagChain (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  /-- Underlying sequence of subspaces indexed by `0, 1, ..., dim V`. -/
  toFun : Fin (Module.finrank F V + 1) → Submodule F V
  /-- The chain starts at `⊥`. -/
  zero_eq : toFun 0 = ⊥
  /-- The chain ends at `⊤`. -/
  last_eq : toFun (Fin.last (Module.finrank F V)) = ⊤
  /-- Each consecutive inclusion is strict. -/
  step_lt : ∀ i : Fin (Module.finrank F V), toFun i.castSucc < toFun i.succ
instance instDFunLikeFlagChain {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    DFunLike (FlagChain F V) (Fin (Module.finrank F V + 1)) (fun _ ↦ Submodule F V) where
  coe S := S.toFun
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr
/-- Extensionality for `FlagChain`. -/
@[ext] theorem FlagChain.ext {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S₁ S₂ : FlagChain F V} (h : ∀ i, S₁ i = S₂ i) : S₁ = S₂ := DFunLike.ext S₁ S₂ h
/-- Evaluating `FlagChain.mk` as a function. -/
@[simp] theorem FlagChain.coe_mk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : Fin (Module.finrank F V + 1) → Submodule F V) (h0 : f 0 = ⊥)
    (hlast : f (Fin.last (Module.finrank F V)) = ⊤)
    (hlt : ∀ i : Fin (Module.finrank F V), f i.castSucc < f i.succ)
    (i : Fin (Module.finrank F V + 1)) : (FlagChain.mk f h0 hlast hlt) i = f i := rfl
/-- The initial subspace of a `FlagChain` is `⊥`. -/
@[simp] theorem FlagChain.zero_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V) : S 0 = ⊥ := S.zero_eq
/-- The terminal subspace of a `FlagChain` is `⊤`. -/
@[simp] theorem FlagChain.last_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V) : S (Fin.last (Module.finrank F V)) = ⊤ := S.last_eq
/-- Consecutive subspaces in a `FlagChain` satisfy strict inclusion. -/
theorem FlagChain.step_lt_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V) (i : Fin (Module.finrank F V)) : S i.castSucc < S i.succ := S.step_lt i
/-- Every `FlagChain` is strictly monotone. -/
theorem FlagChain.strictMono {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V) : StrictMono S := Fin.strictMono_iff_lt_succ.mpr S.step_lt_apply
/-- Every `FlagChain` is monotone. -/
theorem FlagChain.mono {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V) : Monotone S := S.strictMono.monotone
/-- Every non-terminal subspace `S i.castSucc` in a `FlagChain` is proper. -/
theorem FlagChain.ne_top_of_castSucc {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V) (i : Fin (Module.finrank F V)) : S i.castSucc ≠ ⊤ :=
  (lt_of_lt_of_le (S.step_lt_apply i) le_top).ne
/-- Every subspace `S i` in a `FlagChain` has dimension `i`. -/
theorem finrank_flagChain {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (S : FlagChain F V) (i : Fin (Module.finrank F V + 1)) :
    Module.finrank F (S i) = i := by
  have h := finrank_chain_eq_add S S.step_lt_apply
    (by rw [S.zero_apply, S.last_apply, finrank_bot, finrank_top, zero_add]) i
  rw [S.zero_apply, finrank_bot, zero_add] at h; exact h
noncomputable instance instFintypeFlagChain {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] : Fintype (FlagChain F V) := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  have : Finite (FlagChain F V) := Finite.of_injective _ DFunLike.coe_injective
  exact Fintype.ofFinite _
/-- A dimension-increasing chain of subspaces starting from `W` and ending at `⊤`. -/
structure TailFlagChain (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) where
  /-- Underlying sequence of subspaces from `W` to `⊤`. -/
  toFun : Fin (Module.finrank F V - Module.finrank F W + 1) → Submodule F V
  /-- The chain starts at `W`. -/
  zero_eq : toFun 0 = W
  /-- The chain ends at `⊤`. -/
  last_eq : toFun (Fin.last (Module.finrank F V - Module.finrank F W)) = ⊤
  /-- Each consecutive inclusion is strict. -/
  step_lt : ∀ i : Fin (Module.finrank F V - Module.finrank F W), toFun i.castSucc < toFun i.succ
instance instDFunLikeTailFlagChain {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} :
    DFunLike (TailFlagChain F W) (Fin (Module.finrank F V - Module.finrank F W + 1))
      (fun _ ↦ Submodule F V) where
  coe S := S.toFun
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr
/-- Extensionality for `TailFlagChain`. -/
@[ext] theorem TailFlagChain.ext {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} {S₁ S₂ : TailFlagChain F W} (h : ∀ i, S₁ i = S₂ i) : S₁ = S₂ :=
  DFunLike.ext S₁ S₂ h
/-- Evaluating `TailFlagChain.mk` as a function. -/
@[simp] theorem TailFlagChain.coe_mk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (f : Fin (Module.finrank F V - Module.finrank F W + 1) → Submodule F V)
    (h0 : f 0 = W) (hlast : f (Fin.last (Module.finrank F V - Module.finrank F W)) = ⊤)
    (hlt : ∀ i : Fin (Module.finrank F V - Module.finrank F W), f i.castSucc < f i.succ)
    (i : Fin (Module.finrank F V - Module.finrank F W + 1)) :
    (TailFlagChain.mk f h0 hlast hlt) i = f i := rfl
/-- The initial subspace of a `TailFlagChain F W` is `W`. -/
@[simp] theorem TailFlagChain.zero_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (S : TailFlagChain F W) : S 0 = W := S.zero_eq
/-- The terminal subspace of a `TailFlagChain F W` is `⊤`. -/
@[simp] theorem TailFlagChain.last_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (S : TailFlagChain F W) :
    S (Fin.last (Module.finrank F V - Module.finrank F W)) = ⊤ := S.last_eq
/-- Consecutive subspaces in a `TailFlagChain` satisfy strict inclusion. -/
theorem TailFlagChain.step_lt_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (S : TailFlagChain F W)
    (i : Fin (Module.finrank F V - Module.finrank F W)) : S i.castSucc < S i.succ := S.step_lt i
/-- Every `TailFlagChain` is strictly monotone. -/
theorem TailFlagChain.strictMono {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (S : TailFlagChain F W) : StrictMono S :=
  Fin.strictMono_iff_lt_succ.mpr S.step_lt_apply
/-- Every `TailFlagChain` is monotone. -/
theorem TailFlagChain.mono {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (S : TailFlagChain F W) : Monotone S := S.strictMono.monotone
/-- Every non-terminal subspace `S i.castSucc` in a `TailFlagChain` is proper. -/
theorem TailFlagChain.ne_top_of_castSucc {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} (S : TailFlagChain F W)
    (i : Fin (Module.finrank F V - Module.finrank F W)) : S i.castSucc ≠ ⊤ :=
  (lt_of_lt_of_le (S.step_lt_apply i) le_top).ne
/-- Every subspace `S i` in a `TailFlagChain F W` has dimension `finrank F W + i`. -/
theorem finrank_tailFlagChain {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {W : Submodule F V} (S : TailFlagChain F W)
    (i : Fin (Module.finrank F V - Module.finrank F W + 1)) :
    Module.finrank F (S i) = Module.finrank F W + i := by
  have hle : Module.finrank F W ≤ Module.finrank F V := Submodule.finrank_le W
  have h := finrank_chain_eq_add S S.step_lt_apply
    (by rw [S.zero_apply, S.last_apply, finrank_top]; omega) i
  rw [S.zero_apply] at h; exact h
noncomputable instance instFintypeTailFlagChain {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite V] (W : Submodule F V) : Fintype (TailFlagChain F W) := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  have : Finite (TailFlagChain F W) := Finite.of_injective _ DFunLike.coe_injective
  exact Fintype.ofFinite _
noncomputable instance instUniqueTailFlagChainTop {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] : Unique (TailFlagChain F (⊤ : Submodule F V)) where
  default :=
    { toFun := fun _ ↦ ⊤, zero_eq := rfl, last_eq := rfl
      step_lt := fun i ↦ by
        exfalso; have := i.2
        have : Module.finrank F (⊤ : Submodule F V) = Module.finrank F V := finrank_top _ _
        omega }
  uniq S := TailFlagChain.ext fun i ↦ by
    have : Module.finrank F (⊤ : Submodule F V) = Module.finrank F V := finrank_top _ _
    have hi : i = 0 := Fin.ext (by have := i.2; omega)
    rw [hi, S.zero_apply]; rfl
/-- Equivalence between `FlagChain F V` and `TailFlagChain F ⊥`. -/
def flagChainEquivTailBot (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    FlagChain F V ≃ TailFlagChain F (⊥ : Submodule F V) where
  toFun S :=
    { toFun := fun i ↦ S ⟨i.1, by
        have := i.2; have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _; omega⟩
      zero_eq := S.zero_apply
      last_eq := by convert S.last_apply using 2; ext; simp
      step_lt := fun i ↦ S.step_lt_apply ⟨i.1, by
        have := i.2; have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _; omega⟩ }
  invFun T :=
    { toFun := fun i ↦ T ⟨i.1, by
        have := i.2; have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _; omega⟩
      zero_eq := T.zero_apply
      last_eq := by convert T.last_apply using 2; ext; simp
      step_lt := fun i ↦ T.step_lt_apply ⟨i.1, by
        have := i.2; have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _; omega⟩ }
  left_inv S := FlagChain.ext fun _ ↦ rfl
  right_inv T := TailFlagChain.ext fun _ ↦ rfl
/-- Evaluation of `flagChainEquivTailBot`. -/
@[simp] theorem flagChainEquivTailBot_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : FlagChain F V)
    (i : Fin (Module.finrank F V - Module.finrank F (⊥ : Submodule F V) + 1)) :
    flagChainEquivTailBot F V S i = S ⟨i.1, by
      have := i.2; have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _
      omega⟩ := by unfold flagChainEquivTailBot; rfl
/-- Evaluation of `(flagChainEquivTailBot F V).symm`. -/
@[simp] theorem flagChainEquivTailBot_symm_apply {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (T : TailFlagChain F (⊥ : Submodule F V)) (i : Fin (Module.finrank F V + 1)) :
    (flagChainEquivTailBot F V).symm T i = T ⟨i.1, by
      have := i.2; have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _
      omega⟩ := by unfold flagChainEquivTailBot; rfl
private def tailFlagChainStepEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {W U : Submodule F V} (hWU : W ≤ U)
    (hdimU : Module.finrank F U = Module.finrank F W + 1) :
    { S : TailFlagChain F W // S ⟨1, Nat.succ_lt_succ (Nat.sub_pos_of_lt (by
      have := Submodule.finrank_le U; omega))⟩ = U } ≃ TailFlagChain F U where
  toFun S :=
    { toFun := fun i ↦ S.1 ⟨i.1 + 1, by have := i.2; have := Submodule.finrank_le U; omega⟩
      zero_eq := by simpa using S.2
      last_eq := by
        convert S.1.last_apply using 2; ext; have := Submodule.finrank_le U; simp; omega
      step_lt := fun i ↦ S.1.step_lt_apply ⟨i.1 + 1, by
        have := i.2; have := Submodule.finrank_le U; omega⟩ }
  invFun T :=
    ⟨{ toFun := fun i ↦ if hi : i.1 = 0 then W else
          T ⟨i.1 - 1, by have := i.2; have := Submodule.finrank_le U; omega⟩
       zero_eq := by simp
       last_eq := by
         have hm : Module.finrank F V - Module.finrank F W ≠ 0 := by
           have := Submodule.finrank_le U; omega
         simp only [Fin.val_last, hm, ↓reduceDIte]
         convert T.last_apply using 2; ext; have := Submodule.finrank_le U; simp; omega
       step_lt := fun i ↦ by
         by_cases hi : i.1 = 0
         · simp only [Fin.val_castSucc, hi, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]
           change W < T 0; rw [T.zero_apply]
           exact lt_of_le_of_ne hWU fun heq ↦ by
             have := congrArg (fun M : Submodule F V ↦ Module.finrank F M) heq; omega
         · simp only [Fin.val_castSucc, hi, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
             Nat.add_sub_cancel]
           have hi' : i.1 - 1 < Module.finrank F V - Module.finrank F U := by
             have := i.2; omega
           exact lt_of_eq_of_lt (congrArg T (Fin.ext rfl))
             (lt_of_lt_of_eq (T.step_lt_apply ⟨i.1 - 1, hi'⟩)
               (congrArg T (Fin.ext (by simp; omega)))) }, by simp⟩
  left_inv S := Subtype.ext (TailFlagChain.ext fun i ↦ by
    rcases i with ⟨_ | k, hk⟩ <;> [simp [S.1.zero_apply]; simp])
  right_inv T := TailFlagChain.ext fun i ↦ by simp
end FlagChains

private lemma measurable_headTail {V : Type*} [MeasurableSpace V] :
    Measurable (headTailEquiv V) := by
  have hto : ⇑(headTailEquiv V) = fun ω ↦ (ω 0, fun n ↦ ω (n + 1)) := funext headTailEquiv_apply
  rw [hto]; exact Measurable.prodMk (measurable_pi_apply 0)
    (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1))
private def stepPrefix {V : Type*} (r : ℕ) (S : Set V) (B : Set (ℕ → V)) : Set (ℕ → V) :=
  {ω : ℕ → V | (∀ i < r, ω i ∈ S) ∧ (fun k ↦ ω (r + k)) ∈ B}
private lemma stepPrefix_zero {V : Type*} (S : Set V) (B : Set (ℕ → V)) :
    stepPrefix 0 S B = B := by ext ω; simp [stepPrefix]
private lemma stepPrefix_succ {V : Type*} (r : ℕ) (S : Set V) (B : Set (ℕ → V)) :
    stepPrefix (r + 1) S B = headTailEquiv V ⁻¹' (S ×ˢ stepPrefix r S B) := by
  ext ω; simp only [stepPrefix, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
    headTailEquiv_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0 (Nat.succ_pos _), fun i hi ↦ h1 (i + 1) (Nat.succ_lt_succ hi), ?_⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · rwa [show (fun k ↦ ω (r + 1 + k)) = fun k ↦ ω (r + k + 1) from funext fun k ↦ by
      congr 1; omega] at h2
  · rcases i with _ | j; exacts [h0, h1 j (Nat.lt_of_succ_lt_succ hi)]
  · rwa [show (fun k ↦ ω (r + k + 1)) = fun k ↦ ω (r + 1 + k) from funext fun k ↦ by
      congr 1; omega] at h2
private lemma measurableSet_stepPrefix {V : Type*} (r : ℕ) (S : Set V) {B : Set (ℕ → V)}
    (hB : let : MeasurableSpace V := ⊤; MeasurableSet B) :
    let : MeasurableSpace V := ⊤; MeasurableSet (stepPrefix r S B) := by
  let : MeasurableSpace V := ⊤; induction r with
  | zero => rw [stepPrefix_zero]; exact hB
  | succ r ih =>
    rw [stepPrefix_succ]; exact measurable_headTail (MeasurableSet.prod (by trivial) ih)
private lemma meas_stepPrefix {V : Type*} (P : PMF V) (r : ℕ) (S : Set V) {B : Set (ℕ → V)}
    (hB : let : MeasurableSpace V := ⊤; MeasurableSet B) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) (stepPrefix r S B)) =
      (let : MeasurableSpace V := ⊤; P.toMeasure S) ^ r *
        (let : MeasurableSpace V := ⊤; (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) B) := by
  let : MeasurableSpace V := ⊤; induction r with
  | zero => rw [stepPrefix_zero, pow_zero, one_mul]
  | succ r ih =>
    rw [stepPrefix_succ, (measurePreserving_headTail P).measure_preimage
        ((MeasurableSet.prod (by trivial) (measurableSet_stepPrefix r S hB)).nullMeasurableSet),
      Measure.prod_prod, ih, pow_succ', mul_assoc]

section SingleStepWaitingTime
variable (F : Type*) {V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
/-- First time index `r ≥ 0` at which `ω r` leaves the subspace `W`, or `⊤`. -/
def firstExitTime (W : Submodule F V) (ω : ℕ → V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | ω r ∉ W})
/-- Definitional unfolding of `firstExitTime`. -/
theorem firstExitTime_def (W : Submodule F V) (ω : ℕ → V) :
    firstExitTime F W ω = sInf ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | ω r ∉ W}) := by
  unfold firstExitTime; rfl
/-- The subspace spanned by `W` and the first vector of `ω` outside `W`. -/
def nextSubspace (W : Submodule F V) (ω : ℕ → V) : Submodule F V :=
  W ⊔ F ∙ ω (firstExitTime F W ω).toNat
/-- Definitional unfolding of `nextSubspace`. -/
theorem nextSubspace_def (W : Submodule F V) (ω : ℕ → V) :
    nextSubspace F W ω = W ⊔ F ∙ ω (firstExitTime F W ω).toNat := by
  unfold nextSubspace; rfl
variable {F}
private lemma firstExitTime_eq_coe_iff (W : Submodule F V) (ω : ℕ → V) (r : ℕ) :
    firstExitTime F W ω = (r : ℕ∞) ↔ (∀ i < r, ω i ∈ W) ∧ ω r ∉ W := by
  refine ⟨fun h ↦ ?_, fun ⟨hprev, hr⟩ ↦ le_antisymm
    (firstExitTime_def F W ω ▸ sInf_le ⟨r, hr, rfl⟩) (firstExitTime_def F W ω ▸ le_sInf
      fun _ ⟨s, hs, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr (not_lt.mp fun hlt ↦ hs (hprev s hlt)))⟩
  have hne : {s : ℕ | ω s ∉ W}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact WithTop.top_ne_coe ((firstExitTime_def F W ω ▸ by simp [hempty] :
      firstExitTime F W ω = ⊤) ▸ h)
  have hinf : firstExitTime F W ω = ↑(sInf {s : ℕ | ω s ∉ W}) := by
    rw [firstExitTime_def]
    exact le_antisymm (sInf_le ⟨_, Nat.sInf_mem hne, rfl⟩)
      (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hs))
  rw [hinf, Nat.cast_inj] at h
  exact ⟨fun i hi ↦ not_not.mp fun hm ↦ absurd (h ▸ Nat.sInf_le hm) (not_le_of_gt hi),
    h ▸ Nat.sInf_mem hne⟩
private lemma firstExitTime_eq_top_iff (W : Submodule F V) (ω : ℕ → V) :
    firstExitTime F W ω = ⊤ ↔ ∀ r : ℕ, ω r ∈ W := by
  refine ⟨fun h r ↦ not_not.mp fun hr ↦ not_le_of_gt (WithTop.coe_lt_top r)
      (h ▸ firstExitTime_def F W ω ▸ sInf_le ⟨r, hr, rfl⟩),
    fun h ↦ by rw [firstExitTime_def, show {r : ℕ | ω r ∉ W} = ∅ from by ext r; simp [h r],
      Set.image_empty, sInf_empty]⟩
private lemma firstExitTime_and_nextSubspace_iff [Module.Finite F V] {W U : Submodule F V}
    (hWU : W ≤ U) (hdim : Module.finrank F U = Module.finrank F W + 1) (r : ℕ) (ω : ℕ → V) :
    firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U ↔
      (∀ i < r, ω i ∈ W) ∧ ω r ∈ U ∧ ω r ∉ W := by
  refine ⟨fun ⟨hr, hU⟩ ↦ ?_, fun ⟨hprev, hrU, hrW⟩ ↦ ?_⟩
  · obtain ⟨hprev, hrW⟩ := (firstExitTime_eq_coe_iff W ω r).mp hr
    refine ⟨hprev, ?_, hrW⟩
    rw [← hU, nextSubspace_def, hr, ENat.toNat_natCast]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have hexit : firstExitTime F W ω = (r : ℕ∞) :=
      (firstExitTime_eq_coe_iff W ω r).mpr ⟨hprev, hrW⟩
    refine ⟨hexit, ?_⟩; rw [nextSubspace_def, hexit, ENat.toNat_natCast]
    exact Submodule.eq_of_le_of_finrank_eq
      (sup_le hWU ((Submodule.span_singleton_le_iff_mem _ _).mpr hrU))
      (by rw [Submodule.finrank_sup_span_singleton hrW, hdim])
private lemma nextSubspace_eq_iff_exists_firstExitTime {W U : Submodule F V}
    (hdim : Module.finrank F U = Module.finrank F W + 1) (ω : ℕ → V) :
    nextSubspace F W ω = U ↔
      ∃ r : ℕ, firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U := by
  refine ⟨fun hU ↦ ?_, fun ⟨_, _, hU⟩ ↦ hU⟩
  by_cases htop : firstExitTime F W ω = ⊤
  · exfalso
    have hW : nextSubspace F W ω = W := by
      rw [nextSubspace_def, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((firstExitTime_eq_top_iff W ω).mp htop _))]
    have := congrArg (fun M : Submodule F V ↦ Module.finrank F M) (hW.symm.trans hU); omega
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop; exact ⟨r, hr.symm, hU⟩
private lemma firstExitTime_and_nextSubspace_eq_stepPrefix [Module.Finite F V]
    {W U : Submodule F V} (hWU : W ≤ U) (hdim : Module.finrank F U = Module.finrank F W + 1)
    (r : ℕ) :
    {ω : ℕ → V | firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U} =
      stepPrefix r (W : Set V)
        (headTailEquiv V ⁻¹' (((U : Set V) \ (W : Set V)) ×ˢ Set.univ)) := by
  ext ω; simp only [Set.mem_ofPred_eq, stepPrefix, Set.mem_preimage, Set.mem_prod,
    headTailEquiv_apply, Set.mem_univ, and_true, Set.mem_sdiff, SetLike.mem_coe, Nat.add_zero]
  exact firstExitTime_and_nextSubspace_iff hWU hdim r ω
end SingleStepWaitingTime

private lemma toReal_pmf_toMeasure_submodule {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) (W : Submodule F V) :
    (let : MeasurableSpace V := ⊤; P.toMeasure (W : Set V)).toReal = subspaceMass F P W := by
  classical
  let : MeasurableSpace V := ⊤; let := Fintype.ofFinite V
  rw [PMF.toMeasure_apply P (by trivial), tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ W <;> simp [hx, PMF.apply_ne_top P x], subspaceMass_def, tsum_fintype]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ W <;> simp [hx]
private lemma toReal_pmf_toMeasure_sdiff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) {W U : Submodule F V} (hWU : W ≤ U) :
    (let : MeasurableSpace V := ⊤; P.toMeasure ((U : Set V) \ (W : Set V))).toReal =
      subspaceMass F P U - subspaceMass F P W := by
  let : MeasurableSpace V := ⊤
  have hmeas : P.toMeasure (U : Set V) =
      P.toMeasure (W : Set V) + P.toMeasure ((U : Set V) \ (W : Set V)) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hWU]
    exact measure_union disjoint_sdiff_self_right (by trivial)
  have hreal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    toReal_pmf_toMeasure_submodule, toReal_pmf_toMeasure_submodule] at hreal; linarith
private lemma pmf_toMeasure_submodule_eq_ofReal {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite V] (P : PMF V) (W : Submodule F V) :
    (let : MeasurableSpace V := ⊤; P.toMeasure (W : Set V)) =
      ENNReal.ofReal (subspaceMass F P W) := by
  let : MeasurableSpace V := ⊤
  rw [← toReal_pmf_toMeasure_submodule P W, ENNReal.ofReal_toReal (measure_ne_top _ _)]
private lemma pmf_toMeasure_sdiff_eq_ofReal {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite V] (P : PMF V) {W U : Submodule F V} (hWU : W ≤ U) :
    (let : MeasurableSpace V := ⊤; P.toMeasure ((U : Set V) \ (W : Set V))) =
      ENNReal.ofReal (subspaceMass F P U - subspaceMass F P W) := by
  let : MeasurableSpace V := ⊤
  rw [← toReal_pmf_toMeasure_sdiff P hWU, ENNReal.ofReal_toReal (measure_ne_top _ _)]
private lemma measurableSet_firstExitTime_and_nextSubspace {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] {W U : Submodule F V}
    (hWU : W ≤ U) (hdim : Module.finrank F U = Module.finrank F W + 1) (r : ℕ) :
    let : MeasurableSpace V := ⊤
    MeasurableSet {ω : ℕ → V | firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U} := by
  let : MeasurableSpace V := ⊤; rw [firstExitTime_and_nextSubspace_eq_stepPrefix hWU hdim r]
  exact measurableSet_stepPrefix r (W : Set V)
    (measurable_headTail (MeasurableSet.prod (by trivial) MeasurableSet.univ))
/-- Joint distribution of `(firstExitTime F W ω, nextSubspace F W ω)` for codim-1 `U ≥ W`. -/
theorem prob_firstExitTime_and_nextSubspace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) {W U : Submodule F V} (hWU : W ≤ U)
    (hdim : Module.finrank F U = Module.finrank F W + 1) (r : ℕ) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
        {ω : ℕ → V | firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U}).toReal =
      subspaceMass F P W ^ r * (subspaceMass F P U - subspaceMass F P W) := by
  let : MeasurableSpace V := ⊤; have : Module.Finite F V := .of_finite
  rw [firstExitTime_and_nextSubspace_eq_stepPrefix hWU hdim r, meas_stepPrefix P r (W : Set V)
      (measurable_headTail (MeasurableSet.prod (by trivial) MeasurableSet.univ)),
    (measurePreserving_headTail P).measure_preimage
      ((MeasurableSet.prod (by trivial) MeasurableSet.univ).nullMeasurableSet),
    Measure.prod_prod, measure_univ, mul_one, ENNReal.toReal_mul, ENNReal.toReal_pow,
    toReal_pmf_toMeasure_submodule, toReal_pmf_toMeasure_sdiff P hWU]
/-- Geometric-series representation of the single-step subspace transition probability. -/
theorem tsum_prob_firstExitTime_and_nextSubspace {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite V] (P : PMF V) {W U : Submodule F V} (hWU : W ≤ U)
    (hdim : Module.finrank F U = Module.finrank F W + 1) (hWlt : subspaceMass F P W < 1) :
    (∑' r : ℕ, (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
        {ω : ℕ → V | firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U}).toReal) =
      (subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W) := by
  simp_rw [prob_firstExitTime_and_nextSubspace P hWU hdim]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (subspaceMass_nonneg P W) hWlt, inv_mul_eq_div]
/-- Single-step subspace transition probability when `subspaceMass F P W < 1`. -/
theorem dimension_increasing_prob_of_lt_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) {W U : Submodule F V} (hWU : W ≤ U)
    (hdim : Module.finrank F U = Module.finrank F W + 1) (hWlt : subspaceMass F P W < 1) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) {ω : ℕ → V | nextSubspace F W ω = U}).toReal =
      (subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W) := by
  let : MeasurableSpace V := ⊤; have : Module.Finite F V := .of_finite
  set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  have hunion : {ω : ℕ → V | nextSubspace F W ω = U} =
      ⋃ r : ℕ, {ω : ℕ → V | firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact nextSubspace_eq_iff_exists_firstExitTime hdim ω
  have hdisj : Pairwise (Disjoint on fun r : ℕ ↦
      {ω : ℕ → V | firstExitTime F W ω = (r : ℕ∞) ∧ nextSubspace F W ω = U}) := by
    intro r₁ r₂ hne; dsimp only [onFun]; rw [Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (Nat.cast_injective (h1.symm.trans h2))
  rw [hunion, measure_iUnion hdisj (measurableSet_firstExitTime_and_nextSubspace hWU hdim),
    ENNReal.tsum_toReal_eq fun r ↦ measure_ne_top μ _]
  exact tsum_prob_firstExitTime_and_nextSubspace P hWU hdim hWlt
/-- Single-step subspace transition probability under `W ⊔ span P.support = ⊤`. -/
theorem dimension_increasing_prob {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) {W U : Submodule F V} (hWU : W ≤ U)
    (hdim : Module.finrank F U = Module.finrank F W + 1)
    (hWsp : W ⊔ Submodule.span F P.support = ⊤) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) {ω : ℕ → V | nextSubspace F W ω = U}).toReal =
      (subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W) := by
  have : Module.Finite F V := .of_finite
  have hW : W ≠ ⊤ := fun htop ↦ by
    have := Submodule.finrank_le U; rw [htop, finrank_top] at hdim; omega
  exact dimension_increasing_prob_of_lt_one P hWU hdim
    ((sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P W).mp hWsp W le_rfl hW)

section ChainProbability
variable (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Predicate that `ω` traverses the subspace sequence `f` as its successive distinct spans. -/
def inSubspaceChain : ∀ {m : ℕ}, (Fin (m + 1) → Submodule F V) → (ℕ → V) → Prop
  | 0, _, _ => True
  | _ + 1, f, ω => ∃ n : ℕ, (∀ i < n, ω i ∈ f 0) ∧ ω n ∈ f 1 ∧ ω n ∉ f 0 ∧
      inSubspaceChain (fun i ↦ f i.succ) (fun k ↦ ω (n + 1 + k))
/-- Base case of `inSubspaceChain` (`m = 0`). -/
@[simp] theorem inSubspaceChain_zero (f : Fin 1 → Submodule F V) (ω : ℕ → V) :
    inSubspaceChain F f ω ↔ True := by rw [inSubspaceChain]
/-- Recursive step of `inSubspaceChain` (`m + 1`). -/
theorem inSubspaceChain_succ {m : ℕ} (f : Fin (m + 2) → Submodule F V) (ω : ℕ → V) :
    inSubspaceChain F f ω ↔ ∃ n : ℕ, (∀ i < n, ω i ∈ f 0) ∧ ω n ∈ f 1 ∧ ω n ∉ f 0 ∧
      inSubspaceChain F (fun i : Fin (m + 1) ↦ f i.succ) (fun k ↦ ω (n + 1 + k)) := by
  rw [inSubspaceChain]
/-- Predicate that `ω` traverses `f` with exact 0-indexed pre-exit counts `t : Fin m → ℕ`. -/
def inSubspaceChainWithTimes :
    ∀ {m : ℕ}, (Fin (m + 1) → Submodule F V) → (Fin m → ℕ) → (ℕ → V) → Prop
  | 0, _, _, _ => True
  | _ + 1, f, t, ω => (∀ i < t 0, ω i ∈ f 0) ∧ ω (t 0) ∈ f 1 ∧ ω (t 0) ∉ f 0 ∧
      inSubspaceChainWithTimes (fun i ↦ f i.succ) (fun i ↦ t i.succ) (fun k ↦ ω (t 0 + 1 + k))
/-- Base case of `inSubspaceChainWithTimes` (`m = 0`). -/
@[simp] theorem inSubspaceChainWithTimes_zero (f : Fin 1 → Submodule F V) (t : Fin 0 → ℕ)
    (ω : ℕ → V) : inSubspaceChainWithTimes F f t ω ↔ True := by rw [inSubspaceChainWithTimes]
/-- Recursive step of `inSubspaceChainWithTimes` (`m + 1`). -/
theorem inSubspaceChainWithTimes_succ {m : ℕ} (f : Fin (m + 2) → Submodule F V)
    (t : Fin (m + 1) → ℕ) (ω : ℕ → V) :
    inSubspaceChainWithTimes F f t ω ↔
      (∀ i < t 0, ω i ∈ f 0) ∧ ω (t 0) ∈ f 1 ∧ ω (t 0) ∉ f 0 ∧
      inSubspaceChainWithTimes F (fun i : Fin (m + 1) ↦ f i.succ) (fun i ↦ t i.succ)
        (fun k ↦ ω (t 0 + 1 + k)) := by rw [inSubspaceChainWithTimes]
/-- Predicate that `ω` produces the tail flag chain `S : TailFlagChain F W`. -/
def inTailChain {W : Submodule F V} (S : TailFlagChain F W) (ω : ℕ → V) : Prop :=
  inSubspaceChain F S ω
/-- Definitional unfolding of `inTailChain`. -/
theorem inTailChain_def {W : Submodule F V} (S : TailFlagChain F W) (ω : ℕ → V) :
    inTailChain F S ω = inSubspaceChain F S ω := by unfold inTailChain; rfl
/-- Predicate that `ω` produces the full flag chain `S : FlagChain F V`. -/
def inFlagChain (S : FlagChain F V) (ω : ℕ → V) : Prop := inSubspaceChain F S ω
/-- Definitional unfolding of `inFlagChain`. -/
theorem inFlagChain_def (S : FlagChain F V) (ω : ℕ → V) :
    inFlagChain F S ω = inSubspaceChain F S ω := by unfold inFlagChain; rfl
/-- Predicate that `ω` produces `S : FlagChain F V` with waiting times `n : Fin k → ℕ` (`≥ 1`). -/
def inFlagChainWithTimes (S : FlagChain F V) (n : Fin (Module.finrank F V) → ℕ) (ω : ℕ → V) :
    Prop := (∀ i, 1 ≤ n i) ∧ inSubspaceChainWithTimes F S (fun i ↦ n i - 1) ω
/-- Definitional unfolding of `inFlagChainWithTimes`. -/
theorem inFlagChainWithTimes_def (S : FlagChain F V) (n : Fin (Module.finrank F V) → ℕ)
    (ω : ℕ → V) : inFlagChainWithTimes F S n ω =
      ((∀ i, 1 ≤ n i) ∧ inSubspaceChainWithTimes F S (fun i ↦ n i - 1) ω) := by
  unfold inFlagChainWithTimes; rfl
/-- Theoretical probability `Pr[S]` of a `FlagChain F V`. -/
def flagChainProb (P : PMF V) (S : FlagChain F V) : ℝ :=
  ∏ i : Fin (Module.finrank F V),
    (subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc)) /
      (1 - subspaceMass F P (S i.castSucc))
/-- Definitional unfolding of `flagChainProb`. -/
theorem flagChainProb_def (P : PMF V) (S : FlagChain F V) :
    flagChainProb F P S = ∏ i : Fin (Module.finrank F V),
      (subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc)) /
        (1 - subspaceMass F P (S i.castSucc)) := by unfold flagChainProb; rfl
/-- Theoretical probability of a `TailFlagChain F W`. -/
def tailChainProb {W : Submodule F V} (P : PMF V) (S : TailFlagChain F W) : ℝ :=
  ∏ i : Fin (Module.finrank F V - Module.finrank F W),
    (subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc)) /
      (1 - subspaceMass F P (S i.castSucc))
/-- Definitional unfolding of `tailChainProb`. -/
theorem tailChainProb_def {W : Submodule F V} (P : PMF V) (S : TailFlagChain F W) :
    tailChainProb F P S = ∏ i : Fin (Module.finrank F V - Module.finrank F W),
      (subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc)) /
        (1 - subspaceMass F P (S i.castSucc)) := by unfold tailChainProb; rfl
/-- `tailChainProb` at `⊤` equals `1`. -/
@[simp] theorem tailChainProb_top (P : PMF V) (S : TailFlagChain F (⊤ : Submodule F V)) :
    tailChainProb F P S = 1 := by
  rw [tailChainProb_def]
  have : Module.finrank F (⊤ : Submodule F V) = Module.finrank F V := finrank_top _ _
  have hempty : (Finset.univ : Finset (Fin (Module.finrank F V - Module.finrank F
      (⊤ : Submodule F V)))) = ∅ := by ext i; exfalso; have := i.2; omega
  rw [hempty, Finset.prod_empty]
/-- `tailChainProb` of `flagChainEquivTailBot S` equals `flagChainProb S`. -/
@[simp] theorem tailChainProb_flagChainEquivTailBot (P : PMF V) (S : FlagChain F V) :
    tailChainProb F P (flagChainEquivTailBot F V S) = flagChainProb F P S := by
  rw [tailChainProb_def, flagChainProb_def]
  have : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _
  refine Finset.prod_bij (fun i _ ↦ ⟨i.1, by have := i.2; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
  simp [flagChainEquivTailBot_apply]
variable {F}
/-- `flagChainProb` is nonnegative. -/
theorem flagChainProb_nonneg [Finite V] (P : PMF V) (S : FlagChain F V) :
    0 ≤ flagChainProb F P S :=
  flagChainProb_def F P S ▸ Finset.prod_nonneg fun i _ ↦ div_nonneg
    (sub_nonneg.mpr (subspaceMass_mono P (S.step_lt_apply i).le))
    (sub_nonneg.mpr (subspaceMass_le_one P (S i.castSucc)))
/-- `tailChainProb` is nonnegative. -/
theorem tailChainProb_nonneg [Finite V] {W : Submodule F V} (P : PMF V)
    (S : TailFlagChain F W) : 0 ≤ tailChainProb F P S :=
  tailChainProb_def F P S ▸ Finset.prod_nonneg fun i _ ↦ div_nonneg
    (sub_nonneg.mpr (subspaceMass_mono P (S.step_lt_apply i).le))
    (sub_nonneg.mpr (subspaceMass_le_one P (S i.castSucc)))
private lemma tailChainProb_step [Module.Finite F V] {W U : Submodule F V} (P : PMF V)
    (hWU : W ≤ U) (hdimU : Module.finrank F U = Module.finrank F W + 1)
    (S : { S : TailFlagChain F W // S ⟨1, Nat.succ_lt_succ (Nat.sub_pos_of_lt (by
      have := Submodule.finrank_le U; omega))⟩ = U }) :
    tailChainProb F P S.1 = ((subspaceMass F P U - subspaceMass F P W) /
      (1 - subspaceMass F P W)) * tailChainProb F P (tailFlagChainStepEquiv hWU hdimU S) := by
  have hm : Module.finrank F V - Module.finrank F W =
      (Module.finrank F V - Module.finrank F U) + 1 := by have := Submodule.finrank_le U; omega
  rw [tailChainProb_def, tailChainProb_def]
  have hsplit : (∏ i : Fin (Module.finrank F V - Module.finrank F W),
      (subspaceMass F P (S.1 i.succ) - subspaceMass F P (S.1 i.castSucc)) /
        (1 - subspaceMass F P (S.1 i.castSucc))) =
      ∏ i : Fin ((Module.finrank F V - Module.finrank F U) + 1),
        (subspaceMass F P (S.1 ⟨i.1 + 1, by omega⟩) -
          subspaceMass F P (S.1 ⟨i.1, by omega⟩)) /
          (1 - subspaceMass F P (S.1 ⟨i.1, by omega⟩)) :=
    Finset.prod_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun _ _ ↦ rfl
  rw [hsplit, Fin.prod_univ_succ]; congr 1
  have h0 : S.1 ⟨0, by omega⟩ = W := S.1.zero_apply
  have h1 : S.1 ⟨1, by omega⟩ = U := S.2
  simp only [Fin.val_zero, zero_add]; rw [h0, h1]
/-- Total mass increment over all codimension-1 extensions `U ≥ W` equals `1 - p(W)`. -/
theorem sum_subspaceMass_sub_eq_one_sub [Finite V] [Fintype (Submodule F V)] (P : PMF V)
    (W : Submodule F V)
    [DecidablePred fun U : Submodule F V ↦ W ≤ U ∧ Module.finrank F U = Module.finrank F W + 1] :
    (∑ U ∈ Finset.univ.filter (fun U : Submodule F V ↦
        W ≤ U ∧ Module.finrank F U = Module.finrank F W + 1),
      (subspaceMass F P U - subspaceMass F P W)) = 1 - subspaceMass F P W := by
  classical
  let := Fintype.ofFinite V; have : Module.Finite F V := .of_finite
  have hp1 : ∑ x : V, (P x).toReal = 1 := by
    simpa [tsum_fintype, ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top P x] using
      congrArg ENNReal.toReal P.tsum_coe
  have hmap := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (· ∉ W))
    (t := Finset.univ.filter (fun U : Submodule F V ↦
      W ≤ U ∧ Module.finrank F U = Module.finrank F W + 1))
    (g := fun x ↦ W ⊔ F ∙ x) (f := fun x ↦ (P x).toReal)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, le_sup_left,
      Submodule.finrank_sup_span_singleton (mem_filter.mp hx).2⟩)
  have hfib : ∀ U ∈ Finset.univ.filter (fun U : Submodule F V ↦
      W ≤ U ∧ Module.finrank F U = Module.finrank F W + 1),
      (∑ x ∈ (Finset.univ.filter (· ∉ W)).filter (fun x ↦ W ⊔ F ∙ x = U), (P x).toReal) =
        subspaceMass F P U - subspaceMass F P W := by
    intro U hU; rcases (mem_filter.mp hU).2 with ⟨hWU, hdimU⟩
    have hset : (Finset.univ.filter (· ∉ W)).filter (fun x ↦ W ⊔ F ∙ x = U) =
        (Finset.univ.filter (· ∈ U)).filter (· ∉ W) := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨hxW, heq⟩ ↦ ⟨heq ▸ Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self x), hxW⟩,
        fun ⟨hxU, hxW⟩ ↦ ⟨hxW, Submodule.eq_of_le_of_finrank_eq
          (sup_le hWU ((Submodule.span_singleton_le_iff_mem x U).mpr hxU))
          (by rw [Submodule.finrank_sup_span_singleton hxW, hdimU])⟩⟩
    rw [hset, subspaceMass_eq_sum_filter P U, subspaceMass_eq_sum_filter P W,
      ← sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ U)) (· ∈ W),
      show (Finset.univ.filter (· ∈ U)).filter (· ∈ W) = Finset.univ.filter (· ∈ W) from by
        ext x; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.right, fun h ↦ ⟨hWU h, h⟩⟩]
    ring
  rw [← sum_congr rfl hfib, hmap] at *
  rw [← sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ W)] at hp1
  have hWsum : ∑ x with x ∈ W, (P x).toReal = subspaceMass F P W := by
    simp [subspaceMass_eq_sum_filter P W]
  linarith
/-- Sum of `tailChainProb F P S` over all `S : TailFlagChain F W` equals `1`. -/
theorem sum_tailChainProb_eq_one [Finite V] {P : PMF V} {W : Submodule F V}
    (hWsp : W ⊔ Submodule.span F P.support = ⊤) :
    ∑ S : TailFlagChain F W, tailChainProb F P S = 1 := by
  classical
  have : Module.Finite F V := .of_finite
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let := Fintype.ofFinite (Submodule F V)
  suffices h : ∀ d : ℕ, ∀ U : Submodule F V, Module.finrank F V - Module.finrank F U = d →
      U ⊔ Submodule.span F P.support = ⊤ → ∑ S : TailFlagChain F U, tailChainProb F P S = 1 from
    h (Module.finrank F V - Module.finrank F W) W rfl hWsp
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro U hd hUsp; by_cases hU : U = ⊤
  · subst hU; simp
  have hlt : Module.finrank F U < Module.finrank F V := Submodule.finrank_lt hU
  have hpU : 1 - subspaceMass F P U ≠ 0 := sub_ne_zero.mpr
    ((sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P U).mp hUsp U le_rfl hU).ne'
  let nxt : TailFlagChain F U → Submodule F V := fun S ↦
    S ⟨1, Nat.succ_lt_succ (Nat.sub_pos_of_lt hlt)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun M : Submodule F V ↦
        U ≤ M ∧ Module.finrank F M = Module.finrank F U + 1)) (g := nxt)
      (fun S _ ↦ mem_filter.mpr ⟨mem_univ _, by
        have h0 : S 0 < nxt S := S.step_lt_apply ⟨0, Nat.sub_pos_of_lt hlt⟩
        rw [S.zero_apply] at h0; exact h0.le,
        by simpa using finrank_tailFlagChain S ⟨1, Nat.succ_lt_succ (Nat.sub_pos_of_lt hlt)⟩⟩)]
  have hfib : ∀ M ∈ Finset.univ.filter (fun M : Submodule F V ↦
      U ≤ M ∧ Module.finrank F M = Module.finrank F U + 1),
      (∑ S ∈ Finset.univ.filter (fun S : TailFlagChain F U ↦ nxt S = M), tailChainProb F P S) =
        (subspaceMass F P M - subspaceMass F P U) / (1 - subspaceMass F P U) := by
    intro M hM; rcases (mem_filter.mp hM).2 with ⟨hUM, hdimM⟩
    rw [Finset.sum_subtype (F := inferInstance)
      (Finset.univ.filter (fun S : TailFlagChain F U ↦ nxt S = M))
      (p := fun S ↦ nxt S = M) (fun _ ↦ by simp)]
    have hstep : (∑ S : { S : TailFlagChain F U // nxt S = M }, tailChainProb F P S.1) =
        ((subspaceMass F P M - subspaceMass F P U) / (1 - subspaceMass F P U)) *
          ∑ T : TailFlagChain F M, tailChainProb F P T := by
      rw [Finset.mul_sum]; exact Fintype.sum_equiv (tailFlagChainStepEquiv hUM hdimM) _ _
        (tailChainProb_step P hUM hdimM)
    rw [hstep, ih (Module.finrank F V - Module.finrank F M) (by omega) M rfl
      (top_unique (hUsp ▸ sup_le_sup_right hUM _)), mul_one]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_div, sum_subspaceMass_sub_eq_one_sub P U,
    div_self hpU]
/-- Sum of `flagChainProb F P S` over all `S : FlagChain F V` equals `1`. -/
theorem sum_flagChainProb_eq_one [Finite V] {P : PMF V} (hP : SpanningSupport F P) :
    ∑ S : FlagChain F V, flagChainProb F P S = 1 := by
  have hsp : (⊥ : Submodule F V) ⊔ Submodule.span F P.support = ⊤ := by
    rw [bot_sup_eq]; exact (spanningSupport_iff F P).mp hP
  rw [← sum_tailChainProb_eq_one (F := F) (P := P) hsp]
  exact Fintype.sum_equiv (flagChainEquivTailBot F V) _ _ fun S ↦ by simp
private lemma inSubspaceChain_iff_exists_withTimes {m : ℕ} (f : Fin (m + 1) → Submodule F V)
    (ω : ℕ → V) :
    inSubspaceChain F f ω ↔ ∃ t : Fin m → ℕ, inSubspaceChainWithTimes F f t ω := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih =>
    rw [inSubspaceChain_succ]
    refine ⟨fun ⟨n, h1, h2, h3, hr⟩ ↦ ?_, fun ⟨t, h1, h2, h3, hr⟩ ↦ ?_⟩
    · obtain ⟨t', ht'⟩ := (ih _ _).mp hr
      exact ⟨Fin.cons n t', by simpa [inSubspaceChainWithTimes_succ] using ⟨h1, h2, h3, ht'⟩⟩
    · exact ⟨t 0, h1, h2, h3, (ih _ _).mpr ⟨fun i ↦ t i.succ, hr⟩⟩
private lemma inSubspaceChainWithTimes_inj {m : ℕ} (f : Fin (m + 1) → Submodule F V)
    {t₁ t₂ : Fin m → ℕ} {ω : ℕ → V}
    (h1 : inSubspaceChainWithTimes F f t₁ ω) (h2 : inSubspaceChainWithTimes F f t₂ ω) :
    t₁ = t₂ := by
  induction m generalizing ω with
  | zero => exact Subsingleton.elim t₁ t₂
  | succ m ih =>
    rw [inSubspaceChainWithTimes_succ] at h1 h2
    rcases h1 with ⟨hp1, _, hnp1, hr1⟩; rcases h2 with ⟨hp2, _, hnp2, hr2⟩
    have h0 : t₁ 0 = t₂ 0 := by
      by_contra hne; rcases lt_trichotomy (t₁ 0) (t₂ 0) with hlt | heq | hgt
      · exact hnp1 (hp2 (t₁ 0) hlt)
      · exact hne heq
      · exact hnp2 (hp1 (t₂ 0) hgt)
    have hsucc : (fun i : Fin m ↦ t₁ i.succ) = fun i : Fin m ↦ t₂ i.succ :=
      ih (fun i ↦ f i.succ) hr1 (by simpa [h0] using hr2)
    ext i; exact Fin.cases h0 (fun j ↦ congrFun hsucc j) i
private lemma inSubspaceChainWithTimes_succ_set {m : ℕ} (f : Fin (m + 2) → Submodule F V)
    (t : Fin (m + 1) → ℕ) :
    {ω : ℕ → V | inSubspaceChainWithTimes F f t ω} = stepPrefix (t 0) (f 0 : Set V)
      (headTailEquiv V ⁻¹' (((f 1 : Set V) \ (f 0 : Set V)) ×ˢ
        {ω' : ℕ → V | inSubspaceChainWithTimes F
          (fun i : Fin (m + 1) ↦ f i.succ) (fun i ↦ t i.succ) ω'})) := by
  ext ω; simp only [Set.mem_ofPred_eq, stepPrefix, Set.mem_preimage, Set.mem_prod,
    headTailEquiv_apply, Set.mem_sdiff, SetLike.mem_coe, Nat.add_zero]
  rw [inSubspaceChainWithTimes_succ]
  simp_rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]; tauto
private lemma measurableSet_inSubspaceChainWithTimes {m : ℕ} (f : Fin (m + 1) → Submodule F V)
    (t : Fin m → ℕ) :
    let : MeasurableSpace V := ⊤
    MeasurableSet {ω : ℕ → V | inSubspaceChainWithTimes F f t ω} := by
  let : MeasurableSpace V := ⊤; induction m with
  | zero => convert MeasurableSet.univ using 1; ext ω; simp
  | succ m ih =>
    rw [inSubspaceChainWithTimes_succ_set]
    exact measurableSet_stepPrefix (t 0) (f 0 : Set V)
      (measurable_headTail (MeasurableSet.prod (by trivial)
        (ih (fun i ↦ f i.succ) (fun i ↦ t i.succ))))
private lemma meas_inSubspaceChainWithTimes (P : PMF V) {m : ℕ} (f : Fin (m + 1) → Submodule F V)
    (t : Fin m → ℕ) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
        {ω : ℕ → V | inSubspaceChainWithTimes F f t ω}) =
      ∏ i : Fin m, (let : MeasurableSpace V := ⊤; P.toMeasure (f i.castSucc : Set V)) ^ (t i) *
        (let : MeasurableSpace V := ⊤;
          P.toMeasure ((f i.succ : Set V) \ (f i.castSucc : Set V))) := by
  let : MeasurableSpace V := ⊤; induction m with
  | zero => simp
  | succ m ih =>
    rw [inSubspaceChainWithTimes_succ_set, meas_stepPrefix P (t 0) (f 0 : Set V)
        (measurable_headTail (MeasurableSet.prod (by trivial)
          (measurableSet_inSubspaceChainWithTimes (fun i ↦ f i.succ) (fun i ↦ t i.succ)))),
      (measurePreserving_headTail P).measure_preimage
        ((MeasurableSet.prod (by trivial) (measurableSet_inSubspaceChainWithTimes
          (fun i ↦ f i.succ) (fun i ↦ t i.succ))).nullMeasurableSet),
      Measure.prod_prod, ih (fun i ↦ f i.succ) (fun i ↦ t i.succ), Fin.prod_univ_succ, mul_assoc]
    rfl
private lemma toReal_meas_inSubspaceChainWithTimes [Finite V] (P : PMF V) {m : ℕ}
    (f : Fin (m + 1) → Submodule F V) (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ)
    (t : Fin m → ℕ) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
        {ω : ℕ → V | inSubspaceChainWithTimes F f t ω}).toReal =
      ∏ i : Fin m, subspaceMass F P (f i.castSucc) ^ (t i) *
        (subspaceMass F P (f i.succ) - subspaceMass F P (f i.castSucc)) := by
  let : MeasurableSpace V := ⊤; rw [meas_inSubspaceChainWithTimes P f t, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_pmf_toMeasure_submodule,
    toReal_pmf_toMeasure_sdiff P (hf i)]
/-- Joint probability of `FlagChain F V` `S` with waiting times `n : Fin k → ℕ` (`≥ 1`). -/
theorem prob_inFlagChainWithTimes_eq [Finite V] (P : PMF V) (S : FlagChain F V)
    {n : Fin (Module.finrank F V) → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
        {ω : ℕ → V | inFlagChainWithTimes F S n ω}).toReal =
      ∏ i : Fin (Module.finrank F V),
        subspaceMass F P (S i.castSucc) ^ (n i - 1) *
          (subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc)) := by
  rw [show {ω : ℕ → V | inFlagChainWithTimes F S n ω} =
      {ω : ℕ → V | inSubspaceChainWithTimes F S (fun i ↦ n i - 1) ω} from by
    ext ω; simp [inFlagChainWithTimes_def, hn]]
  exact toReal_meas_inSubspaceChainWithTimes P S (fun i ↦ (S.step_lt_apply i).le) _
private lemma ennreal_tsum_pi_prod : ∀ {m : ℕ} (g : Fin m → ℕ → ℝ≥0∞),
    (∑' t : Fin m → ℕ, ∏ i : Fin m, g i (t i)) = ∏ i : Fin m, ∑' n : ℕ, g i n
  | 0, _ => by simp
  | m + 1, g => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ)).tsum_eq]
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ennreal_tsum_pi_prod (fun i : Fin m ↦ g i.succ)]
    rw [ENNReal.tsum_mul_right]
/-- Chain probability for any `TailFlagChain F W` under `W ⊔ span P.support = ⊤`. -/
theorem prob_inTailChain_eq [Finite V] {P : PMF V} {W : Submodule F V}
    (hWsp : W ⊔ Submodule.span F P.support = ⊤) (S : TailFlagChain F W) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) {ω : ℕ → V | inTailChain F S ω}).toReal =
      tailChainProb F P S := by
  let : MeasurableSpace V := ⊤; have : Module.Finite F V := .of_finite
  have hunion : {ω : ℕ → V | inTailChain F S ω} =
      ⋃ t : Fin (Module.finrank F V - Module.finrank F W) → ℕ,
        {ω : ℕ → V | inSubspaceChainWithTimes F S t ω} := by
    ext ω; simp [inTailChain_def, inSubspaceChain_iff_exists_withTimes]
  have hdisj : Pairwise (Disjoint on fun t : Fin (Module.finrank F V - Module.finrank F W) → ℕ ↦
      {ω : ℕ → V | inSubspaceChainWithTimes F S t ω}) := by
    intro t₁ t₂ hne; dsimp only [onFun]; rw [Set.disjoint_left]; rintro ω h1 h2
    exact hne (inSubspaceChainWithTimes_inj S h1 h2)
  rw [hunion, measure_iUnion hdisj (fun t ↦ measurableSet_inSubspaceChainWithTimes S t)]
  simp_rw [meas_inSubspaceChainWithTimes P S]
  rw [ennreal_tsum_pi_prod (fun i n ↦ P.toMeasure (S i.castSucc : Set V) ^ n *
      P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V))),
    ENNReal.toReal_prod, tailChainProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have ha0 := subspaceMass_nonneg P (S i.castSucc)
  have ha1 : subspaceMass F P (S i.castSucc) < 1 :=
    (sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P W).mp hWsp (S i.castSucc)
      (le_trans S.zero_apply.ge (S.mono (Fin.zero_le _))) (S.ne_top_of_castSucc i)
  have hsum : (∑' n : ℕ, ENNReal.ofReal (subspaceMass F P (S i.castSucc)) ^ n) =
      ENNReal.ofReal ((1 - subspaceMass F P (S i.castSucc))⁻¹) := by
    simp_rw [← ENNReal.ofReal_pow ha0]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg ha0 n)
        (summable_geometric_of_lt_one ha0 ha1), tsum_geometric_of_lt_one ha0 ha1]
  have hb0 : 0 ≤ subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc) :=
    sub_nonneg.mpr (subspaceMass_mono P (S.step_lt_apply i).le)
  rw [ENNReal.tsum_mul_right, pmf_toMeasure_submodule_eq_ofReal,
    pmf_toMeasure_sdiff_eq_ofReal P (S.step_lt_apply i).le, hsum, ← ENNReal.ofReal_mul
    (inv_nonneg.mpr (sub_nonneg.mpr ha1.le)), ENNReal.toReal_ofReal (mul_nonneg
    (inv_nonneg.mpr (sub_nonneg.mpr ha1.le)) hb0), inv_mul_eq_div]
private lemma inSubspaceChain_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f₁ : Fin (m₁ + 1) → Submodule F V) (f₂ : Fin (m₂ + 1) → Submodule F V)
    (hf : ∀ i : Fin (m₁ + 1), f₁ i = f₂ ⟨i.1, by omega⟩) (ω : ℕ → V) :
    inSubspaceChain F f₁ ω ↔ inSubspaceChain F f₂ ω := by
  subst hm; have : f₁ = f₂ := funext fun i ↦ hf i; subst this; rfl
/-- Chain probability corollary: probability of `S : FlagChain F V` is `flagChainProb`. -/
theorem prob_inFlagChain_eq [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    (S : FlagChain F V) :
    (let : MeasurableSpace V := ⊤;
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) {ω : ℕ → V | inFlagChain F S ω}).toReal =
      flagChainProb F P S := by
  have hsp : (⊥ : Submodule F V) ⊔ Submodule.span F P.support = ⊤ := by
    rw [bot_sup_eq]; exact (spanningSupport_iff F P).mp hP
  have hin : {ω : ℕ → V | inFlagChain F S ω} =
      {ω : ℕ → V | inTailChain F (flagChainEquivTailBot F V S) ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, inFlagChain_def, inTailChain_def]
    exact inSubspaceChain_cast (by rw [finrank_bot, Nat.sub_zero]) S
      (flagChainEquivTailBot F V S) (fun i ↦ by simp [flagChainEquivTailBot_apply]) ω
  rw [hin, prob_inTailChain_eq hsp (flagChainEquivTailBot F V S),
    tailChainProb_flagChainEquivTailBot]
end ChainProbability

section GeneralFormula
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
private lemma subspaceStoppingTime_add_of_mem {W : Submodule F V}
    (hW : W ≠ ⊤) (r : ℕ) (ω : ℕ → V) (hprev : ∀ i < r, ω i ∈ W) :
    subspaceStoppingTime F W ω = (r : ℕ∞) + subspaceStoppingTime F W (fun k ↦ ω (r + k)) := by
  induction r generalizing ω with
  | zero => simp
  | succ r ih =>
    have hcons := subspaceStoppingTime_cons F hW (ω 0) (fun k ↦ ω (k + 1))
    have hstream : (headTailEquiv V).symm (ω 0, fun k ↦ ω (k + 1)) = ω := by
      ext k; cases k <;> simp
    rw [hstream, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (hprev 0 (Nat.succ_pos _)))] at hcons
    rw [hcons, ih (fun k ↦ ω (k + 1)) (fun i hi ↦ hprev (i + 1) (Nat.succ_lt_succ hi)),
      show (fun k ↦ ω (r + k + 1)) = fun k ↦ ω (r + 1 + k) from funext fun k ↦ by
        congr 1; omega,
      ← add_assoc, add_comm (1 : ℕ∞) (r : ℕ∞), Nat.cast_add, Nat.cast_one]
private lemma inSubspaceChainWithTimes_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f₁ : Fin (m₁ + 1) → Submodule F V) (f₂ : Fin (m₂ + 1) → Submodule F V)
    (hf : ∀ i : Fin (m₁ + 1), f₁ i = f₂ ⟨i.1, by omega⟩)
    (t₁ : Fin m₁ → ℕ) (t₂ : Fin m₂ → ℕ)
    (ht : ∀ i : Fin m₁, t₁ i = t₂ ⟨i.1, by omega⟩) (ω : ℕ → V) :
    inSubspaceChainWithTimes F f₁ t₁ ω ↔ inSubspaceChainWithTimes F f₂ t₂ ω := by
  subst hm; have : f₁ = f₂ := funext fun i ↦ hf i; have : t₁ = t₂ := funext fun i ↦ ht i
  subst_vars; rfl
private lemma subspaceStoppingTime_eq_of_inSubspaceChainWithTimes [Module.Finite F V] :
    ∀ {m : ℕ} {W : Submodule F V} (S : TailFlagChain F W)
      (hm : Module.finrank F V - Module.finrank F W = m) (t : Fin m → ℕ) (ω : ℕ → V),
      inSubspaceChainWithTimes F (fun i : Fin (m + 1) ↦ S ⟨i.1, by omega⟩) t ω →
      subspaceStoppingTime F W ω = (∑ i : Fin m, (t i + 1) : ℕ)
  | 0, W, _, hm, _, _, _ => by
    have hW : W = ⊤ := Submodule.eq_top_iff_finrank_eq.mpr
      (le_antisymm (Submodule.finrank_le W) (by omega))
    subst hW; simp
  | m + 1, W, S, hm, t, ω, h => by
    have hW : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top, Nat.sub_self] at hm; omega
    rw [inSubspaceChainWithTimes_succ] at h; rcases h with ⟨hprev, htU, htW, hrest⟩
    have hadd := subspaceStoppingTime_add_of_mem hW (t 0) ω (by simpa [S.zero_apply] using hprev)
    have hcons := subspaceStoppingTime_cons F hW (ω (t 0)) (fun k ↦ ω (t 0 + 1 + k))
    have hstream : (headTailEquiv V).symm (ω (t 0), fun k ↦ ω (t 0 + 1 + k)) =
        fun k ↦ ω (t 0 + k) := by
      ext k; cases k with | zero => simp | succ k => simp; congr 1; omega
    rw [hstream] at hcons
    let U : Submodule F V := S ⟨1, by omega⟩
    have hWU : W ≤ U := by rw [← S.zero_apply]; exact (S.step_lt_apply ⟨0, by omega⟩).le
    have hdimU : Module.finrank F U = Module.finrank F W + 1 := by
      simpa [U] using finrank_tailFlagChain S ⟨1, by omega⟩
    have hUeq : W ⊔ F ∙ ω (t 0) = U := Submodule.eq_of_le_of_finrank_eq
      (sup_le hWU ((Submodule.span_singleton_le_iff_mem _ _).mpr htU))
      (by rw [Submodule.finrank_sup_span_singleton (by simpa [S.zero_apply] using htW), hdimU])
    rw [hUeq] at hcons
    let S' : TailFlagChain F U := tailFlagChainStepEquiv hWU hdimU ⟨S, rfl⟩
    have hih := subspaceStoppingTime_eq_of_inSubspaceChainWithTimes S' (by omega)
      (fun i ↦ t i.succ) (fun k ↦ ω (t 0 + 1 + k))
      ((inSubspaceChainWithTimes_cast rfl _ _ (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) _).mp hrest)
    rw [hadd, hcons, hih, Fin.sum_univ_succ]; simp only [Nat.cast_add]; ring
private lemma exists_inTailChain_of_subspaceStoppingTime_ne_top [Module.Finite F V] :
    ∀ (d : ℕ) (W : Submodule F V) (_ : Module.finrank F V - Module.finrank F W = d)
      (ω : ℕ → V), subspaceStoppingTime F W ω ≠ ⊤ → ∃ S : TailFlagChain F W, inTailChain F S ω
  | 0, W, hd, ω, _ => by
    have hW : W = ⊤ := Submodule.eq_top_iff_finrank_eq.mpr
      (le_antisymm (Submodule.finrank_le W) (by omega))
    subst hW; refine ⟨default, ?_⟩
    rw [inTailChain_def, inSubspaceChain_cast (by rw [finrank_top, Nat.sub_self])
      (⇑(default : TailFlagChain F ⊤)) (fun _ ↦ ⊤) (fun _ ↦ rfl)]
    simp
  | d + 1, W, hd, ω, hne => by
    have hW : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top, Nat.sub_self] at hd; omega
    have hexit : firstExitTime F W ω ≠ ⊤ := by
      intro htop; have hall := (firstExitTime_eq_top_iff W ω).mp htop
      have hempty : {t : ℕ | W ⊔ Submodule.span F (Set.range fun i : Fin t ↦ ω i) = ⊤} = ∅ := by
        ext t; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
        have hle : W ⊔ Submodule.span F (Set.range fun i : Fin t ↦ ω i) ≤ W :=
          sup_le le_rfl (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall i))
        exact fun htop' ↦ hW (top_unique (htop' ▸ hle))
      exact hne (by rw [subspaceStoppingTime_def, hempty, Set.image_empty, sInf_empty])
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hexit
    obtain ⟨hprev, hnW⟩ := (firstExitTime_eq_coe_iff W ω n).mp hn.symm
    let U : Submodule F V := W ⊔ F ∙ ω n
    have hWU : W ≤ U := le_sup_left
    have hdimU : Module.finrank F U = Module.finrank F W + 1 :=
      Submodule.finrank_sup_span_singleton hnW
    have hadd := subspaceStoppingTime_add_of_mem hW n ω hprev
    have hcons := subspaceStoppingTime_cons F hW (ω n) (fun k ↦ ω (n + 1 + k))
    have hstream : (headTailEquiv V).symm (ω n, fun k ↦ ω (n + 1 + k)) = fun k ↦ ω (n + k) := by
      ext k; cases k with | zero => simp | succ k => simp; congr 1; omega
    rw [hstream] at hcons
    have hne' : subspaceStoppingTime F U (fun k ↦ ω (n + 1 + k)) ≠ ⊤ := fun htop ↦
      hne (by rw [hadd, hcons, htop, add_top, add_top])
    obtain ⟨T, hT⟩ := exists_inTailChain_of_subspaceStoppingTime_ne_top d U (by omega)
      (fun k ↦ ω (n + 1 + k)) hne'
    let S := (tailFlagChainStepEquiv hWU hdimU).symm T
    refine ⟨S.1, ?_⟩
    rw [inTailChain_def, inSubspaceChain_cast hd S.1 (fun i ↦ S.1 ⟨i.1, by omega⟩) (fun _ ↦ rfl),
      inSubspaceChain_succ]
    refine ⟨n, by simpa [S.1.zero_apply] using hprev, ?_, by simpa [S.1.zero_apply] using hnW, ?_⟩
    · have hS1 : S.1 ⟨1, by omega⟩ = U := by have := S.2; convert this using 2
      change ω n ∈ S.1 ⟨1, by omega⟩; rw [hS1]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · rw [inTailChain_def] at hT
      exact (inSubspaceChain_cast (by omega) _ T (fun i ↦ by
        change S.1 ⟨i.1 + 1, by omega⟩ = T ⟨i.1, by omega⟩
        exact congrArg (fun X : TailFlagChain F U ↦ X ⟨i.1, by omega⟩)
          ((tailFlagChainStepEquiv hWU hdimU).apply_symm_apply T)) _).mpr hT
private lemma inTailChain_inj [Module.Finite F V] :
    ∀ (d : ℕ) (W : Submodule F V) (_ : Module.finrank F V - Module.finrank F W = d)
      {S₁ S₂ : TailFlagChain F W} {ω : ℕ → V}, inTailChain F S₁ ω → inTailChain F S₂ ω → S₁ = S₂
  | 0, W, hd, S₁, S₂, _, _, _ => by
    have hW : W = ⊤ := Submodule.eq_top_iff_finrank_eq.mpr
      (le_antisymm (Submodule.finrank_le W) (by omega))
    subst hW; exact Subsingleton.elim S₁ S₂
  | d + 1, W, hd, S₁, S₂, ω, h1, h2 => by
    have hW : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top, Nat.sub_self] at hd; omega
    rw [inTailChain_def, inSubspaceChain_cast hd S₁ (fun i ↦ S₁ ⟨i.1, by omega⟩) (fun _ ↦ rfl),
      inSubspaceChain_succ] at h1
    rw [inTailChain_def, inSubspaceChain_cast hd S₂ (fun i ↦ S₂ ⟨i.1, by omega⟩) (fun _ ↦ rfl),
      inSubspaceChain_succ] at h2
    rcases h1 with ⟨n₁, hp1, hu1, hnw1, hr1⟩; rcases h2 with ⟨n₂, hp2, hu2, hnw2, hr2⟩
    have hS10 : S₁ ⟨0, by omega⟩ = W := S₁.zero_apply
    have hS20 : S₂ ⟨0, by omega⟩ = W := S₂.zero_apply
    change ∀ i < n₁, ω i ∈ S₁ ⟨0, by omega⟩ at hp1
    change ∀ i < n₂, ω i ∈ S₂ ⟨0, by omega⟩ at hp2
    change ω n₁ ∉ S₁ ⟨0, by omega⟩ at hnw1; change ω n₂ ∉ S₂ ⟨0, by omega⟩ at hnw2
    rw [hS10] at hp1 hnw1; rw [hS20] at hp2 hnw2
    have hn : n₁ = n₂ := by
      by_contra hne; rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
      · exact hnw1 (hp2 n₁ hlt)
      · exact hne heq
      · exact hnw2 (hp1 n₂ hgt)
    subst hn
    let U₁ : Submodule F V := S₁ ⟨1, by omega⟩; let U₂ : Submodule F V := S₂ ⟨1, by omega⟩
    have hWU₁ : W ≤ U₁ := by rw [← S₁.zero_apply]; exact (S₁.step_lt_apply ⟨0, by omega⟩).le
    have hWU₂ : W ≤ U₂ := by rw [← S₂.zero_apply]; exact (S₂.step_lt_apply ⟨0, by omega⟩).le
    have hdim₁ : Module.finrank F U₁ = Module.finrank F W + 1 := by
      simpa [U₁] using finrank_tailFlagChain S₁ ⟨1, by omega⟩
    have hdim₂ : Module.finrank F U₂ = Module.finrank F W + 1 := by
      simpa [U₂] using finrank_tailFlagChain S₂ ⟨1, by omega⟩
    have hUeq : U₁ = U₂ := (Submodule.eq_of_le_of_finrank_eq
      (sup_le hWU₁ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu1))
      (by rw [Submodule.finrank_sup_span_singleton hnw1, hdim₁])).symm.trans
      (Submodule.eq_of_le_of_finrank_eq
        (sup_le hWU₂ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu2))
        (by rw [Submodule.finrank_sup_span_singleton hnw2, hdim₂]))
    let T₁ : TailFlagChain F U₁ := tailFlagChainStepEquiv hWU₁ hdim₁ ⟨S₁, rfl⟩
    let T₂ : TailFlagChain F U₁ := tailFlagChainStepEquiv hWU₁ hdim₁ ⟨S₂, hUeq.symm⟩
    have hT1 : inTailChain F T₁ (fun k ↦ ω (n₁ + 1 + k)) :=
      (inSubspaceChain_cast (by omega) _ T₁ (fun _ ↦ rfl) _).mp hr1
    have hT2 : inTailChain F T₂ (fun k ↦ ω (n₁ + 1 + k)) :=
      (inSubspaceChain_cast (by omega) _ T₂ (fun _ ↦ rfl) _).mp hr2
    exact congrArg Subtype.val ((tailFlagChainStepEquiv hWU₁ hdim₁).injective
      (inTailChain_inj d U₁ (by omega) hT1 hT2))
private lemma ennreal_tsum_one_add_mul_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∑' n : ℕ, ((n : ℝ≥0∞) + 1) * ENNReal.ofReal a ^ n) = ENNReal.ofReal ((1 - a)⁻¹ ^ 2) := by
  have hnorm : ‖a‖ < 1 := by simpa [Real.norm_of_nonneg ha0] using ha1
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * a ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs2 : Summable (fun n : ℕ ↦ a ^ n) := summable_geometric_of_lt_one ha0 ha1
  have hsum : (∑' n : ℕ, ((n : ℝ) + 1) * a ^ n) = (1 - a)⁻¹ ^ 2 := by
    rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) * a ^ n) = fun n : ℕ ↦ (n : ℝ) * a ^ n + a ^ n from by
      ext n; ring, hs1.tsum_add hs2, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
      tsum_geometric_of_lt_one ha0 ha1]
    have hne : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'; field_simp [hne]; ring
  rw [← hsum, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (pow_nonneg ha0 n))
    ((hs1.add hs2).congr fun n : ℕ ↦ by ring)]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow ha0,
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]
/-- General expectation formula for residual `subspaceDepth F P W` starting from `W`. -/
theorem subspaceDepth_eq_sum_tailChain [Finite V] {P : PMF V} {W : Submodule F V}
    (hWsp : W ⊔ Submodule.span F P.support = ⊤) :
    subspaceDepth F P W = ∑ S : TailFlagChain F W, tailChainProb F P S *
      ∑ j : Fin (Module.finrank F V - Module.finrank F W),
        (1 - subspaceMass F P (S j.castSucc))⁻¹ := by
  classical
  let : MeasurableSpace V := ⊤; have : Module.Finite F V := .of_finite
  set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  let m := Module.finrank F V - Module.finrank F W
  let E : TailFlagChain F W → (Fin m → ℕ) → Set (ℕ → V) :=
    fun S t ↦ {ω : ℕ → V | inSubspaceChainWithTimes F S t ω}
  let A : Set (ℕ → V) := {ω : ℕ → V | subspaceStoppingTime F W ω ≠ ⊤}
  have hnull : μ Aᶜ = 0 := by
    by_contra hnz
    exact lintegral_subspaceStoppingTime_ne_top hWsp (lintegral_eq_top_of_measure_eq_top_ne_zero
      (measurable_toENNReal_subspaceStoppingTime W).aemeasurable (by
        convert hnz using 2; ext ω; simp [A, ENat.toENNReal_eq_top]))
  have hA_eq : A = ⋃ p : TailFlagChain F W × (Fin m → ℕ), E p.1 p.2 := by
    ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, E]
    refine ⟨fun hne ↦ ?_, fun ⟨⟨S, t⟩, ht⟩ ↦ ?_⟩
    · obtain ⟨S, hS⟩ := exists_inTailChain_of_subspaceStoppingTime_ne_top m W rfl ω hne
      rw [inTailChain_def, inSubspaceChain_iff_exists_withTimes] at hS
      obtain ⟨t, ht⟩ := hS; exact ⟨⟨S, t⟩, ht⟩
    · rw [subspaceStoppingTime_eq_of_inSubspaceChainWithTimes S rfl t ω ht]
      exact WithTop.coe_ne_top
  have hdisj : Pairwise (Disjoint on fun p : TailFlagChain F W × (Fin m → ℕ) ↦ E p.1 p.2) := by
    rintro ⟨S₁, t₁⟩ ⟨S₂, t₂⟩ hne; dsimp only [onFun]; rw [Set.disjoint_left]; rintro ω h1 h2
    have hS : S₁ = S₂ := inTailChain_inj m W rfl
      ((inSubspaceChain_iff_exists_withTimes S₁ ω).mpr ⟨t₁, h1⟩)
      ((inSubspaceChain_iff_exists_withTimes S₂ ω).mpr ⟨t₂, h2⟩)
    subst hS; exact hne (Prod.ext rfl (inSubspaceChainWithTimes_inj S₁ h1 h2))
  have hmeasE : ∀ p : TailFlagChain F W × (Fin m → ℕ), MeasurableSet (E p.1 p.2) :=
    fun p ↦ measurableSet_inSubspaceChainWithTimes p.1 p.2
  have hA_meas : MeasurableSet A :=
    (measurable_subspaceStoppingTime W (measurableSet_singleton ⊤)).compl
  have hlint_split : ∫⁻ ω, (subspaceStoppingTime F W ω).toENNReal ∂μ =
      ∫⁻ ω in A, (subspaceStoppingTime F W ω).toENNReal ∂μ := by
    rw [← lintegral_add_compl (fun ω ↦ (subspaceStoppingTime F W ω).toENNReal) hA_meas,
      setLIntegral_measure_zero Aᶜ _ hnull, add_zero]
  rw [subspaceDepth_def, hlint_split, hA_eq, lintegral_iUnion hmeasE hdisj]
  have hterm : ∀ p : TailFlagChain F W × (Fin m → ℕ),
      (∫⁻ ω in E p.1 p.2, (subspaceStoppingTime F W ω).toENNReal ∂μ) =
        (∑ j : Fin m, ((p.2 j : ℝ≥0∞) + 1)) * μ (E p.1 p.2) := by
    rintro ⟨S, t⟩
    have hcongr : Set.EqOn (fun ω ↦ (subspaceStoppingTime F W ω).toENNReal)
        (fun _ ↦ ∑ j : Fin m, ((t j : ℝ≥0∞) + 1)) (E S t) := fun ω hω ↦ by
      dsimp only
      rw [subspaceStoppingTime_eq_of_inSubspaceChainWithTimes S rfl t ω hω,
        ENat.toENNReal_coe, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [setLIntegral_congr_fun (hmeasE ⟨S, t⟩) hcongr, setLIntegral_const]
  simp_rw [hterm, tsum_prod', tsum_fintype]
  have hS_term : ∀ S : TailFlagChain F W,
      (∑' t : Fin m → ℕ, (∑ j : Fin m, ((t j : ℝ≥0∞) + 1)) * μ (E S t)) =
        ENNReal.ofReal (tailChainProb F P S *
          ∑ j : Fin m, (1 - subspaceMass F P (S j.castSucc))⁻¹) := by
    intro S
    have hmeas (t : Fin m → ℕ) : μ (E S t) =
        ∏ i : Fin m, P.toMeasure (S i.castSucc : Set V) ^ t i *
          P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V)) :=
      meas_inSubspaceChainWithTimes P S t
    simp_rw [Finset.sum_mul, hmeas]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    have hj_term : ∀ j : Fin m, (∑' t : Fin m → ℕ, ((t j : ℝ≥0∞) + 1) *
          ∏ i : Fin m, P.toMeasure (S i.castSucc : Set V) ^ t i *
            P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V))) =
          ENNReal.ofReal (tailChainProb F P S * (1 - subspaceMass F P (S j.castSucc))⁻¹) := by
      intro j
      have hfactor : ∀ t : Fin m → ℕ, (((t j : ℝ≥0∞) + 1) *
            ∏ i : Fin m, P.toMeasure (S i.castSucc : Set V) ^ t i *
              P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V))) =
            ∏ i : Fin m, (if i = j then ((t i : ℝ≥0∞) + 1) else 1) *
              (P.toMeasure (S i.castSucc : Set V) ^ t i *
                P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V))) := fun t ↦ by
        conv_rhs => rw [Finset.prod_mul_distrib,
          Finset.prod_ite_eq' Finset.univ j (fun i ↦ (t i : ℝ≥0∞) + 1)]
        simp
      simp_rw [hfactor]
      rw [ennreal_tsum_pi_prod (fun i n ↦ (if i = j then ((n : ℝ≥0∞) + 1) else 1) *
        (P.toMeasure (S i.castSucc : Set V) ^ n *
          P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V))))]
      have hprod_i : (∏ i : Fin m, ∑' n : ℕ, (if i = j then ((n : ℝ≥0∞) + 1) else 1) *
          (P.toMeasure (S i.castSucc : Set V) ^ n *
            P.toMeasure ((S i.succ : Set V) \ (S i.castSucc : Set V)))) =
          ∏ i : Fin m, ENNReal.ofReal (((subspaceMass F P (S i.succ) -
            subspaceMass F P (S i.castSucc)) / (1 - subspaceMass F P (S i.castSucc))) *
              if i = j then (1 - subspaceMass F P (S i.castSucc))⁻¹ else 1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have ha0 := subspaceMass_nonneg P (S i.castSucc)
        have ha1 : subspaceMass F P (S i.castSucc) < 1 :=
          (sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P W).mp hWsp (S i.castSucc)
            (le_trans S.zero_apply.ge (S.mono (Fin.zero_le _))) (S.ne_top_of_castSucc i)
        have hb0 : 0 ≤ subspaceMass F P (S i.succ) - subspaceMass F P (S i.castSucc) :=
          sub_nonneg.mpr (subspaceMass_mono P (S.step_lt_apply i).le)
        rw [pmf_toMeasure_submodule_eq_ofReal,
          pmf_toMeasure_sdiff_eq_ofReal P (S.step_lt_apply i).le]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_right, ennreal_tsum_one_add_mul_pow ha0 ha1,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [div_eq_mul_inv]; ring
        · simp only [hij, ↓reduceIte, one_mul]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub _ ha0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr ha1),
            ← ENNReal.ofReal_mul (by positivity), mul_one, div_eq_mul_inv, mul_comm]
      have hnn : ∀ i : Fin m, 0 ≤ ((subspaceMass F P (S i.succ) -
          subspaceMass F P (S i.castSucc)) / (1 - subspaceMass F P (S i.castSucc))) *
          if i = j then (1 - subspaceMass F P (S i.castSucc))⁻¹ else 1 := fun i ↦ mul_nonneg
        (div_nonneg (sub_nonneg.mpr (subspaceMass_mono P (S.step_lt_apply i).le))
          (sub_nonneg.mpr (subspaceMass_le_one P _)))
        (by split_ifs <;> [exact inv_nonneg.mpr (sub_nonneg.mpr (subspaceMass_le_one P _));
          exact zero_le_one])
      rw [hprod_i, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnn i)]
      congr 1; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j
        (fun i ↦ (1 - subspaceMass F P (S i.castSucc))⁻¹)]
      simp only [Finset.mem_univ, ↓reduceIte]; rw [← tailChainProb_def]
    simp_rw [hj_term]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (tailChainProb_nonneg P S)
        (inv_nonneg.mpr (sub_nonneg.mpr (subspaceMass_le_one P _)))), ← Finset.mul_sum]
  simp_rw [hS_term]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ mul_nonneg (tailChainProb_nonneg P S)
      (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (subspaceMass_le_one P _)))),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun S _ ↦ mul_nonneg (tailChainProb_nonneg P S)
      (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (subspaceMass_le_one P _))))]
/-- General expectation formula (`thm:general_formula`) for `coverageDepth F P`. -/
theorem coverageDepth_eq_sum_flagChain [Finite V] [Nontrivial V] {P : PMF V}
    (hP : SpanningSupport F P) :
    coverageDepth F P = ∑ S : FlagChain F V, flagChainProb F P S *
      ∑ j : Fin (Module.finrank F V), (1 - subspaceMass F P (S j.castSucc))⁻¹ := by
  have hsp : (⊥ : Submodule F V) ⊔ Submodule.span F P.support = ⊤ := by
    rw [bot_sup_eq]; exact (spanningSupport_iff F P).mp hP
  rw [coverageDepth_eq_subspaceDepth_bot, subspaceDepth_eq_sum_tailChain hsp]
  refine (Fintype.sum_equiv (flagChainEquivTailBot F V) _ _ fun S ↦ ?_).symm
  rw [tailChainProb_flagChainEquivTailBot]; congr 1
  have hbot : Module.finrank F (⊥ : Submodule F V) = 0 := finrank_bot _ _
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ ↦ ?_
  rw [flagChainEquivTailBot_apply]; rfl
end GeneralFormula

private abbrev PrefixChain (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) : Type _ :=
  { f : Fin (Module.finrank F W + 1) → Submodule F V //
    f 0 = ⊥ ∧ f (Fin.last (Module.finrank F W)) = W ∧
      ∀ i : Fin (Module.finrank F W), f i.castSucc < f i.succ }

section MarginalIdentities
variable (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Marginal probability that the `j`-th subspace in a random flag chain equals `W`. -/
def chainMarginalProb [Finite V] (P : PMF V) (j : Fin (Module.finrank F V + 1))
    (W : Submodule F V) : ℝ :=
  ∑ S : FlagChain F V, Set.indicator {S : FlagChain F V | S j = W} (flagChainProb F P) S
/-- Definitional unfolding of `chainMarginalProb`. -/
theorem chainMarginalProb_def [Finite V] (P : PMF V) (j : Fin (Module.finrank F V + 1))
    (W : Submodule F V) : chainMarginalProb F P j W =
      ∑ S : FlagChain F V, Set.indicator {S : FlagChain F V | S j = W} (flagChainProb F P) S := by
  unfold chainMarginalProb; rfl
variable {F}
/-- Filtered-sum characterization of `chainMarginalProb`. -/
theorem chainMarginalProb_eq_sum_filter [Finite V] [DecidableEq (Submodule F V)] (P : PMF V)
    (j : Fin (Module.finrank F V + 1)) (W : Submodule F V) :
    chainMarginalProb F P j W =
      ∑ S ∈ Finset.univ.filter (fun S : FlagChain F V ↦ S j = W), flagChainProb F P S := by
  rw [chainMarginalProb_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : S j = W <;> simp [h]
/-- `chainMarginalProb` is nonnegative. -/
theorem chainMarginalProb_nonneg [Finite V] (P : PMF V) (j : Fin (Module.finrank F V + 1))
    (W : Submodule F V) : 0 ≤ chainMarginalProb F P j W :=
  chainMarginalProb_def F P j W ▸ Finset.sum_nonneg fun S _ ↦
    Set.indicator_nonneg (fun _ _ ↦ flagChainProb_nonneg P S) _
/-- `chainMarginalProb F P j W = 0` whenever `finrank F W ≠ j`. -/
theorem chainMarginalProb_eq_zero_of_finrank_ne [Finite V] (P : PMF V)
    (j : Fin (Module.finrank F V + 1)) {W : Submodule F V} (hW : Module.finrank F W ≠ j) :
    chainMarginalProb F P j W = 0 := by
  have : Module.Finite F V := .of_finite; rw [chainMarginalProb_def]
  exact Finset.sum_eq_zero fun S _ ↦ by
    simp [show S j ≠ W from fun h ↦ hW (h ▸ finrank_flagChain S j)]
/-- At `j = 0`, `chainMarginalProb F P 0 W` equals `1` if `W = ⊥`, else `0`. -/
theorem chainMarginalProb_zero [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    (W : Submodule F V) : chainMarginalProb F P 0 W = if W = ⊥ then 1 else 0 := by
  classical
  rw [chainMarginalProb_eq_sum_filter]; by_cases hW : W = ⊥
  · subst hW; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.filter_true_of_mem fun S _ ↦ S.zero_apply]; exact sum_flagChainProb_eq_one hP
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW,
      show Finset.univ.filter (fun S : FlagChain F V ↦ S 0 = W) = ∅ from by
        ext S; simp [Ne.symm hW], Finset.sum_empty]
/-- At `j = Fin.last k`, `chainMarginalProb F P (Fin.last k) W` is `1` if `W = ⊤`, else `0`. -/
theorem chainMarginalProb_last [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    (W : Submodule F V) :
    chainMarginalProb F P (Fin.last (Module.finrank F V)) W = if W = ⊤ then 1 else 0 := by
  classical
  rw [chainMarginalProb_eq_sum_filter]; by_cases hW : W = ⊤
  · subst hW; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.filter_true_of_mem fun S _ ↦ S.last_apply]; exact sum_flagChainProb_eq_one hP
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW,
      show Finset.univ.filter (fun S : FlagChain F V ↦ S (Fin.last (Module.finrank F V)) = W) =
        ∅ from by ext S; simp [Ne.symm hW], Finset.sum_empty]
/-- Sum of `chainMarginalProb F P j W` over all `j`-dimensional subspaces `W` equals `1`. -/
theorem sum_chainMarginalProb_finrank_eq_one [Finite V] [Fintype (Submodule F V)] {P : PMF V}
    (hP : SpanningSupport F P) (j : Fin (Module.finrank F V + 1)) :
    ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j),
      chainMarginalProb F P j W = 1 := by
  classical
  have : Module.Finite F V := .of_finite; simp_rw [chainMarginalProb_eq_sum_filter]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j))
      (g := fun S : FlagChain F V ↦ S j)
      (fun S _ ↦ mem_filter.mpr ⟨mem_univ _, finrank_flagChain S j⟩)]
  exact sum_flagChainProb_eq_one hP
private def prefixChainProb (P : PMF V) {W : Submodule F V} (Q : PrefixChain F W) : ℝ :=
  ∏ i : Fin (Module.finrank F W),
    (subspaceMass F P (Q.1 i.succ) - subspaceMass F P (Q.1 i.castSucc)) /
      (1 - subspaceMass F P (Q.1 i.castSucc))
private def flagChainSplitEquiv [Module.Finite F V] (j : Fin (Module.finrank F V + 1))
    {W : Submodule F V} (hW : Module.finrank F W = j) :
    { S : FlagChain F V // S j = W } ≃ PrefixChain F W × TailFlagChain F W where
  toFun S :=
    ( ⟨fun i ↦ S.1 ⟨i.1, by have := i.2; have := j.2; omega⟩, S.1.zero_apply,
        by convert S.2 using 2; ext; simp [hW],
        fun i ↦ S.1.step_lt_apply ⟨i.1, by have := i.2; have := j.2; omega⟩⟩,
      { toFun := fun i ↦ S.1 ⟨j.1 + i.1, by have := i.2; omega⟩
        zero_eq := by simpa using S.2
        last_eq := by
          convert S.1.last_apply using 2; ext; have := Submodule.finrank_le W; simp; omega
        step_lt := fun i ↦ S.1.step_lt_apply ⟨j.1 + i.1, by have := i.2; omega⟩ } )
  invFun p :=
    ⟨{ toFun := fun i ↦ if hi : i.1 ≤ j.1 then p.1.1 ⟨i.1, by omega⟩ else
          p.2 ⟨i.1 - j.1, by have := i.2; omega⟩
       zero_eq := by simp [p.1.2.1]
       last_eq := by
         by_cases hjk : Module.finrank F V ≤ j.1
         · have hjk' : j.1 = Module.finrank F V := by have := j.2; omega
           have hWtop : W = ⊤ := Submodule.eq_top_iff_finrank_eq.mpr (by omega)
           simp only [Fin.val_last, hjk, ↓reduceDIte]
           have hL : (⟨Module.finrank F V, by omega⟩ : Fin (Module.finrank F W + 1)) =
               Fin.last (Module.finrank F W) := by ext; simp [hW, hjk']
           rw [hL, p.1.2.2.1, hWtop]
         · simp only [Fin.val_last, hjk, ↓reduceDIte]
           convert p.2.last_apply using 2; ext; have := Submodule.finrank_le W; simp; omega
       step_lt := fun i ↦ by
         by_cases hi1 : i.1 + 1 ≤ j.1
         · simp only [Fin.val_castSucc, Nat.le_of_succ_le hi1, ↓reduceDIte, Fin.val_succ, hi1]
           exact p.1.2.2.2 ⟨i.1, by omega⟩
         · by_cases hi0 : i.1 ≤ j.1
           · simp only [Fin.val_castSucc, hi0, ↓reduceDIte, Fin.val_succ, hi1]
             have hL : (⟨i.1, by omega⟩ : Fin (Module.finrank F W + 1)) =
                 Fin.last (Module.finrank F W) := by ext; simp [hW]; omega
             have hlt : p.2 0 < p.2 ⟨1, by omega⟩ := p.2.step_lt_apply ⟨0, by omega⟩
             rw [p.2.zero_apply] at hlt; rw [hL, p.1.2.2.1]
             convert hlt using 2; ext; simp; omega
           · simp only [Fin.val_castSucc, hi0, ↓reduceDIte, Fin.val_succ, hi1]
             have := p.2.step_lt_apply ⟨i.1 - j.1, by have := i.2; omega⟩
             (convert this using 2 <;> ext <;> simp); omega },
     by dsimp only [FlagChain.coe_mk]; split_ifs with h
        · have hL : (⟨j.1, by omega⟩ : Fin (Module.finrank F W + 1)) =
              Fin.last (Module.finrank F W) := by ext; simp [hW]
          rw [hL, p.1.2.2.1]
        · exact absurd le_rfl h⟩
  left_inv S := Subtype.ext (FlagChain.ext fun i ↦ by
    dsimp only; rw [FlagChain.coe_mk]; split_ifs with hi
    · rfl
    · rw [TailFlagChain.coe_mk]; exact congrArg S.1 (Fin.ext (by simp; omega)))
  right_inv p := Prod.ext (Subtype.ext (funext fun i ↦ by
    dsimp only; rw [FlagChain.coe_mk]; dsimp only; split_ifs with hi
    · rfl
    · exfalso; exact hi (by have := i.2; omega))) (TailFlagChain.ext fun i ↦ by
    dsimp only; rw [TailFlagChain.coe_mk, FlagChain.coe_mk]; dsimp only; split_ifs with hi
    · have h0 : i = 0 := Fin.ext (by simp at hi ⊢; omega)
      have hL : (⟨j.1 + i.1, by omega⟩ : Fin (Module.finrank F W + 1)) =
          Fin.last (Module.finrank F W) := by ext; simp [hW]; omega
      rw [hL, p.1.2.2.1, h0, p.2.zero_apply]
    · exact congrArg p.2 (Fin.ext (by simp)))
private lemma flagChainProb_split [Module.Finite F V] (P : PMF V)
    (j : Fin (Module.finrank F V + 1)) {W : Submodule F V} (hW : Module.finrank F W = j)
    (S : { S : FlagChain F V // S j = W }) :
    flagChainProb F P S.1 = prefixChainProb P (flagChainSplitEquiv j hW S).1 *
      tailChainProb F P (flagChainSplitEquiv j hW S).2 := by
  rw [flagChainProb_def, prefixChainProb, tailChainProb_def]
  let g : ℕ → ℝ := fun i ↦ if hi : i < Module.finrank F V then
    (subspaceMass F P (S.1 ⟨i + 1, by omega⟩) - subspaceMass F P (S.1 ⟨i, by omega⟩)) /
      (1 - subspaceMass F P (S.1 ⟨i, by omega⟩)) else 1
  have hL : (∏ i : Fin (Module.finrank F V),
      (subspaceMass F P (S.1 i.succ) - subspaceMass F P (S.1 i.castSucc)) /
        (1 - subspaceMass F P (S.1 i.castSucc))) =
      ∏ i ∈ Finset.range (Module.finrank F V), g i := by
    rw [← Fin.prod_univ_eq_prod_range g]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [g, i.2, ↓reduceDIte]; rfl
  have hk : Module.finrank F V = j.1 + (Module.finrank F V - Module.finrank F W) := by
    have := j.2; omega
  rw [hL]; conv_lhs => rw [hk]
  rw [Finset.prod_range_add]; congr 1
  · rw [← hW, ← Fin.prod_univ_eq_prod_range g]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hj := j.2; simp only [g, show i.1 < Module.finrank F V by omega, ↓reduceDIte]; rfl
  · rw [← Fin.prod_univ_eq_prod_range (fun i ↦ g (j.1 + i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have := Submodule.finrank_le W; simp only [g, show j.1 + i.1 < Module.finrank F V by omega,
      ↓reduceDIte, flagChainSplitEquiv, Nat.add_assoc]; rfl
private lemma chainMarginalProb_eq_sum_prefix [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    (j : Fin (Module.finrank F V + 1)) {W : Submodule F V} [Fintype (PrefixChain F W)]
    (hW : Module.finrank F W = j) :
    chainMarginalProb F P j W = ∑ Q : PrefixChain F W, prefixChainProb P Q := by
  classical
  have : Module.Finite F V := .of_finite
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  rw [chainMarginalProb_eq_sum_filter,
    Finset.sum_subtype (F := inferInstance)
      (Finset.univ.filter (fun S : FlagChain F V ↦ S j = W))
      (p := fun S ↦ S j = W) (fun _ ↦ by simp),
    Fintype.sum_equiv (flagChainSplitEquiv j hW) _ (fun p : PrefixChain F W × TailFlagChain F W ↦
      prefixChainProb P p.1 * tailChainProb F P p.2) (flagChainProb_split P j hW),
    Fintype.sum_prod_type]
  have hsp : W ⊔ Submodule.span F P.support = ⊤ :=
    top_unique (by rw [← (spanningSupport_iff F P).mp hP]; exact le_sup_right)
  simp_rw [← Finset.mul_sum, sum_tailChainProb_eq_one hsp, mul_one]
private def prefixChainStepEquiv {n : ℕ} {W U : Submodule F V}
    (hWU : W ≤ U) (hW : Module.finrank F W = n) (hU : Module.finrank F U = n + 1) :
    { Q : PrefixChain F U // Q.1 ⟨n, by omega⟩ = W } ≃ PrefixChain F W where
  toFun Q := ⟨fun i ↦ Q.1.1 ⟨i.1, by have := i.2; omega⟩, Q.1.2.1,
    by convert Q.2 using 2; ext; simp [hW], fun i ↦ Q.1.2.2.2 ⟨i.1, by have := i.2; omega⟩⟩
  invFun P :=
    ⟨⟨fun i ↦ if hi : i.1 ≤ n then P.1 ⟨i.1, by omega⟩ else U, by simp [P.2.1],
      dite_eq_right_iff.mpr fun h ↦ absurd h (by simp; omega),
      fun i ↦ by
        by_cases hi1 : i.1 + 1 ≤ n
        · simp only [Fin.val_castSucc, Nat.le_of_succ_le hi1, ↓reduceDIte, Fin.val_succ, hi1]
          exact P.2.2.2 ⟨i.1, by omega⟩
        · have hi0 : i.1 ≤ n := by have := i.2; omega
          simp only [Fin.val_castSucc, hi0, ↓reduceDIte, Fin.val_succ, hi1]
          have hL : (⟨i.1, by omega⟩ : Fin (Module.finrank F W + 1)) =
              Fin.last (Module.finrank F W) := by ext; simp [hW]; omega
          rw [hL, P.2.2.1]
          exact lt_of_le_of_ne hWU fun heq ↦ by
            have := congrArg (fun M : Submodule F V ↦ Module.finrank F M) heq; omega⟩,
     by simp only [le_refl, ↓reduceDIte]
        have hL : (⟨n, by omega⟩ : Fin (Module.finrank F W + 1)) =
            Fin.last (Module.finrank F W) := by ext; simp [hW]
        rw [hL, P.2.2.1]⟩
  left_inv Q := Subtype.ext (Subtype.ext (funext fun i ↦ by
    dsimp only; split_ifs with hi
    · rfl
    · have hilast : i = Fin.last (Module.finrank F U) := by ext; have := i.2; simp; omega
      subst hilast; exact Q.1.2.2.1.symm))
  right_inv P := Subtype.ext (funext fun i ↦ by
    dsimp only; split_ifs with hi; exacts [rfl, absurd (by have := i.2; omega) hi])
private lemma prefixChainProb_step (P : PMF V) {n : ℕ} {W U : Submodule F V}
    (hWU : W ≤ U) (hW : Module.finrank F W = n) (hU : Module.finrank F U = n + 1)
    (Q : { Q : PrefixChain F U // Q.1 ⟨n, by omega⟩ = W }) :
    prefixChainProb P Q.1 = prefixChainProb P (prefixChainStepEquiv hWU hW hU Q) *
      ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)) := by
  rw [prefixChainProb, prefixChainProb]
  have hsplit : (∏ i : Fin (Module.finrank F U),
      (subspaceMass F P (Q.1.1 i.succ) - subspaceMass F P (Q.1.1 i.castSucc)) /
        (1 - subspaceMass F P (Q.1.1 i.castSucc))) =
      ∏ i : Fin (Module.finrank F W + 1),
        (subspaceMass F P (Q.1.1 ⟨i.1 + 1, by omega⟩) -
          subspaceMass F P (Q.1.1 ⟨i.1, by omega⟩)) /
          (1 - subspaceMass F P (Q.1.1 ⟨i.1, by omega⟩)) :=
    Finset.prod_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun _ _ ↦ rfl
  rw [hsplit, Fin.prod_univ_castSucc]; congr 1
  have hlast1 : (⟨(Fin.last (Module.finrank F W)).1 + 1, by omega⟩ :
      Fin (Module.finrank F U + 1)) = Fin.last (Module.finrank F U) := by ext; simp; omega
  have hlast0 : (⟨(Fin.last (Module.finrank F W)).1, by omega⟩ :
      Fin (Module.finrank F U + 1)) = ⟨n, by omega⟩ := by ext; simp [hW]
  rw [hlast1, hlast0, Q.1.2.2.1, Q.2]
/-- Markov total-probability transition for `chainMarginalProb` from step `j` to `j + 1`. -/
theorem chainMarginalProb_succ [Finite V] [Fintype (Submodule F V)] {P : PMF V}
    (hP : SpanningSupport F P) (j : Fin (Module.finrank F V)) {U : Submodule F V}
    (hU : Module.finrank F U = j + 1)
    [DecidablePred fun W : Submodule F V ↦ W ≤ U ∧ Module.finrank F W = j] :
    chainMarginalProb F P j.succ U =
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ W ≤ U ∧ Module.finrank F W = j),
        chainMarginalProb F P j.castSucc W *
          ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)) := by
  classical
  have : Module.Finite F V := .of_finite
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let := Fintype.ofFinite (PrefixChain F U)
  rw [chainMarginalProb_eq_sum_prefix hP j.succ (by simpa using hU)]
  have hmap := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.filter (fun W : Submodule F V ↦ W ≤ U ∧ Module.finrank F W = j))
    (g := fun Q : PrefixChain F U ↦ Q.1 ⟨j.1, by omega⟩) (f := fun Q ↦ prefixChainProb P Q)
    (fun Q _ ↦ mem_filter.mpr ⟨mem_univ _, by
      have h0 : (⟨j.1, by omega⟩ : Fin (Module.finrank F U)).castSucc = ⟨j.1, by omega⟩ := rfl
      have h1 : (⟨j.1, by omega⟩ : Fin (Module.finrank F U)).succ =
          Fin.last (Module.finrank F U) := by ext; simp [hU]
      have hlt : Q.1 ⟨j.1, by omega⟩ < Q.1 (Fin.last (Module.finrank F U)) := by
        simpa only [h0, h1] using Q.2.2.2 ⟨j.1, by omega⟩
      rw [Q.2.2.1] at hlt; exact hlt.le, by
      have h := finrank_chain_eq_add Q.1 Q.2.2.2
        (by rw [Q.2.1, Q.2.2.1, finrank_bot, zero_add]) ⟨j.1, by omega⟩
      rw [Q.2.1, finrank_bot, zero_add] at h; exact h⟩)
  rw [← hmap]; refine Finset.sum_congr rfl fun W hWmem ↦ ?_
  rcases (mem_filter.mp hWmem).2 with ⟨hWU, hWdim⟩
  let := Fintype.ofFinite (PrefixChain F W)
  have hsub : (∑ Q ∈ Finset.univ.filter (fun Q : PrefixChain F U ↦ Q.1 ⟨j.1, by omega⟩ = W),
      prefixChainProb P Q) =
      ∑ Q : { Q : PrefixChain F U // Q.1 ⟨j.1, by omega⟩ = W }, prefixChainProb P Q.1 :=
    Finset.sum_subtype _ (fun _ ↦ by simp) _
  rw [hsub, chainMarginalProb_eq_sum_prefix hP j.castSucc (by simpa using hWdim), Finset.sum_mul]
  exact Fintype.sum_equiv (prefixChainStepEquiv hWU hWdim hU) _ _
    (prefixChainProb_step P hWU hWdim hU)
/-- First-step chain marginal probability for a 1-dimensional subspace `L`. -/
theorem chainMarginalProb_one [Finite V] [Nontrivial V] {P : PMF V} (hP : SpanningSupport F P)
    {L : Submodule F V} (hL : Module.finrank F L = 1) :
    chainMarginalProb F P (⟨0, Module.finrank_pos⟩ : Fin (Module.finrank F V)).succ L =
      (subspaceMass F P L - (P 0).toReal) / (1 - (P 0).toReal) := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let := Fintype.ofFinite (Submodule F V); have : Module.Finite F V := .of_finite
  rw [chainMarginalProb_succ hP ⟨0, Module.finrank_pos⟩ (by simpa using hL)]
  have hfilt : Finset.univ.filter (fun W : Submodule F V ↦ W ≤ L ∧ Module.finrank F W = 0) =
      {⊥} := by
    ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h0⟩ ↦ Submodule.finrank_eq_zero.mp h0, fun h ↦ h ▸ ⟨bot_le, finrank_bot _ _⟩⟩
  rw [hfilt, Finset.sum_singleton, show (⟨0, Module.finrank_pos⟩ :
      Fin (Module.finrank F V)).castSucc = 0 from Fin.ext rfl, chainMarginalProb_zero hP,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, subspaceMass_bot]
/-- Coverage depth reordered by step `j` and subspace via `chainMarginalProb`. -/
theorem coverageDepth_eq_sum_fin_marginal [Finite V] [Nontrivial V] [Fintype (Submodule F V)]
    {P : PMF V} (hP : SpanningSupport F P) :
    coverageDepth F P = ∑ j : Fin (Module.finrank F V),
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j),
        chainMarginalProb F P j.castSucc W * (1 - subspaceMass F P W)⁻¹ := by
  classical
  have : Module.Finite F V := .of_finite
  rw [coverageDepth_eq_sum_flagChain hP]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j))
      (g := fun S : FlagChain F V ↦ S j.castSucc)
      (fun S _ ↦ mem_filter.mpr ⟨mem_univ _, by simpa using finrank_flagChain S j.castSucc⟩)]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [chainMarginalProb_eq_sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2]
/-- Coverage depth reordered by step `j`, subspace `W`, and chains with `S j.castSucc = W`. -/
theorem coverageDepth_eq_sum_fin_subspace [Finite V] [Nontrivial V] [Fintype (Submodule F V)]
    [DecidableEq (Submodule F V)] {P : PMF V} (hP : SpanningSupport F P) :
    coverageDepth F P = ∑ j : Fin (Module.finrank F V),
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j),
        ∑ S ∈ Finset.univ.filter (fun S : FlagChain F V ↦ S j.castSucc = W),
          flagChainProb F P S * (1 - subspaceMass F P W)⁻¹ := by
  rw [coverageDepth_eq_sum_fin_marginal hP]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
  rw [chainMarginalProb_eq_sum_filter, Finset.sum_mul]
end MarginalIdentities

end Papers.arxiv_2610_07370
