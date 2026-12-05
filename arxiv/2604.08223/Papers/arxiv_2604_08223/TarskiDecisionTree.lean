module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic-to-Quantum Upper Bounds for `TARSKI(n, 2)` and `TARSKI(n, 3)` (`§1.2`)

This module proves under standard Lean axioms (`0` megatheorems, `0` external assumptions) that the
bounded-error quantum query complexity of `TARSKI(n, k)` for `k ∈ {2, 3}` is `O((log n)^2)`,
supplying the upper-bound half of Corollary 2 (`main.tex:74-78`):

1. **Classical decision tree to XOR quantum query simulation**
   (`quantumQueryComplexityRel_le_of_decisionTree`): any depth-`D` deterministic query decision tree
   solving a relation `R` on `S ⊆ G^ι` embeds into a `D`-query zero-error `XorQuantumAlgorithm`.
2. **1D and 2D Tarski `O((log n)^2)` upper bound** (`tarski_2d_quantum_query_upper_bound`,
   following Dang, Qi, and Ye 2011).
3. **3D Tarski `O((log n)^2)` upper bound** (`tarski_3d_quantum_query_upper_bound`, following the
   `O(log n)` 2D-slice witness subroutine of Fearnley, Pálvölgyi, and Savani 2022 / Chen and Li
   2022).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function Cslib.Quantum

/-! ### 1. Classical Query Decision Trees and Quantum Simulation -/

/-- A deterministic query decision tree querying coordinates `q : ι` with answers in `G` and
returning outputs in `H`. -/
inductive QueryDecisionTree (ι G H : Type*) : Type _
  /-- Halt and output `out : H` without further queries. -/
  | leaf (out : H) : QueryDecisionTree ι G H
  /-- Query coordinate `q : ι` and branch on the oracle answer `g : G`. -/
  | node (q : ι) (next : G → QueryDecisionTree ι G H) : QueryDecisionTree ι G H

/-- Classical evaluation of `QueryDecisionTree` on an input `s : ι → G`. -/
@[expose] def QueryDecisionTree.eval {ι G H : Type*} :
    QueryDecisionTree ι G H → (ι → G) → H
  | .leaf out, _ => out
  | .node q next, s => (next (s q)).eval s

/-- Evaluation of a leaf decision tree. -/
@[simp]
theorem QueryDecisionTree.eval_leaf {ι G H : Type*} (out : H) (s : ι → G) :
    (QueryDecisionTree.leaf out : QueryDecisionTree ι G H).eval s = out :=
  rfl

/-- Evaluation of a query-node decision tree. -/
@[simp]
theorem QueryDecisionTree.eval_node {ι G H : Type*} (q : ι)
    (next : G → QueryDecisionTree ι G H) (s : ι → G) :
    (QueryDecisionTree.node q next).eval s = (next (s q)).eval s :=
  rfl

/-- Predicate asserting that every root-to-leaf path of a `QueryDecisionTree` makes at most `D`
queries. -/
@[expose] def QueryDecisionTree.depthLe {ι G H : Type*} :
    QueryDecisionTree ι G H → ℕ → Prop
  | .leaf _, _ => True
  | .node _ _, 0 => False
  | .node _ next, D + 1 => ∀ g : G, (next g).depthLe D

/-- A leaf decision tree has depth `≤ D` for every `D`. -/
@[simp]
theorem QueryDecisionTree.depthLe_leaf {ι G H : Type*} (out : H) (D : ℕ) :
    (QueryDecisionTree.leaf out : QueryDecisionTree ι G H).depthLe D :=
  trivial

/-- No query-node decision tree has depth `≤ 0`. -/
@[simp]
theorem QueryDecisionTree.not_depthLe_node_zero {ι G H : Type*} (q : ι)
    (next : G → QueryDecisionTree ι G H) :
    ¬ (QueryDecisionTree.node q next).depthLe 0 :=
  id

/-- Depth bound recurrence for a query-node decision tree at `D + 1`. -/
theorem QueryDecisionTree.depthLe_node_succ {ι G H : Type*} (q : ι)
    (next : G → QueryDecisionTree ι G H) (D : ℕ) :
    (QueryDecisionTree.node q next).depthLe (D + 1) ↔ ∀ g : G, (next g).depthLe D :=
  Iff.rfl

/-- Monotonicity of `QueryDecisionTree.depthLe` in the depth bound. -/
theorem QueryDecisionTree.depthLe_mono {ι G H : Type*} {t : QueryDecisionTree ι G H}
    {D₁ D₂ : ℕ} (h : t.depthLe D₁) (hle : D₁ ≤ D₂) : t.depthLe D₂ := by
  induction t generalizing D₁ D₂ with
  | leaf _ => trivial
  | node q next ih =>
    rcases D₁ with _ | D₁
    · cases h
    · rcases D₂ with _ | D₂
      · omega
      · intro g
        exact ih g (h g) (by omega)

/-- Sequential composition (monadic bind) of query decision trees, adding depths. -/
@[expose] def QueryDecisionTree.bind {ι G α β : Type*} :
    QueryDecisionTree ι G α → (α → QueryDecisionTree ι G β) → QueryDecisionTree ι G β
  | .leaf a, k => k a
  | .node q next, k => .node q fun g ↦ (next g).bind k

@[simp]
theorem QueryDecisionTree.eval_bind {ι G α β : Type*} (t : QueryDecisionTree ι G α)
    (k : α → QueryDecisionTree ι G β) (s : ι → G) :
    (t.bind k).eval s = (k (t.eval s)).eval s := by
  induction t with
  | leaf a => rfl
  | node q next ih => exact ih (s q)

theorem QueryDecisionTree.depthLe_bind {ι G α β : Type*} {t : QueryDecisionTree ι G α}
    {k : α → QueryDecisionTree ι G β} {D₁ D₂ : ℕ}
    (ht : t.depthLe D₁) (hk : ∀ a, (k a).depthLe D₂) :
    (t.bind k).depthLe (D₁ + D₂) := by
  induction t generalizing D₁ with
  | leaf a =>
    exact QueryDecisionTree.depthLe_mono (hk a) (by omega)
  | node q next ih =>
    rcases D₁ with _ | D₁
    · cases ht
    · rw [Nat.succ_add]
      intro g
      exact ih g (ht g)

/-- Determine the `t`-th query coordinate of `tree` using recorded answers `ans : ℕ → G` at steps
`0, …, t - 1` (defaulting to `i₀` if a leaf has already been reached). -/
private def treeQueryAt {ι G H : Type*} (i₀ : ι) :
    QueryDecisionTree ι G H → ℕ → (ℕ → G) → ι
  | .leaf _, _, _ => i₀
  | .node q _, 0, _ => q
  | .node _ next, t + 1, ans => treeQueryAt i₀ (next (ans 0)) t (fun r ↦ ans (r + 1))

/-- Evaluate `tree` from a stream of recorded answers `ans : ℕ → G` (returning `h₀` if fuel `D`
is exhausted, which never happens when `tree.depthLe D`). -/
private def treeEvalFromAns {ι G H : Type*} (h₀ : H) :
    QueryDecisionTree ι G H → ℕ → (ℕ → G) → H
  | .leaf out, _, _ => out
  | .node _ _, 0, _ => h₀
  | .node _ next, D + 1, ans => treeEvalFromAns h₀ (next (ans 0)) D (fun r ↦ ans (r + 1))

private theorem treeQueryAt_congr {ι G H : Type*} (i₀ : ι) (tree : QueryDecisionTree ι G H) :
    ∀ (t : ℕ) {ans₁ ans₂ : ℕ → G}, (∀ r < t, ans₁ r = ans₂ r) →
      treeQueryAt i₀ tree t ans₁ = treeQueryAt i₀ tree t ans₂ := by
  induction tree with
  | leaf _ => intros; rfl
  | node q next ih =>
    intro t ans₁ ans₂ heq
    rcases t with _ | t
    · rfl
    · simp only [treeQueryAt]
      rw [heq 0 (Nat.zero_lt_succ t)]
      exact ih (ans₂ 0) t fun r hr ↦ heq (r + 1) (Nat.succ_lt_succ hr)

private theorem treeQueryAt_eq_next {ι G H : Type*} (i₀ : ι) (q : ι)
    (next : G → QueryDecisionTree ι G H) (t : ℕ) (ans : ℕ → G) :
    treeQueryAt i₀ (.node q next) (t + 1) ans =
      treeQueryAt i₀ (next (ans 0)) t (fun r ↦ ans (r + 1)) :=
  rfl

private def treeWSeq {ι G H : Type*} {D B : ℕ} (i₀ : ι)
    (tree : QueryDecisionTree ι G H) (enc : G → Fin B → Bool)
    (w₀ : Fin D → Fin B → Bool) (wToAns : (Fin D → Fin B → Bool) → ℕ → G)
    (s : ι → G) : ℕ → (Fin D → Fin B → Bool)
  | 0 => w₀
  | t + 1 =>
    let wt := treeWSeq i₀ tree enc w₀ wToAns s t
    if ht : t < D then
      Function.update wt ⟨t, ht⟩ (enc (s (treeQueryAt i₀ tree t (wToAns wt))))
    else wt

/-- Every depth-`D` classical query decision tree solving `R` on `S` can be simulated by a
`D`-query `XorQuantumAlgorithm` with success probability `1` (hence `Q_ε(R) ≤ D` for all
`ε ≥ 0`). -/
theorem quantumQueryComplexityRel_le_of_decisionTree {ι G H : Type*} [Nonempty ι] [Fintype ι]
    [Finite G] [Nonempty H] {S : Set (ι → G)} {R : S → H → Prop} {D : ℕ}
    (tree : QueryDecisionTree ι G H) (hdepth : tree.depthLe D)
    (hcorr : ∀ s : S, R s (tree.eval s.1)) {ε : ℝ} (hε : 0 ≤ ε) :
    quantumQueryComplexityRel S R ε ≤ D := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let B := Fintype.card G
  let eG := Fintype.equivFin G
  let enc : G → Fin B → Bool := fun g j ↦ decide (eG g = j)
  have henc_inj : Function.Injective enc := by
    intro g₁ g₂ h
    have hj := congrFun h (eG g₁)
    simp only [enc, decide_true] at hj
    exact eG.injective (of_decide_eq_true hj.symm).symm
  let i₀ : ι := Classical.arbitrary ι
  let h₀ : H := Classical.arbitrary H
  -- Note: if `G` is empty while `ι` is nonempty, `S` is empty!
  by_cases hG : Nonempty G
  · let g₀ : G := Classical.arbitrary G
    let dec (a : Fin B → Bool) : G :=
      if hg : ∃ g : G, enc g = a then hg.choose else g₀
    have hdec_enc (g : G) : dec (enc g) = g := by
      dsimp only [dec]
      split_ifs with hex
      · exact henc_inj hex.choose_spec
      · exact (hex ⟨g, rfl⟩).elim
    let W := Fin D → Fin B → Bool
    let a₀ : Fin B → Bool := fun _ ↦ false
    let w₀ : W := fun _ ↦ a₀
    let wToAns (w : W) (r : ℕ) : G :=
      if hr : r < D then dec (w ⟨r, hr⟩) else g₀
    let loadPerm (t : Fin D) : Equiv.Perm (ι × (Fin B → Bool) × W) :=
      { toFun := fun ⟨i, a, w⟩ ↦
          let qt := treeQueryAt i₀ tree t.val (wToAns w)
          let i' := if i = i₀ then qt else if i = qt then i₀ else i
          (i', w t, Function.update w t a)
        invFun := fun ⟨i, a, w⟩ ↦
          let qt := treeQueryAt i₀ tree t.val (wToAns w)
          let i' := if i = i₀ then qt else if i = qt then i₀ else i
          (i', w t, Function.update w t a)
        left_inv := fun ⟨i, a, w⟩ ↦ by
          dsimp only
          have hqt : treeQueryAt i₀ tree t.val (wToAns (Function.update w t a)) =
              treeQueryAt i₀ tree t.val (wToAns w) := by
            refine treeQueryAt_congr i₀ tree t.val fun r hr ↦ ?_
            have hrD : r < D := hr.trans t.isLt
            have hne : (⟨r, hrD⟩ : Fin D) ≠ t := fun h ↦ by
              have : r = t.val := congrArg Fin.val h
              omega
            simp [wToAns, hrD, Function.update_of_ne hne]
          rw [hqt]
          set qt := treeQueryAt i₀ tree t.val (wToAns w)
          have hi : (if (if i = i₀ then qt else if i = qt then i₀ else i) = i₀ then qt
              else if (if i = i₀ then qt else if i = qt then i₀ else i) = qt then i₀
              else if i = i₀ then qt else if i = qt then i₀ else i) = i := by
            by_cases h1 : i = i₀
            · subst h1; simp
            · by_cases h2 : i = qt
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp only [hi, Function.update_self, Function.update_idem, Function.update_eq_self]
        right_inv := fun ⟨i, a, w⟩ ↦ by
          dsimp only
          have hqt : treeQueryAt i₀ tree t.val (wToAns (Function.update w t a)) =
              treeQueryAt i₀ tree t.val (wToAns w) := by
            refine treeQueryAt_congr i₀ tree t.val fun r hr ↦ ?_
            have hrD : r < D := hr.trans t.isLt
            have hne : (⟨r, hrD⟩ : Fin D) ≠ t := fun h ↦ by
              have : r = t.val := congrArg Fin.val h
              omega
            simp [wToAns, hrD, Function.update_of_ne hne]
          rw [hqt]
          set qt := treeQueryAt i₀ tree t.val (wToAns w)
          have hi : (if (if i = i₀ then qt else if i = qt then i₀ else i) = i₀ then qt
              else if (if i = i₀ then qt else if i = qt then i₀ else i) = qt then i₀
              else if i = i₀ then qt else if i = qt then i₀ else i) = i := by
            by_cases h1 : i = i₀
            · subst h1; simp
            · by_cases h2 : i = qt
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp only [hi, Function.update_self, Function.update_idem, Function.update_eq_self] }
    let permToIso (π : Equiv.Perm (ι × (Fin B → Bool) × W)) :
        ValueState ι (Fin B → Bool) W ≃ₗᵢ[ℂ] ValueState ι (Fin B → Bool) W :=
      permStep (fun _ : Unit ↦ π) ()
    let stepPerm (t : ℕ) : Equiv.Perm (ι × (Fin B → Bool) × W) :=
      if ht0 : t = 0 then
        if h0 : 0 < D then loadPerm ⟨0, h0⟩ else Equiv.refl _
      else if htD : t < D then
        (loadPerm ⟨t - 1, by omega⟩).trans (loadPerm ⟨t, htD⟩)
      else if htEq : t = D then
        loadPerm ⟨D - 1, by omega⟩
      else Equiv.refl _
    let ψ₀ : ValueState ι (Fin B → Bool) W := ket (i₀, a₀, w₀)
    let A : XorQuantumAlgorithm ι G H :=
      { B := B
        W := W
        instFintypeW := inferInstance
        instDecidableEqW := inferInstance
        enc := enc
        enc_injective := henc_inj
        U := fun t ↦ permToIso (stepPerm t)
        ψ₀ := ψ₀
        norm_ψ₀ := norm_ket (i₀, a₀, w₀)
        out := fun ⟨_, _, w⟩ ↦ treeEvalFromAns h₀ tree D (wToAns w) }
    refine quantumQueryComplexityRel_le_of_algorithm A fun s ↦ ?_
    have hperm_ket (π : Equiv.Perm (ι × (Fin B → Bool) × W))
        (p : ι × (Fin B → Bool) × W) :
        permToIso π (ket p) = ket (π p) := by
      ext q
      simp only [permToIso, permStep_apply, ket_apply, Equiv.symm_apply_eq]
    have horacle_ket : ∀ p : ι × (Fin B → Bool) × W,
        valueOracle (xorOracleStep enc) s.1 (ket p) =
          ket (p.1, xorPerm (enc (s.1 p.1)) p.2.1, p.2.2) := fun ⟨p₁, p₂, p₃⟩ ↦ by
      ext ⟨i, a, w⟩
      simp only [valueOracle_xorOracleStep_apply, ket_apply, Prod.mk.injEq]
      have hxor : xorPerm (enc (s.1 i)) a = p₂ ↔ a = xorPerm (enc (s.1 i)) p₂ :=
        ⟨fun h ↦ by rw [← h]; exact ((xorPerm _).left_inv a).symm,
         fun h ↦ by rw [h]; exact (xorPerm _).left_inv p₂⟩
      by_cases hi : i = p₁
      · subst hi; simp only [true_and, hxor]
      · simp only [hi, false_and, ↓reduceIte]
    let wSeq : ℕ → W := treeWSeq i₀ tree enc w₀ wToAns s.1
    have hwSeq_zero : wSeq 0 = w₀ := rfl
    have hwSeq_succ (t : ℕ) : wSeq (t + 1) =
        if ht : t < D then
          Function.update (wSeq t) ⟨t, ht⟩ (enc (s.1 (treeQueryAt i₀ tree t (wToAns (wSeq t)))))
        else wSeq t := rfl
    have hwSeq_ge (t : ℕ) (r : Fin D) (hle : t ≤ r.val) : wSeq t r = a₀ := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [hwSeq_succ]
        split_ifs with ht
        · have hne : r ≠ ⟨t, ht⟩ := fun h ↦ by
            have : r.val = t := congrArg Fin.val h
            omega
          rw [Function.update_of_ne hne]
          exact ih (by omega)
        · exact ih (by omega)
    have hwSeq_lt (t₁ t₂ : ℕ) (h12 : t₁ ≤ t₂) (r : Fin D) (hr : r.val < t₁) :
        wSeq t₂ r = wSeq t₁ r := by
      induction t₂ with
      | zero => omega
      | succ t₂ ih =>
        rcases eq_or_lt_of_le h12 with rfl | hlt
        · rfl
        · have hle' : t₁ ≤ t₂ := by omega
          rw [hwSeq_succ]
          split_ifs with ht₂
          · have hne : r ≠ ⟨t₂, ht₂⟩ := fun h ↦ by
              have : r.val = t₂ := congrArg Fin.val h
              omega
            rw [Function.update_of_ne hne, ih hle']
          · exact ih hle'
    have hrun_t : ∀ t : ℕ, t ≤ D →
        A.finalState s.1 t =
          if ht : t < D then
            (ket (loadPerm ⟨t, ht⟩ (i₀, a₀, wSeq t)) : ValueState ι (Fin B → Bool) W)
          else
            (ket (i₀, a₀, wSeq D) : ValueState ι (Fin B → Bool) W) := by
      intro t ht
      induction t with
      | zero =>
        by_cases hD0 : 0 < D
        · rw [XorQuantumAlgorithm.finalState_eq_runValue]
          simp only [runValue, A, hD0, ↓reduceDIte, stepPerm,
            LinearIsometryEquiv.coe_toLinearIsometry, ψ₀, hwSeq_zero, hperm_ket]
        · have hDz : D = 0 := by omega
          subst hDz
          rw [XorQuantumAlgorithm.finalState_eq_runValue]
          simp only [runValue, A, lt_self_iff_false, ↓reduceDIte,
            stepPerm, LinearIsometryEquiv.coe_toLinearIsometry, ψ₀, hwSeq_zero, permToIso]
          ext q
          simp [permStep_apply]
      | succ t ih =>
        have ht_lt : t < D := by omega
        have ih' := ih ht_lt.le
        rw [dite_eq_left ht_lt] at ih'
        change permToIso (stepPerm (t + 1))
          (valueOracle (xorOracleStep enc) s.1 (A.finalState s.1 t)) = _
        rw [ih']
        set qt := treeQueryAt i₀ tree t (wToAns (wSeq t))
        have hwt_a₀ : wSeq t ⟨t, ht_lt⟩ = a₀ := hwSeq_ge t ⟨t, ht_lt⟩ le_rfl
        have hupd_self : Function.update (wSeq t) ⟨t, ht_lt⟩ a₀ = wSeq t := by
          ext r j
          by_cases hr : r = ⟨t, ht_lt⟩
          · subst hr; rw [Function.update_self, hwt_a₀]
          · rw [Function.update_of_ne hr]
        have hload_eval : loadPerm ⟨t, ht_lt⟩ (i₀, a₀, wSeq t) = (qt, a₀, wSeq t) := by
          simp [loadPerm, qt, hwt_a₀, hupd_self]
        have hxor_a₀ : xorPerm (enc (s.1 qt)) a₀ = enc (s.1 qt) := by
          ext j; simp [a₀]
        have hw_next : Function.update (wSeq t) ⟨t, ht_lt⟩ (enc (s.1 qt)) = wSeq (t + 1) := by
          rw [hwSeq_succ, dite_eq_left ht_lt]
        have hqt_next : treeQueryAt i₀ tree t (wToAns (wSeq (t + 1))) = qt := by
          refine treeQueryAt_congr i₀ tree t fun r hr ↦ ?_
          have hrD : r < D := hr.trans ht_lt
          simp only [wToAns, hrD, ↓reduceDIte]
          exact congrArg dec (hwSeq_lt t (t + 1) (Nat.le_succ t) ⟨r, hrD⟩ hr)
        have hback : loadPerm ⟨t, ht_lt⟩ (qt, enc (s.1 qt), wSeq t) =
            (i₀, a₀, wSeq (t + 1)) := by
          have hi' : (if qt = i₀ then qt else i₀) = i₀ := by
            split_ifs with h
            · exact h
            · rfl
          simp [loadPerm, qt, hi', hwt_a₀, hw_next]
        rw [hload_eval, horacle_ket, hxor_a₀, hperm_ket]
        by_cases ht1 : t + 1 < D
        · have hstep : stepPerm (t + 1) =
              (loadPerm ⟨t, ht_lt⟩).trans (loadPerm ⟨t + 1, ht1⟩) := by
            simp [stepPerm, ht1]
          rw [dite_eq_left ht1, hstep]
          dsimp only [Equiv.trans_apply]
          rw [hback]
        · have ht_eq : t + 1 = D := by omega
          rw [dite_eq_right ht1]
          have hstep : stepPerm (t + 1) = loadPerm ⟨t, ht_lt⟩ := by
            dsimp only [stepPerm]
            rw [dite_eq_right (Nat.succ_ne_zero t), dite_eq_right ht1, dite_eq_left ht_eq]
            exact congrArg loadPerm (Fin.ext (by dsimp only; omega))
          rw [hstep, hback, ht_eq]
    have hfinal := hrun_t D le_rfl
    rw [dite_eq_right (lt_irrefl D)] at hfinal
    -- Prove `treeEvalFromAns h₀ tree D (wToAns (wSeq D)) = tree.eval s.1`:
    have heval_eq : ∀ (tr : QueryDecisionTree ι G H) (rem off : ℕ),
        off + rem ≤ D →
        tr.depthLe rem →
        (∀ t < rem,
          wToAns (wSeq D) (off + t) =
            s.1 (treeQueryAt i₀ tr t (fun r ↦ wToAns (wSeq D) (off + r)))) →
        treeEvalFromAns h₀ tr rem (fun r ↦ wToAns (wSeq D) (off + r)) = tr.eval s.1 := by
      intro tr
      induction tr with
      | leaf out =>
        intro rem off _ _ _
        rfl
      | node q next ih =>
        intro rem off hle hdep hans
        rcases rem with _ | rem
        · cases hdep
        · have h0 := hans 0 (Nat.zero_lt_succ rem)
          have h0_raw : wToAns (wSeq D) (off + 0) = s.1 q := by
            simpa only [treeQueryAt] using h0
          simp only [Nat.add_zero, treeQueryAt] at h0
          simp only [treeEvalFromAns, QueryDecisionTree.eval]
          rw [h0_raw]
          have hshift : (fun r ↦ wToAns (wSeq D) (off + (r + 1))) =
              (fun r ↦ wToAns (wSeq D) (off + 1 + r)) := by
            funext r; congr 1; omega
          rw [hshift]
          refine ih (s.1 q) rem (off + 1) (by omega) (hdep (s.1 q)) fun t ht ↦ ?_
          have ht1 := hans (t + 1) (Nat.succ_lt_succ ht)
          rw [show off + 1 + t = off + (t + 1) by omega]
          rw [ht1, treeQueryAt_eq_next, h0_raw]
          refine congrArg s.1 (congrArg (treeQueryAt i₀ _ t) ?_)
          funext r
          exact congrArg (wToAns (wSeq D)) (by omega)
    have hans_root (t : ℕ) (ht : t < D) :
        wToAns (wSeq D) t = s.1 (treeQueryAt i₀ tree t (wToAns (wSeq D))) := by
      have hwD : wSeq D ⟨t, ht⟩ = wSeq (t + 1) ⟨t, ht⟩ :=
        hwSeq_lt (t + 1) D (by omega) ⟨t, ht⟩ (Nat.lt_succ_self t)
      have hw_t1 : wSeq (t + 1) ⟨t, ht⟩ =
          enc (s.1 (treeQueryAt i₀ tree t (wToAns (wSeq t)))) := by
        rw [hwSeq_succ, dite_eq_left ht, Function.update_self]
      have hqt_eq : treeQueryAt i₀ tree t (wToAns (wSeq t)) =
          treeQueryAt i₀ tree t (wToAns (wSeq D)) := by
        refine treeQueryAt_congr i₀ tree t fun r hr ↦ ?_
        have hrD : r < D := hr.trans ht
        simp only [wToAns, hrD, ↓reduceDIte]
        exact congrArg dec (hwSeq_lt t D ht.le ⟨r, hrD⟩ hr).symm
      simp only [wToAns, ht, ↓reduceDIte, hwD, hw_t1, hdec_enc, hqt_eq]
    have hout_eq : A.out (i₀, a₀, wSeq D) = tree.eval s.1 := by
      dsimp only [A]
      simpa using heval_eq tree D 0 (by omega) hdepth (by simpa using hans_root)
    have hR_out : R s (A.out (i₀, a₀, wSeq D)) := hout_eq ▸ hcorr s
    rw [XorQuantumAlgorithm.successProb_eq_measureProb, hfinal, measureProb]
    have hmem : (i₀, a₀, wSeq D) ∈ univ.filter (fun q ↦ R s (A.out q)) :=
      mem_filter.mpr ⟨mem_univ _, hR_out⟩
    let ψD : ValueState ι (Fin B → Bool) W := ket (i₀, a₀, wSeq D)
    have hprob1 : (1 : ℝ) ≤ ∑ q ∈ univ.filter (fun q ↦ R s (A.out q)),
        ‖ψD.ofLp q‖ ^ 2 := by
      refine (?_ : (1 : ℝ) ≤ ‖ψD.ofLp (i₀, a₀, wSeq D)‖ ^ 2).trans
        (single_le_sum (f := fun q ↦ ‖ψD.ofLp q‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem)
      simp [ψD, ket]
    linarith
  · -- Empty `G` with nonempty `ι` means `ι → G` (and hence `S`) is empty!
    have hG_empty : IsEmpty G := not_nonempty_iff.mp hG
    let A : XorQuantumAlgorithm ι G H :=
      { B := 0
        W := Unit
        instFintypeW := inferInstance
        instDecidableEqW := inferInstance
        enc := fun g ↦ (hG_empty.false g).elim
        enc_injective := fun g ↦ (hG_empty.false g).elim
        U := fun _ ↦ LinearIsometryEquiv.refl ℂ _
        ψ₀ := ket (i₀, fun z ↦ Fin.elim0 z, ())
        norm_ψ₀ := norm_ket _
        out := fun _ ↦ h₀ }
    refine (quantumQueryComplexityRel_le_of_algorithm (T := 0) A fun s ↦
      (hG_empty.false (s.1 i₀)).elim).trans (Nat.zero_le D)

/-! ### 2. 1D and 2D Tarski Decision Trees (`O((log n)^2)`, Dang–Qi–Ye 2011) -/

/-- 1D binary search decision tree along coordinate `1` of a 2D slice `{x₀} × [a, b]` (`a ≤ b` in
`Fin n`), returning `y ∈ [a, b]` with `(f ![x₀, y]) 1 = y` whenever `y ↦ (f ![x₀, y]) 1` maps
`[a, b]` monotonically into `[a, b]` and `b.val - a.val < 2 ^ fuel`. -/
private def slice1DTree2 {n : ℕ} (x₀ : Fin n) :
    ℕ → (a b : Fin n) → QueryDecisionTree (GridLattice n 2) (GridLattice n 2) (Fin n)
  | 0, a, _ => .leaf a
  | fuel + 1, a, b =>
    if hle : b ≤ a then
      .leaf a
    else
      let m : Fin n := ⟨(a.val + b.val) / 2, by have := a.isLt; have := b.isLt; omega⟩
      .node ![x₀, m] fun ans ↦
        if hlt : ans 1 < m then
          let b' : Fin n := ⟨m.val - 1, by have := m.isLt; omega⟩
          slice1DTree2 x₀ fuel a b'
        else if hgt : m < ans 1 then
          let a' : Fin n := ⟨m.val + 1, by have := b.isLt; omega⟩
          slice1DTree2 x₀ fuel a' b
        else
          .leaf m

private theorem slice1DTree2_depthLe {n : ℕ} (x₀ : Fin n) (fuel : ℕ) (a b : Fin n) :
    (slice1DTree2 x₀ fuel a b).depthLe fuel := by
  induction fuel generalizing a b with
  | zero => trivial
  | succ fuel ih =>
    simp only [slice1DTree2]
    split_ifs with hle
    · exact QueryDecisionTree.depthLe_mono trivial (Nat.zero_le _)
    · intro ans
      dsimp only
      split_ifs
      · exact ih a _
      · exact ih _ b
      · exact QueryDecisionTree.depthLe_mono trivial (Nat.zero_le _)

private theorem slice1DTree2_spec {n : ℕ} (x₀ : Fin n)
    {f : GridLattice n 2 → GridLattice n 2} (hf : Monotone f) :
    ∀ (fuel : ℕ) (a b : Fin n),
      a ≤ b →
      a ≤ f ![x₀, a] 1 →
      f ![x₀, b] 1 ≤ b →
      b.val - a.val < 2 ^ fuel →
      let y := (slice1DTree2 x₀ fuel a b).eval f
      a ≤ y ∧ y ≤ b ∧ f ![x₀, y] 1 = y := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hab hfa hfb hpow
    have heq : a = b := Fin.ext (by simp at hpow; have : a.val ≤ b.val := hab; omega)
    subst heq
    exact ⟨le_rfl, le_rfl, le_antisymm hfb hfa⟩
  | succ fuel ih =>
    intro a b hab hfa hfb hpow
    dsimp only
    rw [slice1DTree2]
    by_cases hba : b ≤ a
    · rw [dite_eq_left hba]
      have heq : a = b := le_antisymm hab hba
      subst heq
      exact ⟨le_rfl, le_rfl, le_antisymm hfb hfa⟩
    · rw [dite_eq_right hba]
      dsimp only [QueryDecisionTree.eval]
      have hab_lt : a.val < b.val := lt_of_le_of_ne hab (fun h ↦ hba (Fin.ext h).ge)
      set m : Fin n := ⟨(a.val + b.val) / 2, by have := a.isLt; have := b.isLt; omega⟩
      have ham : a ≤ m := Fin.le_iff_val_le_val.mpr (by dsimp only [m]; omega)
      have hmb : m ≤ b := Fin.le_iff_val_le_val.mpr (by dsimp only [m]; omega)
      have hmono_am : ![x₀, a] ≤ ![x₀, m] := fun i ↦ by fin_cases i <;> simp [ham]
      have hmono_mb : ![x₀, m] ≤ ![x₀, b] := fun i ↦ by fin_cases i <;> simp [hmb]
      by_cases hlt : f ![x₀, m] 1 < m
      · rw [dite_eq_left hlt]
        have hfm_ge_a : a ≤ f ![x₀, m] 1 := hfa.trans (hf hmono_am 1)
        have hgt_a : a.val < m.val := lt_of_le_of_lt hfm_ge_a hlt
        set b' : Fin n := ⟨m.val - 1, by have := m.isLt; omega⟩
        have hb'_val : b'.val = m.val - 1 := rfl
        have hab' : a ≤ b' := Fin.le_iff_val_le_val.mpr (by omega)
        have hb'm : ![x₀, b'] ≤ ![x₀, m] := fun i ↦ by
          fin_cases i
          · simp
          · change b' ≤ m
            exact Fin.le_iff_val_le_val.mpr (by omega)
        have hfb' : f ![x₀, b'] 1 ≤ b' := Fin.le_iff_val_le_val.mpr (by
          have h1 : (f ![x₀, b'] 1).val ≤ (f ![x₀, m] 1).val := hf hb'm 1
          have h2 : (f ![x₀, m] 1).val < m.val := hlt
          omega)
        have hpow' : b'.val - a.val < 2 ^ fuel := by
          rw [Nat.pow_succ] at hpow
          have hm_val : m.val = (a.val + b.val) / 2 := rfl
          omega
        obtain ⟨hy1, hy2, hy3⟩ := ih a b' hab' hfa hfb' hpow'
        exact ⟨hy1, hy2.trans (Fin.le_iff_val_le_val.mpr (by
          have : m.val ≤ b.val := hmb; omega)), hy3⟩
      · rw [dite_eq_right hlt]
        by_cases hgt : m < f ![x₀, m] 1
        · rw [dite_eq_left hgt]
          have hfm_le_b : f ![x₀, m] 1 ≤ b := (hf hmono_mb 1).trans hfb
          have hlt_b : m.val < b.val := lt_of_lt_of_le hgt hfm_le_b
          set a' : Fin n := ⟨m.val + 1, by have := b.isLt; omega⟩
          have ha'_val : a'.val = m.val + 1 := rfl
          have ha'b : a' ≤ b := Fin.le_iff_val_le_val.mpr (by omega)
          have hma' : ![x₀, m] ≤ ![x₀, a'] := fun i ↦ by
            fin_cases i
            · simp
            · change m ≤ a'
              exact Fin.le_iff_val_le_val.mpr (by omega)
          have hfa' : a' ≤ f ![x₀, a'] 1 := Fin.le_iff_val_le_val.mpr (by
            have h1 : m.val < (f ![x₀, m] 1).val := hgt
            have h2 : (f ![x₀, m] 1).val ≤ (f ![x₀, a'] 1).val := hf hma' 1
            omega)
          have hpow' : b.val - a'.val < 2 ^ fuel := by
            rw [Nat.pow_succ] at hpow
            have hm_val : m.val = (a.val + b.val) / 2 := rfl
            omega
          obtain ⟨hy1, hy2, hy3⟩ := ih a' b ha'b hfa' hfb hpow'
          exact ⟨(Fin.le_iff_val_le_val.mpr (by
            have : a.val ≤ m.val := ham; omega)).trans hy1, hy2, hy3⟩
        · rw [dite_eq_right hgt]
          dsimp only [QueryDecisionTree.eval]
          exact ⟨ham, hmb, le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)⟩

/-- 2D Tarski decision tree on `[u, d] ⊆ GridLattice n 2` (`u ≤ d`, `u ≤ f u`, `f d ≤ d`,
`(d 0).val - (u 0).val < 2 ^ xFuel`, `(d 1).val - (u 1).val < 2 ^ yFuel`), finding a 2D fixed
point in `(xFuel + 1) * (yFuel + 1)` queries. -/
def tarski2DBoxTree {n : ℕ} (yFuel : ℕ) :
    ℕ → (u d : GridLattice n 2) →
      QueryDecisionTree (GridLattice n 2) (GridLattice n 2) (GridLattice n 2)
  | 0, u, d =>
    (slice1DTree2 (u 0) yFuel (u 1) (d 1)).bind fun y ↦ .leaf ![u 0, y]
  | xFuel + 1, u, d =>
    if hle : d 0 ≤ u 0 then
      (slice1DTree2 (u 0) yFuel (u 1) (d 1)).bind fun y ↦ .leaf ![u 0, y]
    else
      let xM : Fin n := ⟨((u 0).val + (d 0).val) / 2, by
        have := (u 0).isLt; have := (d 0).isLt; omega⟩
      (slice1DTree2 xM yFuel (u 1) (d 1)).bind fun y ↦
        .node ![xM, y] fun ans ↦
          if hlt : ans 0 < xM then
            let d' : GridLattice n 2 := ![⟨xM.val - 1, by have := xM.isLt; omega⟩, y]
            tarski2DBoxTree yFuel xFuel u d'
          else if hgt : xM < ans 0 then
            let u' : GridLattice n 2 := ![⟨xM.val + 1, by have := (d 0).isLt; omega⟩, y]
            tarski2DBoxTree yFuel xFuel u' d
          else
            .leaf ![xM, y]

theorem tarski2DBoxTree_depthLe {n : ℕ} (yFuel xFuel : ℕ) (u d : GridLattice n 2) :
    (tarski2DBoxTree yFuel xFuel u d).depthLe ((xFuel + 1) * (yFuel + 1)) := by
  induction xFuel generalizing u d with
  | zero =>
    simp only [tarski2DBoxTree, Nat.zero_add, one_mul]
    exact QueryDecisionTree.depthLe_bind
      (slice1DTree2_depthLe (u 0) yFuel (u 1) (d 1))
      (fun _ ↦ trivial)
  | succ xFuel ih =>
    simp only [tarski2DBoxTree]
    split_ifs with hle
    · refine QueryDecisionTree.depthLe_mono (D₁ := yFuel + 0)
        (QueryDecisionTree.depthLe_bind (D₂ := 0)
          (slice1DTree2_depthLe (u 0) yFuel (u 1) (d 1))
          (fun _ ↦ trivial)) ?_
      nlinarith
    · rw [show (xFuel + 1 + 1) * (yFuel + 1) = yFuel + ((xFuel + 1) * (yFuel + 1) + 1) by ring]
      refine QueryDecisionTree.depthLe_bind (slice1DTree2_depthLe _ yFuel (u 1) (d 1)) fun y ↦ ?_
      intro ans
      dsimp only
      split_ifs
      · exact ih u _
      · exact ih _ d
      · exact QueryDecisionTree.depthLe_mono trivial (Nat.zero_le _)

theorem tarski2DBoxTree_spec {n : ℕ} (yFuel : ℕ)
    {f : GridLattice n 2 → GridLattice n 2} (hf : Monotone f) :
    ∀ (xFuel : ℕ) (u d : GridLattice n 2),
      u ≤ d →
      u ≤ f u →
      f d ≤ d →
      (d 0).val - (u 0).val < 2 ^ xFuel →
      (d 1).val - (u 1).val < 2 ^ yFuel →
      let p := (tarski2DBoxTree yFuel xFuel u d).eval f
      u ≤ p ∧ p ≤ d ∧ IsTarskiFixedPoint f p := by
  intro xFuel
  induction xFuel with
  | zero =>
    intro u d hud hfu hfd hxpow hypow
    have hx_eq : u 0 = d 0 := Fin.ext (by
      simp at hxpow; have : (u 0).val ≤ (d 0).val := hud 0; omega)
    dsimp only
    simp only [tarski2DBoxTree, QueryDecisionTree.eval_bind, QueryDecisionTree.eval]
    have hu_eq : ![u 0, u 1] = u := by ext1 i; fin_cases i <;> rfl
    have hd_eq : ![u 0, d 1] = d := by ext1 i; fin_cases i <;> simp [hx_eq]
    have h1d := slice1DTree2_spec (u 0) hf yFuel (u 1) (d 1) (hud 1)
      (by rw [hu_eq]; exact hfu 1) (by rw [hd_eq]; exact hfd 1) hypow
    set y := (slice1DTree2 (u 0) yFuel (u 1) (d 1)).eval f
    have hup : u ≤ ![u 0, y] := fun i ↦ by fin_cases i <;> simp [h1d.1]
    have hpd : ![u 0, y] ≤ d := fun i ↦ by fin_cases i <;> simp [← hx_eq, h1d.2.1]
    refine ⟨hup, hpd, ?_⟩
    rw [isTarskiFixedPoint_iff]
    ext1 i
    fin_cases i
    · have h1 := (hfu 0).trans (hf hup 0)
      have h2 := (hf hpd 0).trans (hfd 0)
      simpa using le_antisymm (hx_eq ▸ h2) h1
    · simpa using h1d.2.2
  | succ xFuel ih =>
    intro u d hud hfu hfd hxpow hypow
    dsimp only
    rw [tarski2DBoxTree]
    by_cases hdu : d 0 ≤ u 0
    · rw [dite_eq_left hdu, QueryDecisionTree.eval_bind]
      dsimp only [QueryDecisionTree.eval]
      have hx_eq : u 0 = d 0 := le_antisymm (hud 0) hdu
      have hu_eq : ![u 0, u 1] = u := by ext1 i; fin_cases i <;> rfl
      have hd_eq : ![u 0, d 1] = d := by ext1 i; fin_cases i <;> simp [hx_eq]
      have h1d := slice1DTree2_spec (u 0) hf yFuel (u 1) (d 1) (hud 1)
        (by rw [hu_eq]; exact hfu 1) (by rw [hd_eq]; exact hfd 1) hypow
      set y := (slice1DTree2 (u 0) yFuel (u 1) (d 1)).eval f
      have hup : u ≤ ![u 0, y] := fun i ↦ by fin_cases i <;> simp [h1d.1]
      have hpd : ![u 0, y] ≤ d := fun i ↦ by fin_cases i <;> simp [← hx_eq, h1d.2.1]
      refine ⟨hup, hpd, ?_⟩
      rw [isTarskiFixedPoint_iff]
      ext1 i
      fin_cases i
      · have h1 := (hfu 0).trans (hf hup 0)
        have h2 := (hf hpd 0).trans (hfd 0)
        simpa using le_antisymm (hx_eq ▸ h2) h1
      · simpa using h1d.2.2
    · rw [dite_eq_right hdu, QueryDecisionTree.eval_bind]
      dsimp only [QueryDecisionTree.eval]
      have hlt0 : (u 0).val < (d 0).val := lt_of_le_of_ne (hud 0) (fun h ↦ hdu (Fin.ext h).ge)
      set xM : Fin n := ⟨((u 0).val + (d 0).val) / 2, by
        have := (u 0).isLt; have := (d 0).isLt; omega⟩
      have hxM_val : xM.val = ((u 0).val + (d 0).val) / 2 := rfl
      have huxM : u 0 ≤ xM := Fin.le_iff_val_le_val.mpr (by omega)
      have hxMd : xM ≤ d 0 := Fin.le_iff_val_le_val.mpr (by omega)
      have hu_le_slice : u ≤ ![xM, u 1] := fun i ↦ by fin_cases i <;> simp [huxM]
      have hslice_le_d : ![xM, d 1] ≤ d := fun i ↦ by fin_cases i <;> simp [hxMd]
      have h1d := slice1DTree2_spec xM hf yFuel (u 1) (d 1) (hud 1)
        ((hfu 1).trans (hf hu_le_slice 1))
        ((hf hslice_le_d 1).trans (hfd 1)) hypow
      set y := (slice1DTree2 xM yFuel (u 1) (d 1)).eval f
      have hu_my : u ≤ ![xM, y] := fun i ↦ by fin_cases i <;> simp [huxM, h1d.1]
      have hmy_d : ![xM, y] ≤ d := fun i ↦ by fin_cases i <;> simp [hxMd, h1d.2.1]
      by_cases hlt : f ![xM, y] 0 < xM
      · rw [dite_eq_left hlt]
        have hfxM_ge : u 0 ≤ f ![xM, y] 0 := (hfu 0).trans (hf hu_my 0)
        have hgt_u0 : (u 0).val < xM.val := lt_of_le_of_lt hfxM_ge hlt
        set d' : GridLattice n 2 := ![⟨xM.val - 1, by have := xM.isLt; omega⟩, y]
        have hd'0 : (d' 0).val = xM.val - 1 := rfl
        have hd'1 : d' 1 = y := rfl
        have hud' : u ≤ d' := fun i ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue]
            exact Fin.le_iff_val_le_val.mpr (by omega)
          · simpa [d'] using h1d.1
        have hd'_my : d' ≤ ![xM, y] := fun i ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
            exact Fin.le_iff_val_le_val.mpr (by omega)
          · simp [d']
        have hfd' : f d' ≤ d' := fun i ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue]
            exact Fin.le_iff_val_le_val.mpr (by
              have h1 : (f d' 0).val ≤ (f ![xM, y] 0).val := hf hd'_my 0
              have h2 : (f ![xM, y] 0).val < xM.val := hlt
              omega)
          · have h1 := hf hd'_my 1
            rw [h1d.2.2] at h1
            simpa [d'] using h1
        have hxpow' : (d' 0).val - (u 0).val < 2 ^ xFuel := by
          rw [Nat.pow_succ] at hxpow; omega
        have hypow' : (d' 1).val - (u 1).val < 2 ^ yFuel := by
          have : y.val ≤ (d 1).val := h1d.2.1
          rw [hd'1]; omega
        obtain ⟨hp1, hp2, hp3⟩ := ih u d' hud' hfu hfd' hxpow' hypow'
        exact ⟨hp1, hp2.trans (hd'_my.trans hmy_d), hp3⟩
      · rw [dite_eq_right hlt]
        by_cases hgt : xM < f ![xM, y] 0
        · rw [dite_eq_left hgt]
          have hfxM_le : f ![xM, y] 0 ≤ d 0 := (hf hmy_d 0).trans (hfd 0)
          have hlt_d0 : xM.val < (d 0).val := lt_of_lt_of_le hgt hfxM_le
          set u' : GridLattice n 2 := ![⟨xM.val + 1, by have := (d 0).isLt; omega⟩, y]
          have hu'0 : (u' 0).val = xM.val + 1 := rfl
          have hu'1 : u' 1 = y := rfl
          have hu'd : u' ≤ d := fun i ↦ by
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue]
              exact Fin.le_iff_val_le_val.mpr (by omega)
            · simpa [u'] using h1d.2.1
          have hmy_u' : ![xM, y] ≤ u' := fun i ↦ by
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
              exact Fin.le_iff_val_le_val.mpr (by omega)
            · simp [u']
          have hfu' : u' ≤ f u' := fun i ↦ by
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue]
              exact Fin.le_iff_val_le_val.mpr (by
                have h1 : xM.val < (f ![xM, y] 0).val := hgt
                have h2 : (f ![xM, y] 0).val ≤ (f u' 0).val := hf hmy_u' 0
                omega)
            · have h1 := hf hmy_u' 1
              rw [h1d.2.2] at h1
              simpa [u'] using h1
          have hxpow' : (d 0).val - (u' 0).val < 2 ^ xFuel := by
            rw [Nat.pow_succ] at hxpow; omega
          have hypow' : (d 1).val - (u' 1).val < 2 ^ yFuel := by
            have : (u 1).val ≤ y.val := h1d.1
            rw [hu'1]; omega
          obtain ⟨hp1, hp2, hp3⟩ := ih u' d hu'd hfu' hfd hxpow' hypow'
          exact ⟨(hu_my.trans hmy_u').trans hp1, hp2, hp3⟩
        · rw [dite_eq_right hgt]
          dsimp only [QueryDecisionTree.eval]
          refine ⟨hu_my, hmy_d, ?_⟩
          rw [isTarskiFixedPoint_iff]
          ext1 i
          fin_cases i
          · change f ![xM, y] 0 = xM
            exact le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          · simpa using h1d.2.2

/-- **2D Tarski `O((log n)^2)` quantum query upper bound** (`main.tex:74`, via Dang, Qi, and Ye
2011): for all `n ≥ 2`, `tarskiQuantumQueryComplexity n 2 ≤ (Nat.log 2 n + 2) ^ 2`. -/
theorem tarski_2d_quantum_query_upper_bound_nat {n : ℕ} (hn : 2 ≤ n) :
    tarskiQuantumQueryComplexity n 2 ≤ (Nat.log 2 n + 2) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (GridLattice n 2) := ⟨fun _ ↦ ⟨0, hn1⟩⟩
  let fuel := Nat.log 2 n + 1
  let u₀ : GridLattice n 2 := fun _ ↦ ⟨0, hn1⟩
  let d₀ : GridLattice n 2 := fun _ ↦ ⟨n - 1, by omega⟩
  have hpow : n - 1 < 2 ^ fuel :=
    (Nat.sub_lt hn1 zero_lt_one).trans (Nat.lt_pow_succ_log_self one_lt_two n)
  let tree := tarski2DBoxTree fuel fuel u₀ d₀
  have hdep : tree.depthLe ((Nat.log 2 n + 2) ^ 2) := by
    rw [sq]
    exact tarski2DBoxTree_depthLe fuel fuel u₀ d₀
  refine quantumQueryComplexityRel_le_of_decisionTree tree hdep (fun f ↦ ?_)
    (ε := (1 / 3 : ℝ)) (by norm_num)
  exact (tarski2DBoxTree_spec fuel f.2 fuel u₀ d₀
    (fun _ ↦ Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    (fun i ↦ Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    (fun i ↦ Fin.le_iff_val_le_val.mpr (by have := (f.1 d₀ i).isLt; dsimp only [d₀]; omega))
    (by simpa [u₀, d₀] using hpow) (by simpa [u₀, d₀] using hpow)).2.2


end Papers.arxiv_2604_08223
