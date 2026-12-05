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

public import Papers.arxiv_2609_07380.MultiCopyWirings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `n`-Box Causal Local Wirings (`PartyCausalWiring`, `CausalMultiWiring`)

General `n`-copy adaptive causal local wirings (`Section 2.2`, `Section 5`, and `Appendix D`) in
Bora Ulu, Mirjam Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of
Genuine Multipartite Nonlocality* (`arXiv:2609.07380v1`):

1. **Single-party and `K`-partite `n`-box causal wirings (`PartyCausalWiring`,
   `CausalMultiWiring`)**: Local box query permutations `order : Equiv.Perm (Fin n)` with
   adaptive step inputs `stepInput` and final outcomes `finalOutput`.
2. **Closure properties**: Multilinearity (`CausalMultiWiring.apply_linear`), preservation of
   non-signalling (`CausalMultiWiring.isNonSignalling`), valid behaviours
   (`CausalMultiWiring.isBehaviour`), and local distributions (`CausalMultiWiring.isLocal`), plus
   `1`-copy preservation of biseparability (`isBiseparableNS_of_singleCopyCausalWiring`).
3. **Embeddings of standard wirings**: `OrderedWiring.toCausalMultiWiring`,
   `parallelMultiCausalWiring`, `multiCopyAndCausalWiring`, and `tripartiteXorCausalWiring`.

## Main declarations

- `Papers.arxiv_2609_07380.PartyCausalWiring`,
  `Papers.arxiv_2609_07380.CausalMultiWiring`,
  `Papers.arxiv_2609_07380.CausalMultiWiring.apply`,
  `Papers.arxiv_2609_07380.CausalMultiWiring.isNonSignalling`,
  `Papers.arxiv_2609_07380.CausalMultiWiring.isBehaviour`,
  `Papers.arxiv_2609_07380.CausalMultiWiring.isLocal`.
- `Papers.arxiv_2609_07380.OrderedWiring.toCausalMultiWiring`,
  `Papers.arxiv_2609_07380.parallelMultiCausalWiring`,
  `Papers.arxiv_2609_07380.multiCopyAndCausalWiring`,
  `Papers.arxiv_2609_07380.tripartiteXorCausalWiring`,
  `Papers.arxiv_2609_07380.isBiseparableNS_of_singleCopyCausalWiring`.

## Source correspondence

- `paper__.tex`, Section 2.2 (lines 176–189), Section 5 (lines
  384–395), and Appendix D (lines 744–812).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07380

private lemma sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (g : α → ℝ) :
    (∑ b : β, ∑ a : α, if f a = b then g a else 0) = ∑ a : α, g a := by
  rw [Finset.sum_comm]; simp

private def finOneEquiv (α : Type*) : (Fin 1 → α) ≃ α :=
  ⟨fun f ↦ f 0, fun x _ ↦ x, fun f ↦ funext fun s ↦ by fin_cases s; rfl, fun _ ↦ rfl⟩

private def finTwoEquiv (α : Type*) : α × α ≃ (Fin 2 → α) :=
  ⟨fun p ↦ ![p.1, p.2], fun a ↦ (a 0, a 1), fun ⟨_, _⟩ ↦ rfl,
    fun a ↦ funext fun s ↦ by fin_cases s <;> rfl⟩

private lemma univ_sum_eq_single {α : Type*} [Fintype α] (a : α) (g : α → ℝ)
    (hz : ∀ x, x ≠ a → g x = 0) : (∑ x : α, g x) = g a :=
  Finset.sum_eq_single a (fun x _ hx ↦ hz x hx) (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma univ_sum_ite_eq {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    {P : α → Prop} [DecidablePred P] (ha : P a) (hz : ∀ x, P x → x = a) :
    (∑ x : α, if P x then f x else 0) = f a := by
  rw [univ_sum_eq_single a _ fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hz x h) hx,
    ite_eq_left_iff.mpr fun h ↦ absurd ha h]

private lemma ite_iff_ite_val {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x : ℝ) :
    (if P then x else 0) = (if Q then x else 0) := by
  by_cases hP : P <;> simp [hP, h.mp, mt h.mpr]

private lemma ite_and_mul {P Q : Prop} [Decidable P] [Decidable Q] (x y : ℝ) :
    (if P ∧ Q then x * y else 0) = (if P then x else 0) * (if Q then y else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-! ### 1. General `n`-copy causal local wirings (`PartyCausalWiring`, `CausalMultiWiring`) -/

section CausalMultiWiring

/-- Single-party deterministic `n`-box causal wiring: queries the `n` boxes in order
`order : Equiv.Perm (Fin n)` with adaptive inputs `stepInput` and final outcome `finalOutput`. -/
structure PartyCausalWiring (n : ℕ) (X A XOut AOut : Type*) where
  /-- Permutation assigning to each query step `t : Fin n` the box index `order t`. -/
  order : Equiv.Perm (Fin n)
  /-- Input supplied to box `order t` from `xOut` and outcomes of earlier steps `Fin t`. -/
  stepInput : ∀ t : Fin n, XOut → (Fin t → A) → X
  /-- Final outcome computed from `xOut` and all box outcomes indexed by box `Fin n`. -/
  finalOutput : XOut → (Fin n → A) → AOut

/-- Input supplied to box `s : Fin n` at a single party under `PartyCausalWiring`. -/
def PartyCausalWiring.boxInput {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (xOut : XOut) (a : Fin n → A) (s : Fin n) : X :=
  w.stepInput (w.order.symm s) xOut
    (fun u : Fin (w.order.symm s) ↦ a (w.order ⟨u.1, Nat.lt_trans u.2 (w.order.symm s).2⟩))

/-- Definitional unfolding of `PartyCausalWiring.boxInput`. -/
theorem PartyCausalWiring.boxInput_def {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (xOut : XOut) (a : Fin n → A) (s : Fin n) :
    w.boxInput xOut a s = w.stepInput (w.order.symm s) xOut
      (fun u : Fin (w.order.symm s) ↦ a (w.order ⟨u.1, Nat.lt_trans u.2 (w.order.symm s).2⟩)) :=
  by rfl

private lemma PartyCausalWiring.boxInput_order_eq {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (xOut : XOut) {a a' : Fin n → A}
    (t : Fin n) (h : ∀ u : Fin n, u.1 < t.1 → a (w.order u) = a' (w.order u)) :
    w.boxInput xOut a (w.order t) = w.boxInput xOut a' (w.order t) := by
  simp only [PartyCausalWiring.boxInput]
  congr 2; funext u; exact h _ (by simpa [Equiv.symm_apply_apply] using u.2)

private lemma PartyCausalWiring.boxInput_apply_order {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (xOut : XOut) (a : Fin n → A) (t : Fin n) :
    w.boxInput xOut a (w.order t) =
      w.stepInput t xOut (fun u : Fin t ↦ a (w.order ⟨u.1, Nat.lt_trans u.2 t.2⟩)) := by
  dsimp only [PartyCausalWiring.boxInput]
  exact (by rintro t' rfl; rfl : ∀ t' : Fin n, t' = t →
    w.stepInput t' xOut (fun u : Fin t' ↦ a (w.order ⟨u.1, Nat.lt_trans u.2 t'.2⟩)) =
    w.stepInput t xOut (fun u : Fin t ↦ a (w.order ⟨u.1, Nat.lt_trans u.2 t.2⟩)))
    _ (w.order.symm_apply_apply t)

private def stepOutcomeRec {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (f : Fin n → X → A) (xOut : XOut) :
    (t : ℕ) → t < n → A
  | t, ht => f (w.order ⟨t, ht⟩) (w.stepInput ⟨t, ht⟩ xOut
      (fun u : Fin t ↦ stepOutcomeRec w f xOut u.1 (Nat.lt_trans u.2 ht)))

/-- Single-party deterministic outcome induced by `PartyCausalWiring` when box `s` responds
via `f s`. -/
def PartyCausalWiring.detResponse {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (f : Fin n → X → A) (xOut : XOut) : AOut :=
  w.finalOutput xOut (fun s ↦ stepOutcomeRec w f xOut (w.order.symm s).1 (w.order.symm s).2)

/-- `K`-partite deterministic `n`-box causal wiring. -/
structure CausalMultiWiring {K : ℕ} (n : ℕ) (X A XOut AOut : Fin K → Type*) where
  /-- Local `n`-box causal wiring performed by party `i`. -/
  party : ∀ i : Fin K, PartyCausalWiring n (X i) (A i) (XOut i) (AOut i)

/-- Joint input supplied to box `s : Fin n` given external input `xOut` and box outcomes `a`. -/
def CausalMultiWiring.boxInput {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    (W : CausalMultiWiring n X A XOut AOut) (xOut : ∀ i, XOut i)
    (a : Fin n → ∀ i, A i) (s : Fin n) : ∀ i, X i :=
  fun i ↦ (W.party i).boxInput (xOut i) (fun r ↦ a r i) s

@[simp] theorem CausalMultiWiring.boxInput_apply {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    (W : CausalMultiWiring n X A XOut AOut) (xOut : ∀ i, XOut i)
    (a : Fin n → ∀ i, A i) (s : Fin n) (i : Fin K) :
    W.boxInput xOut a s i = (W.party i).boxInput (xOut i) (fun r ↦ a r i) s := by rfl

/-- Final joint output produced by `W` given external input `xOut` and box outcomes `a`. -/
def CausalMultiWiring.finalOutput {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    (W : CausalMultiWiring n X A XOut AOut) (xOut : ∀ i, XOut i)
    (a : Fin n → ∀ i, A i) : ∀ i, AOut i :=
  fun i ↦ (W.party i).finalOutput (xOut i) (fun r ↦ a r i)

@[simp] theorem CausalMultiWiring.finalOutput_apply {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    (W : CausalMultiWiring n X A XOut AOut) (xOut : ∀ i, XOut i)
    (a : Fin n → ∀ i, A i) (i : Fin K) :
    W.finalOutput xOut a i = (W.party i).finalOutput (xOut i) (fun r ↦ a r i) := by rfl

/-- Application of an `n`-box causal local wiring `W` to a tuple of `n` behaviours `P`. -/
def CausalMultiWiring.apply {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (AOut i)]
    (W : CausalMultiWiring n X A XOut AOut) (P : Fin n → Behaviour X A) :
    Behaviour XOut AOut :=
  fun aOut xOut ↦ ∑ a : Fin n → ∀ i, A i,
    if aOut = W.finalOutput xOut a then ∏ s : Fin n, P s (a s) (W.boxInput xOut a s) else 0

/-- Definitional unfolding of `CausalMultiWiring.apply`. -/
theorem CausalMultiWiring.apply_def {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (AOut i)]
    (W : CausalMultiWiring n X A XOut AOut) (P : Fin n → Behaviour X A)
    (aOut : ∀ i, AOut i) (xOut : ∀ i, XOut i) :
    W.apply P aOut xOut = ∑ a : Fin n → ∀ i, A i,
      if aOut = W.finalOutput xOut a then ∏ s : Fin n, P s (a s) (W.boxInput xOut a s) else 0 :=
  by rfl

private lemma CausalMultiWiring.apply_linear_dep {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (AOut i)] (W : CausalMultiWiring n X A XOut AOut)
    (r : Fin n → ℕ) (q : ∀ s, Fin (r s) → ℝ) (Q : ∀ s, Fin (r s) → Behaviour X A) :
    W.apply (fun s a x ↦ ∑ l : Fin (r s), q s l * Q s l a x) =
      fun aOut xOut ↦ ∑ ls : ∀ s : Fin n, Fin (r s),
        (∏ s : Fin n, q s (ls s)) * W.apply (fun s ↦ Q s (ls s)) aOut xOut := by
  ext aOut xOut; simp only [CausalMultiWiring.apply_def]
  have hexp : ∀ a : Fin n → ∀ i, A i,
      (if aOut = W.finalOutput xOut a then
        ∏ s : Fin n, ∑ l : Fin (r s), q s l * Q s l (a s) (W.boxInput xOut a s) else 0) =
      ∑ ls : ∀ s : Fin n, Fin (r s), if aOut = W.finalOutput xOut a then
        (∏ s : Fin n, q s (ls s)) * (∏ s : Fin n, Q s (ls s) (a s) (W.boxInput xOut a s))
      else 0 := fun a ↦ by
    by_cases ha : aOut = W.finalOutput xOut a
    · simp only [ha, ↓reduceIte, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
    · simp [ha]
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ls _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

/-- Multilinearity of `CausalMultiWiring.apply` under finite linear combinations in all slots. -/
theorem CausalMultiWiring.apply_linear {K n r : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (AOut i)] (W : CausalMultiWiring n X A XOut AOut)
    (q : Fin n → Fin r → ℝ) (Q : Fin n → Fin r → Behaviour X A) :
    W.apply (fun s a x ↦ ∑ l : Fin r, q s l * Q s l a x) =
      fun aOut xOut ↦ ∑ ls : Fin n → Fin r,
        (∏ s : Fin n, q s (ls s)) * W.apply (fun s ↦ Q s (ls s)) aOut xOut :=
  W.apply_linear_dep (fun _ ↦ r) q Q

private lemma forall_notMem_insert_update_iff {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (U : Finset ι) {j : ι} (hj : j ∉ U) (a a₀ : ∀ i, A i) (b : A j) :
    ((∀ i ∉ insert j U, a i = a₀ i) ∧ a j = b) ↔
      (∀ i ∉ U, a i = Function.update a₀ j b i) := by
  refine ⟨fun ⟨h, hjb⟩ i hiU ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · by_cases hij : i = j
    · subst hij; simp [Function.update, hjb]
    · simp only [Function.update, dite_eq_right (fun h' ↦ absurd h' hij)]
      exact h i fun hm ↦ (Finset.mem_insert.mp hm).elim hij hiU
  · have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
    simpa [Function.update, hij] using h i fun hU ↦ hi (Finset.mem_insert_of_mem hU)
  · simpa [Function.update] using h j hj

private lemma marginalSum_insert_eq' {ι : Type*} [Fintype ι] [DecidableEq ι] {X A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (U : Finset ι) {j : ι} (hj : j ∉ U)
    (a₀ : ∀ i, A i) (P : Behaviour X A) (y : ∀ i, X i) :
    marginalSum (insert j U) a₀ P y = ∑ b : A j, marginalSum U (Function.update a₀ j b) P y := by
  simp only [marginalSum_def]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : ∀ i ∉ insert j U, a i = a₀ i
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    exact (univ_sum_ite_eq (a j) (fun _ ↦ P a y)
      (P := fun b ↦ ∀ i ∉ U, a i = Function.update a₀ j b i)
      ((forall_notMem_insert_update_iff U hj a a₀ (a j)).mp ⟨h, rfl⟩)
      fun b hb ↦ ((forall_notMem_insert_update_iff U hj a a₀ b).mpr hb).2.symm).symm
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
    exact ite_eq_right_iff.mpr fun hb ↦
      absurd ((forall_notMem_insert_update_iff U hj a a₀ b).mpr hb).1 h

private lemma genCausal_joint_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X A XOut AOut : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (party : ∀ i, PartyCausalWiring n (X i) (A i) (XOut i) (AOut i))
    {P : Fin n → Behaviour X A} (hP : ∀ s, IsNonSignalling (P s)) (U : Finset ι)
    (a₀ : Fin n → ∀ i, A i) (xOut : ∀ i, XOut i) :
    (∑ a : Fin n → ∀ i, A i, if (∀ s : Fin n, ∀ i ∉ U, a s i = a₀ s i) then
      ∏ s : Fin n, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s)
    else 0) = ∏ s : Fin n, marginalSum U (a₀ s) (P s)
      (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a₀ r i) s) := by
  classical
  induction U using Finset.induction_on generalizing a₀ with
  | empty =>
    rw [univ_sum_ite_eq a₀
      (fun a ↦ ∏ s : Fin n, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s))
      (P := fun a ↦ ∀ s : Fin n, ∀ i ∉ (∅ : Finset ι), a s i = a₀ s i)
      (fun _ _ _ ↦ rfl)
      fun _ h ↦ funext fun s ↦ funext fun i ↦ h s i (Finset.notMem_empty i)]
    refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [marginalSum_def]
    exact (univ_sum_ite_eq (a₀ s)
      (fun b ↦ P s b (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a₀ r i) s))
      (P := fun b ↦ ∀ i ∉ (∅ : Finset ι), b i = a₀ s i)
      (fun _ _ ↦ rfl)
      fun _ h ↦ funext fun i ↦ h i (Finset.notMem_empty i)).symm
  | @insert j U hj ih =>
    let boxIn (a : Fin n → ∀ i, A i) (s : Fin n) (i : ι) :=
      (party i).boxInput (xOut i) (fun r ↦ a r i) s
    have hsplit : ∀ a : Fin n → ∀ i, A i,
        (if ∀ s, ∀ i ∉ insert j U, a s i = a₀ s i then ∏ s, P s (a s) (boxIn a s) else 0) =
        ∑ b : Fin n → A j, if ∀ s, ∀ i ∉ U, a s i = Function.update (a₀ s) j (b s) i then
          ∏ s, P s (a s) (boxIn a s) else 0 := fun a ↦ by
      by_cases h : ∀ s, ∀ i ∉ insert j U, a s i = a₀ s i
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        exact (univ_sum_ite_eq (fun s ↦ a s j) (fun _ ↦ ∏ s, P s (a s) (boxIn a s))
          (P := fun b : Fin n → A j ↦ ∀ s, ∀ i ∉ U, a s i = Function.update (a₀ s) j (b s) i)
          (fun s i hiU ↦ ((forall_notMem_insert_update_iff U hj (a s) (a₀ s) (a s j)).mp
            ⟨h s, rfl⟩) i hiU)
          fun b hb ↦ funext fun s ↦
            ((forall_notMem_insert_update_iff U hj (a s) (a₀ s) (b s)).mpr (hb s)).2.symm).symm
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
        refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
        exact ite_eq_right_iff.mpr fun hb ↦
          absurd (fun s i hi ↦ ((forall_notMem_insert_update_iff U hj (a s) (a₀ s) (b s)).mpr
            (hb s)).1 i hi) h
    have hsum_split : (∑ a : Fin n → ∀ i, A i,
        if ∀ s, ∀ i ∉ insert j U, a s i = a₀ s i then ∏ s, P s (a s) (boxIn a s) else 0) =
        ∑ b : Fin n → A j, ∏ s : Fin n, marginalSum U (Function.update (a₀ s) j (b s)) (P s)
          (boxIn (fun r ↦ Function.update (a₀ r) j (b r)) s) := by
      rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ ih (fun s ↦ Function.update (a₀ s) j (b s))
    rw [hsum_split]
    let σ := (party j).order
    let ePerm : (Fin n → A j) ≃ (Fin n → A j) :=
      ⟨fun c s ↦ c (σ.symm s), fun b t ↦ b (σ t),
        fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
    rw [← Equiv.sum_comp ePerm]
    let upd (c : Fin n → A j) (s : Fin n) := Function.update (a₀ s) j (c (σ.symm s))
    let F (c : Fin n → A j) (t : Fin n) :=
      marginalSum U (upd c (σ t)) (P (σ t)) (boxIn (upd c) (σ t))
    let G (t : Fin n) := marginalSum (insert j U) (a₀ (σ t)) (P (σ t)) (boxIn a₀ (σ t))
    simp_rw [show ∀ c, (∏ s, marginalSum U (Function.update (a₀ s) j (ePerm c s)) (P s)
        (boxIn (fun s' ↦ Function.update (a₀ s') j (ePerm c s')) s)) = ∏ t, F c t from
      fun c ↦ by rw [← Equiv.prod_comp σ]; rfl]
    let pref (k : ℕ) (cH : Fin k → A j) (t : Fin n) : A j :=
      if ht : t.1 < k then cH ⟨t.1, ht⟩ else a₀ (σ t) j
    have hstep : ∀ (k : ℕ) (hk : k ≤ n),
        (∑ cH : Fin k → A j, ∏ t : Fin n, if t.1 < k then F (pref k cH) t else G t) =
        ∏ t : Fin n, G t := by
      intro k hk; induction k with
      | zero => simp
      | succ k ihk =>
        let tk : Fin n := ⟨k, hk⟩
        let eExt : (Fin k → A j) × A j ≃ (Fin (k + 1) → A j) :=
          ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last k)),
            fun ⟨_, _⟩ ↦ by simp, Fin.snoc_init_self⟩
        rw [← Equiv.sum_comp eExt, Fintype.sum_prod_type]
        have hpref_lt : ∀ cH ck (u : Fin n), u.1 < k →
            pref (k + 1) (eExt (cH, ck)) u = pref k cH u := fun cH ck u hu ↦ by
          simp only [pref, eExt, Equiv.coe_fn_mk, hu, Nat.lt_succ_of_lt hu, ↓reduceDIte]
          exact Fin.snoc_castSucc (α := fun _ ↦ A j) ck cH ⟨u.1, hu⟩
        have hbox_le : ∀ cH ck (t : Fin n), t.1 ≤ k →
            boxIn (upd (pref (k + 1) (eExt (cH, ck)))) (σ t) =
            boxIn (upd (pref k cH)) (σ t) := fun cH ck t htle ↦ by
          ext i; by_cases hij : i = j
          · subst hij; refine (party i).boxInput_order_eq (xOut i) t fun u hu ↦ ?_
            simp only [upd, Function.update_self, show (party i).order = σ from rfl,
              Equiv.symm_apply_apply]
            exact hpref_lt cH ck u (lt_of_lt_of_le hu htle)
          · simp [boxIn, upd, hij]
        have hsplitProd : ∀ cH ck,
            (∏ t : Fin n, if t.1 < k + 1 then F (pref (k + 1) (eExt (cH, ck))) t else G t) =
            F (pref (k + 1) (eExt (cH, ck))) tk *
              ∏ t ∈ Finset.univ.erase tk, if t.1 < k then F (pref k cH) t else G t := by
          intro cH ck; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ tk)]; congr 1
          · simp [tk]
          · refine Finset.prod_congr rfl fun t ht ↦ ?_
            have hne : t.1 ≠ k := fun heq ↦ Finset.ne_of_mem_erase ht (Fin.ext heq)
            by_cases hlt : t.1 < k
            · have harg : upd (pref (k + 1) (eExt (cH, ck))) (σ t) = upd (pref k cH) (σ t) := by
                ext i; by_cases hij : i = j
                · subst hij; simp only [upd, Function.update_self, Equiv.symm_apply_apply]
                  exact hpref_lt cH ck t hlt
                · simp [upd, hij]
              simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte, F, hbox_le cH ck t hlt.le, harg]
            · simp [hlt, show ¬ t.1 < k + 1 by omega]
        have hsum_ck : ∀ cH : Fin k → A j,
            (∑ ck : A j, F (pref (k + 1) (eExt (cH, ck))) tk) = G tk := fun cH ↦ by
          have hterm : ∀ ck : A j, F (pref (k + 1) (eExt (cH, ck))) tk =
              marginalSum U (Function.update (a₀ (σ tk)) j ck) (P (σ tk))
                (boxIn (upd (pref k cH)) (σ tk)) := fun ck ↦ by
            have harg : upd (pref (k + 1) (eExt (cH, ck))) (σ tk) =
                Function.update (a₀ (σ tk)) j ck := by
              simp only [upd, Equiv.symm_apply_apply, pref, eExt, Equiv.coe_fn_mk, tk,
                Nat.lt_succ_self k, ↓reduceDIte]
              congr 1; exact Fin.snoc_last (α := fun _ ↦ A j) ck cH
            simp only [F, harg, hbox_le cH ck tk le_rfl]
          simp_rw [hterm]; rw [← marginalSum_insert_eq' U hj]
          refine (hP (σ tk)).marginal_eq (insert j U) (a₀ (σ tk)) fun i hi ↦ ?_
          have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_insert_self j U)
          simp only [boxIn, show (fun r ↦ upd (pref k cH) r i) = (fun r ↦ a₀ r i) from
            funext fun r ↦ by simp [upd, hij]]
        have hcollapse : ∀ cH : Fin k → A j,
            (∑ ck : A j, ∏ t : Fin n,
              if t.1 < k + 1 then F (pref (k + 1) (eExt (cH, ck))) t else G t) =
            ∏ t : Fin n, if t.1 < k then F (pref k cH) t else G t := fun cH ↦ by
          simp_rw [hsplitProd cH, ← Finset.sum_mul, hsum_ck cH]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun t : Fin n ↦ if t.1 < k then F (pref k cH) t else G t) (Finset.mem_univ tk)]
          simp [tk]
        rw [Finset.sum_congr rfl fun cH _ ↦ hcollapse cH]
        exact ihk (Nat.le_of_lt hk)
    have hfin := hstep n le_rfl
    have hm_eq : ∀ c : Fin n → A j, pref n c = c := fun c ↦ funext fun t ↦ by simp [pref, t.2]
    simp only [hm_eq, Fin.is_lt, ↓reduceIte] at hfin; rw [hfin]
    exact Equiv.prod_comp σ fun s ↦ marginalSum (insert j U) (a₀ s) (P s) (boxIn a₀ s)

private noncomputable def extendOutsideVec {ι : Type*} [DecidableEq ι] {n : ℕ} {A : ι → Type*}
    [∀ i, Nonempty (A i)] (S : Finset ι) (b : Fin n → ∀ i : {i // i ∉ S}, A i.1) (s : Fin n)
    (j : ι) : A j :=
  if hj : j ∉ S then b s ⟨j, hj⟩ else Classical.choice inferInstance

private lemma genCausal_marginal_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X A XOut AOut : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Nonempty (A i)] [∀ i, Fintype (AOut i)] [∀ i, DecidableEq (AOut i)]
    (party : ∀ i, PartyCausalWiring n (X i) (A i) (XOut i) (AOut i))
    {P : Fin n → Behaviour X A} (hP : ∀ s, IsNonSignalling (P s)) (S : Finset ι)
    (a₀ : ∀ i, AOut i) (xOut : ∀ i, XOut i) :
    marginalSum S a₀ (fun aOut xOut ↦ ∑ a : Fin n → ∀ i, A i,
        if aOut = (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a r i)) then
          ∏ s : Fin n, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s)
        else 0) xOut =
      ∑ b : Fin n → ∀ i : {i // i ∉ S}, A i.1,
        if ∀ i : {i // i ∉ S},
            (party i.1).finalOutput (xOut i.1) (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1 then
          ∏ s : Fin n, marginalSum S (extendOutsideVec S b s) (P s)
            (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ extendOutsideVec S b r i) s)
        else 0 := by
  classical
  rw [marginalSum_def]
  have hpush : ∀ aOut : ∀ i, AOut i, (if ∀ i ∉ S, aOut i = a₀ i then
        ∑ a : Fin n → ∀ i, A i,
          if aOut = (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a r i)) then
            ∏ s, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0
      else 0) = ∑ a : Fin n → ∀ i, A i,
        if aOut = (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a r i)) then
          if ∀ i ∉ S, aOut i = a₀ i then
            ∏ s, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0
        else 0 := fun _ ↦ by split_ifs <;> simp
  simp_rw [hpush]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← sum_fiber (fun a (s : Fin n) (i : {i // i ∉ S}) ↦ a s i.1)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hrew : ∀ a : Fin n → ∀ i, A i,
      (if (fun s (i : {i // i ∉ S}) ↦ a s i.1) = b then
        if ∀ i ∉ S, (party i).finalOutput (xOut i) (fun r ↦ a r i) = a₀ i then
          ∏ s, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0
      else 0) =
      if ∀ i : {i // i ∉ S},
          (party i.1).finalOutput (xOut i.1) (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1 then
        if ∀ s, ∀ i ∉ S, a s i = extendOutsideVec S b s i then
          ∏ s, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0
      else 0 := fun a ↦ by
    have hb : ((fun s (i : {i // i ∉ S}) ↦ a s i.1) = b) ↔
        (∀ s, ∀ i ∉ S, a s i = extendOutsideVec S b s i) :=
      ⟨fun h s i hi ↦ by subst h; simp [extendOutsideVec, hi],
       fun h ↦ funext fun s ↦ funext fun i ↦ by simpa [extendOutsideVec, i.2] using h s i.1 i.2⟩
    by_cases h1 : (fun s (i : {i // i ∉ S}) ↦ a s i.1) = b
    · have h2 := hb.mp h1
      have hout : (∀ i ∉ S, (party i).finalOutput (xOut i) (fun r ↦ a r i) = a₀ i) ↔
          ∀ i : {i // i ∉ S}, (party i.1).finalOutput (xOut i.1)
            (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1 := by
        refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
        · have heq : (fun r ↦ extendOutsideVec S b r i.1) = fun r ↦ a r i.1 :=
            funext fun r ↦ (h2 r i.1 i.2).symm
          rw [heq]; exact h i.1 i.2
        · have heq : (fun r ↦ a r i) = fun r ↦ extendOutsideVec S b r i :=
            funext fun r ↦ h2 r i hi
          rw [heq]; exact h ⟨i, hi⟩
      simp only [h1, ↓reduceIte, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      exact ite_iff_ite_val hout _
    · have h2 : ¬ ∀ s, ∀ i ∉ S, a s i = extendOutsideVec S b s i := hb.not.mp h1
      simp only [h1, ↓reduceIte, ite_eq_right_iff.mpr fun hp ↦ absurd hp h2, ite_self]
  simp_rw [hrew]
  by_cases hout : ∀ i : {i // i ∉ S},
      (party i.1).finalOutput (xOut i.1) (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1
  · have hsum_ite : (∑ a : Fin n → ∀ i, A i,
        if ∀ i : {i // i ∉ S},
            (party i.1).finalOutput (xOut i.1) (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1 then
          if ∀ s, ∀ i ∉ S, a s i = extendOutsideVec S b s i then
            ∏ s, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0
        else 0) =
        ∑ a : Fin n → ∀ i, A i,
          if ∀ s, ∀ i ∉ S, a s i = extendOutsideVec S b s i then
            ∏ s, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hout hn
    rw [hsum_ite, ite_eq_left_iff.mpr fun hn ↦ absurd hout hn]
    exact genCausal_joint_marginal party hP S (extendOutsideVec S b) xOut
  · simp only [hout, ↓reduceIte, Finset.sum_const_zero]

private lemma genCausal_isNonSignalling {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {X A XOut AOut : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (AOut i)] [∀ i, DecidableEq (AOut i)]
    (party : ∀ i, PartyCausalWiring n (X i) (A i) (XOut i) (AOut i))
    {P : Fin n → Behaviour X A} (hP : ∀ s, IsNonSignalling (P s)) :
    IsNonSignalling (fun aOut xOut ↦ ∑ a : Fin n → ∀ i, A i,
      if aOut = (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a r i)) then
        ∏ s : Fin n, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s)
      else 0) := by
  let Q : Behaviour XOut AOut := fun aOut xOut ↦ ∑ a : Fin n → ∀ i, A i,
    if aOut = (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a r i)) then
      ∏ s : Fin n, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0
  change IsNonSignalling Q
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : Q = detBehaviour (fun i x ↦ (party i).finalOutput x Fin.elim0) := by
      ext aOut xOut; rw [detBehaviour_def]
      let a0 : Fin 0 → ∀ i, A i := fun r _ ↦ Fin.elim0 r
      change (∑ a : Fin 0 → ∀ i, A i,
        if aOut = (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a r i)) then
          ∏ s : Fin 0, P s (a s) (fun i ↦ (party i).boxInput (xOut i) (fun r ↦ a r i) s) else 0) = _
      rw [univ_sum_eq_single a0 _ fun a ha ↦ absurd (funext fun s ↦ Fin.elim0 s) ha]
      simp [show (fun i ↦ (party i).finalOutput (xOut i) (fun r ↦ a0 r i)) =
          fun i ↦ (party i).finalOutput (xOut i) Fin.elim0 from
        funext fun i ↦ congrArg _ (funext fun r ↦ Fin.elim0 r)]
    rw [hzero]; exact isNonSignalling_detBehaviour _
  · have hne : ∀ xOut : ∀ i, XOut i, ∀ i, Nonempty (A i) := fun xOut i ↦ by
      have hsum := (hP ⟨0, hn⟩).isBehaviour.sum_eq_one
        (fun j ↦ (party j).stepInput ⟨0, hn⟩ (xOut j) Fin.elim0)
      by_contra hnone
      have hemp : (Finset.univ : Finset (∀ j, A j)) = ∅ := Finset.eq_empty_of_forall_notMem
        fun a _ ↦ hnone ⟨a i⟩
      simp [hemp] at hsum
    rw [isNonSignalling_iff]
    refine ⟨(isBehaviour_iff _).mpr ⟨fun aOut xOut ↦ Finset.sum_nonneg fun a _ ↦ by
        split_ifs
        · exact Finset.prod_nonneg fun s _ ↦ (hP s).isBehaviour.nonneg _ _
        · exact le_rfl,
      fun xOut ↦ ?_⟩, fun S a₀ xOut xOut' hx ↦ ?_⟩
    · have _ := hne xOut
      let a₀ : ∀ i, AOut i := fun i ↦ (party i).finalOutput (xOut i)
        (fun _ ↦ Classical.choice inferInstance)
      rw [show (∑ b, Q b xOut) = marginalSum Finset.univ a₀ Q xOut by simp [marginalSum_def],
        genCausal_marginal_factor party hP]
      have _ : IsEmpty {i : ι // i ∉ (Finset.univ : Finset ι)} :=
        ⟨fun ⟨i, hi⟩ ↦ hi (Finset.mem_univ i)⟩
      simp [marginalSum_def, (hP _).isBehaviour.sum_eq_one]
    · have _ := hne xOut
      rw [genCausal_marginal_factor party hP S a₀ xOut,
        genCausal_marginal_factor party hP S a₀ xOut']
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcond : (∀ i : {i // i ∉ S}, (party i.1).finalOutput (xOut i.1)
            (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1) ↔
          (∀ i : {i // i ∉ S}, (party i.1).finalOutput (xOut' i.1)
            (fun r ↦ extendOutsideVec S b r i.1) = a₀ i.1) :=
        forall_congr' fun i ↦ by simp [hx i.1 i.2]
      split_ifs with hc hc' hc'
      · exact Finset.prod_congr rfl fun s _ ↦ (hP s).marginal_eq S _ fun i hiS ↦ by
          simp [PartyCausalWiring.boxInput, hx i hiS]
      · exact absurd (hcond.mp hc) hc'
      · exact absurd (hcond.mpr hc') hc
      · rfl

/-- Any `n`-box causal local wiring preserves non-signalling distributions (`𝒩𝒮_K`). -/
theorem CausalMultiWiring.isNonSignalling {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (AOut i)]
    [∀ i, DecidableEq (AOut i)] (W : CausalMultiWiring n X A XOut AOut)
    {P : Fin n → Behaviour X A} (hP : ∀ s, IsNonSignalling (P s)) :
    IsNonSignalling (W.apply P) :=
  genCausal_isNonSignalling W.party hP

/-- Any `n`-box causal local wiring produces a valid behaviour from non-signalling inputs. -/
theorem CausalMultiWiring.isBehaviour {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (AOut i)]
    [∀ i, DecidableEq (AOut i)] (W : CausalMultiWiring n X A XOut AOut)
    {P : Fin n → Behaviour X A} (hP : ∀ s, IsNonSignalling (P s)) :
    IsBehaviour (W.apply P) :=
  (W.isNonSignalling hP).isBehaviour

private lemma stepOutcome_unique_fixed {n : ℕ} {X A XOut AOut : Type*}
    (w : PartyCausalWiring n X A XOut AOut) (f : Fin n → X → A) (xOut : XOut) (a : Fin n → A) :
    (∀ s : Fin n, a s = f s (w.boxInput xOut a s)) ↔
      a = fun s ↦ stepOutcomeRec w f xOut (w.order.symm s).1 (w.order.symm s).2 := by
  let aStar s := stepOutcomeRec w f xOut (w.order.symm s).1 (w.order.symm s).2
  have hStar_order : ∀ t : Fin n, aStar (w.order t) = stepOutcomeRec w f xOut t.1 t.2 :=
    fun t ↦ (by rintro t' rfl; rfl : ∀ t' : Fin n, t' = t →
      stepOutcomeRec w f xOut t'.1 t'.2 = stepOutcomeRec w f xOut t.1 t.2)
      _ (w.order.symm_apply_apply t)
  have hStar_fix : ∀ s : Fin n, aStar s = f s (w.boxInput xOut aStar s) := fun s ↦ by
    obtain ⟨t, rfl⟩ := w.order.surjective s
    rw [hStar_order t, w.boxInput_apply_order xOut aStar t, stepOutcomeRec]
    congr 2; funext u; exact (hStar_order ⟨u.1, Nat.lt_trans u.2 t.2⟩).symm
  refine ⟨fun h ↦ funext fun s ↦ ?_, fun h s ↦ h ▸ hStar_fix s⟩
  change a s = aStar s; obtain ⟨t, rfl⟩ := w.order.surjective s; rw [hStar_order t]
  have ht : ∀ (m : ℕ) (hm : m < n), a (w.order ⟨m, hm⟩) = stepOutcomeRec w f xOut m hm := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm; rw [h (w.order ⟨m, hm⟩), w.boxInput_apply_order xOut a ⟨m, hm⟩, stepOutcomeRec]
      congr 2; funext u; exact ih u.1 u.2 (Nat.lt_trans u.2 hm)
  exact ht t.1 t.2

/-- Applying a causal wiring `W` to local deterministic behaviours yields the deterministic
behaviour induced by `PartyCausalWiring.detResponse`. -/
theorem CausalMultiWiring.apply_detBehaviour {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (AOut i)]
    (W : CausalMultiWiring n X A XOut AOut) (f : Fin n → ∀ i, X i → A i) :
    W.apply (fun s ↦ detBehaviour (f s)) =
      detBehaviour (fun i ↦ (W.party i).detResponse (fun s ↦ f s i)) := by
  classical
  ext aOut xOut; rw [CausalMultiWiring.apply_def, detBehaviour_def]
  let aStar : Fin n → ∀ i, A i := fun s i ↦
    stepOutcomeRec (W.party i) (fun r ↦ f r i) (xOut i)
      ((W.party i).order.symm s).1 ((W.party i).order.symm s).2
  have hiff : ∀ a : Fin n → ∀ i, A i,
      (∀ s : Fin n, a s = fun i ↦ f s i (W.boxInput xOut a s i)) ↔ a = aStar := fun a ↦
    ⟨fun h ↦ funext fun s ↦ funext fun i ↦
      congrFun ((stepOutcome_unique_fixed (W.party i) (fun r ↦ f r i) (xOut i)
        (fun q ↦ a q i)).mp fun r ↦ congrFun (h r) i) s,
     fun h s ↦ by subst h; funext i; exact (stepOutcome_unique_fixed (W.party i)
       (fun r ↦ f r i) (xOut i) (fun q ↦ aStar q i)).mpr rfl s⟩
  rw [univ_sum_eq_single aStar _ fun a ha ↦ ?_]
  · have hfix := (hiff aStar).mpr rfl
    rw [Finset.prod_eq_one fun s _ ↦ by
      rw [detBehaviour_def, ite_eq_left_iff.mpr fun h ↦ absurd (hfix s) h]]; rfl
  · split_ifs
    · have hnot : ¬ ∀ s : Fin n, a s = fun i ↦ f s i (W.boxInput xOut a s i) :=
        fun h ↦ ha ((hiff a).mp h)
      push Not at hnot; obtain ⟨s₀, hs₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ s₀)
        (by rw [detBehaviour_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs₀])
    · rfl

/-- Any `n`-box causal local wiring preserves local behaviours (`ℒ_K`). -/
theorem CausalMultiWiring.isLocal {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (AOut i)]
    (W : CausalMultiWiring n X A XOut AOut) {P : Fin n → Behaviour X A}
    (hP : ∀ s, IsLocal (P s)) : IsLocal (W.apply P) := by
  choose r q f hq hsum hPeq using fun s ↦ (isLocal_iff (P s)).mp (hP s)
  rw [show P = fun s a x ↦ ∑ l : Fin (r s), q s l * detBehaviour (f s l) a x from funext hPeq,
    W.apply_linear_dep r q (fun s l ↦ detBehaviour (f s l))]
  simp_rw [W.apply_detBehaviour]
  let e := Fintype.equivFin (∀ s : Fin n, Fin (r s))
  refine (isLocal_iff _).mpr ⟨Fintype.card (∀ s : Fin n, Fin (r s)),
    fun idx ↦ ∏ s : Fin n, q s (e.symm idx s),
    fun idx i ↦ (W.party i).detResponse (fun s ↦ f s (e.symm idx s) i),
    fun idx ↦ Finset.prod_nonneg fun s _ ↦ hq s _, ?_, ?_⟩
  · change (∑ idx, ∏ s : Fin n, q s (e.symm idx s)) = 1
    rw [Equiv.sum_comp e.symm (fun ls ↦ ∏ s : Fin n, q s (ls s)), ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun s _ ↦ hsum s
  · ext aOut xOut; exact (Equiv.sum_comp e.symm (fun ls ↦ (∏ s : Fin n, q s (ls s)) *
      detBehaviour (fun i ↦ (W.party i).detResponse (fun s ↦ f s (ls s) i)) aOut xOut)).symm

/-- Embeds a homogeneous 2-box `OrderedWiring` into `CausalMultiWiring 2`. -/
def OrderedWiring.toCausalMultiWiring {K : ℕ} {X A XOut AOut : Fin K → Type*}
    (W : OrderedWiring X A X A XOut AOut) : CausalMultiWiring 2 X A XOut AOut where
  party i := match W.party i with
    | .firstThenSecond x₁ x₂ out =>
      { order := Equiv.refl (Fin 2)
        stepInput := fun t x hist ↦
          if h : t.1 = 0 then x₁ x else x₂ x (hist ⟨0, Nat.pos_of_ne_zero h⟩)
        finalOutput := fun x a ↦ out x (a 0) (a 1) }
    | .secondThenFirst x₂ x₁ out =>
      { order := Equiv.swap 0 1
        stepInput := fun t x hist ↦
          if h : t.1 = 0 then x₂ x else x₁ x (hist ⟨0, Nat.pos_of_ne_zero h⟩)
        finalOutput := fun x a ↦ out x (a 1) (a 0) }

/-- `OrderedWiring.toCausalMultiWiring` agrees with `OrderedWiring.apply`. -/
theorem OrderedWiring.toCausalMultiWiring_apply {K : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (AOut i)]
    (W : OrderedWiring X A X A XOut AOut) (P₁ P₂ : Behaviour X A) :
    W.toCausalMultiWiring.apply ![P₁, P₂] = W.apply P₁ P₂ := by
  ext aOut xOut; rw [CausalMultiWiring.apply_def, OrderedWiring.apply_def]
  have hbox0 : ∀ a, W.toCausalMultiWiring.boxInput xOut a 0 = W.box1Input xOut (a 1) := fun a ↦
    funext fun i ↦ by
      simp only [CausalMultiWiring.boxInput_apply, OrderedWiring.box1Input_apply,
        OrderedWiring.toCausalMultiWiring]; cases W.party i <;> simp [PartyCausalWiring.boxInput]
  have hbox1 : ∀ a, W.toCausalMultiWiring.boxInput xOut a 1 = W.box2Input xOut (a 0) := fun a ↦
    funext fun i ↦ by
      simp only [CausalMultiWiring.boxInput_apply, OrderedWiring.box2Input_apply,
        OrderedWiring.toCausalMultiWiring]; cases W.party i <;> simp [PartyCausalWiring.boxInput]
  have hfin : ∀ a, W.toCausalMultiWiring.finalOutput xOut a = W.finalOutput xOut (a 0) (a 1) :=
    fun a ↦ funext fun i ↦ by
      simp only [CausalMultiWiring.finalOutput_apply, OrderedWiring.finalOutput_apply,
        OrderedWiring.toCausalMultiWiring]; cases W.party i <;> simp
  rw [← Equiv.sum_comp (finTwoEquiv (∀ i, A i)), Fintype.sum_prod_type]; symm
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [Fin.prod_univ_two, hfin, hbox0, hbox1]; rfl

/-- Parallel (non-adaptive) `n`-box wiring embedded as a `CausalMultiWiring`. -/
def parallelMultiCausalWiring {K : ℕ} (n : ℕ) {X A XOut AOut : Fin K → Type*}
    (g : ∀ i, Fin n → XOut i → X i) (out : ∀ i, XOut i → (Fin n → A i) → AOut i) :
    CausalMultiWiring n X A XOut AOut where
  party i := ⟨Equiv.refl (Fin n), fun t x _ ↦ g i t x, out i⟩

/-- Action of `parallelMultiCausalWiring` on `n` behaviours. -/
theorem parallelMultiCausalWiring_apply {K n : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (AOut i)]
    (g : ∀ i, Fin n → XOut i → X i) (out : ∀ i, XOut i → (Fin n → A i) → AOut i)
    (P : Fin n → Behaviour X A) (aOut : ∀ i, AOut i) (xOut : ∀ i, XOut i) :
    (parallelMultiCausalWiring n g out).apply P aOut xOut =
      ∑ a : Fin n → ∀ i, A i, if aOut = (fun i ↦ out i (xOut i) (fun r ↦ a r i)) then
        ∏ s : Fin n, P s (a s) (fun i ↦ g i s (xOut i)) else 0 := by rfl

/-- Embedding of `multiCopyAndWiring` into `CausalMultiWiring`. -/
def multiCopyAndCausalWiring {K : ℕ} (m : ℕ) (X A : Fin K → Type*)
    [∀ i, CommMonoid (A i)] : CausalMultiWiring m X A X A :=
  parallelMultiCausalWiring m (fun _ _ x ↦ x) (fun _ _ a ↦ ∏ s : Fin m, a s)

/-- `multiCopyAndCausalWiring` reproduces `multiCopyAndWiring`. -/
theorem multiCopyAndCausalWiring_apply {K : ℕ} (m : ℕ) {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (P : Fin m → Behaviour X A) :
    (multiCopyAndCausalWiring m X A).apply P = multiCopyAndWiring m P := by
  ext a x; rw [multiCopyAndCausalWiring, parallelMultiCausalWiring_apply, multiCopyAndWiring_def]

/-- Embedding of `tripartiteXorWiring` into `CausalMultiWiring 2`. -/
def tripartiteXorCausalWiring :
    CausalMultiWiring 2 (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)
      (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  (parallelOrderedWiring (fun _ x ↦ x) (fun _ x ↦ x)
    (fun _ _ a₁ a₂ ↦ a₁ + a₂)).toCausalMultiWiring

/-- `tripartiteXorCausalWiring` reproduces `tripartiteXorWiring`. -/
theorem tripartiteXorCausalWiring_apply
    (P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    tripartiteXorCausalWiring.apply ![P₁, P₂] = tripartiteXorWiring P₁ P₂ := by
  ext a x; rw [tripartiteXorCausalWiring, OrderedWiring.toCausalMultiWiring_apply,
    OrderedWiring.apply_def, tripartiteXorWiring_apply]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have hiff : ∀ a₂ : Fin 3 → Fin 2, (a = fun k ↦ a₁ k + a₂ k) ↔ a₂ = fun k ↦ a k - a₁ k :=
    fun a₂ ↦ ⟨fun h ↦ funext fun k ↦ eq_sub_of_add_eq' (congrFun h k).symm,
      fun h ↦ by subst h; exact funext fun k ↦ (add_sub_cancel (a₁ k) (a k)).symm⟩
  trans ∑ a₂ : Fin 3 → Fin 2, if a₂ = fun k ↦ a k - a₁ k then P₁ a₁ x * P₂ a₂ x else 0
  · exact Finset.sum_congr rfl fun a₂ _ ↦ ite_iff_ite_val (hiff a₂) _
  · simp

private def singleCopySub {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B YOut BOut : ι → Type*}
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (BOut i)]
    (xIn : ∀ i, YOut i → Y i) (out : ∀ i, YOut i → B i → BOut i)
    (Q : Behaviour Y B) : Behaviour YOut BOut :=
  fun bOut yOut ↦ ∑ b : ∀ i, B i,
    if bOut = fun i ↦ out i (yOut i) (b i) then Q b (fun i ↦ xIn i (yOut i)) else 0

private lemma isNonSignalling_singleCopySub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y B YOut BOut : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (BOut i)] [∀ i, DecidableEq (BOut i)]
    (xIn : ∀ i, YOut i → Y i) (out : ∀ i, YOut i → B i → BOut i)
    {Q : Behaviour Y B} (hQ : IsNonSignalling Q) :
    IsNonSignalling (singleCopySub xIn out Q) := by
  let party (i : ι) : PartyCausalWiring 1 (Y i) (B i) (YOut i) (BOut i) :=
    ⟨Equiv.refl (Fin 1), fun _ x _ ↦ xIn i x, fun x a ↦ out i x (a 0)⟩
  have heq : singleCopySub xIn out Q = fun bOut yOut ↦ ∑ a : Fin 1 → ∀ i, B i,
      if bOut = (fun i ↦ (party i).finalOutput (yOut i) (fun r ↦ a r i)) then
        ∏ s : Fin 1, Q (a s) (fun i ↦ (party i).boxInput (yOut i) (fun r ↦ a r i) s) else 0 := by
    ext bOut yOut; rw [singleCopySub, ← Equiv.sum_comp (finOneEquiv (∀ i, B i)).symm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [finOneEquiv, party, PartyCausalWiring.boxInput_def]
  rw [heq]; exact genCausal_isNonSignalling party (fun _ ↦ hQ)

/-- Any `1`-copy causal local wiring preserves biseparability (`𝒩²_K`), justifying the `n ≥ 2`
requirement for superactivation. -/
theorem isBiseparableNS_of_singleCopyCausalWiring {K : ℕ} {X A XOut AOut : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (AOut i)]
    [∀ i, DecidableEq (AOut i)] (W : CausalMultiWiring 1 X A XOut AOut)
    {P : Behaviour X A} (hP : IsBiseparableNS P) : IsBiseparableNS (W.apply (fun _ ↦ P)) := by
  classical
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, hα, hNS, hPeq⟩ := (isBiseparableNS_iff P).mp hP
  have hlin : W.apply (fun _ a x ↦ ∑ l : Fin m, q l * bipartitionProd (α l) (P₁ l) (P₂ l) a x) =
      fun aOut xOut ↦ ∑ l : Fin m, q l * W.apply (fun _ ↦ bipartitionProd (α l) (P₁ l) (P₂ l))
        aOut xOut := by
    rw [W.apply_linear (fun _ ↦ q) (fun _ l ↦ bipartitionProd (α l) (P₁ l) (P₂ l))]
    ext aOut xOut; rw [← Equiv.sum_comp (finOneEquiv (Fin m)).symm]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [finOneEquiv]
  rw [hPeq, hlin]; refine isBiseparableNS_convexComb q _ hq hsum fun l ↦ ?_
  let xIn (i : Fin K) (x : XOut i) : X i := (W.party i).stepInput 0 x Fin.elim0
  let out (i : Fin K) (x : XOut i) (a : A i) : AOut i := (W.party i).finalOutput x (fun _ ↦ a)
  refine (isBiseparableNS_iff _).mpr ⟨1, fun _ ↦ 1, fun _ ↦ α l,
    fun _ ↦ singleCopySub (fun i : α l ↦ xIn i.1) (fun i : α l ↦ out i.1) (P₁ l),
    fun _ ↦ singleCopySub (fun i : {i // i ∉ α l} ↦ xIn i.1)
      (fun i : {i // i ∉ α l} ↦ out i.1) (P₂ l),
    fun _ ↦ zero_le_one, by simp, fun _ ↦ hα l,
    fun _ ↦ ⟨isNonSignalling_singleCopySub _ _ (hNS l).1,
      isNonSignalling_singleCopySub _ _ (hNS l).2⟩, ?_⟩
  ext aOut xOut
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, one_mul, bipartitionProd_def,
    CausalMultiWiring.apply_def, singleCopySub]
  rw [← Equiv.sum_comp (finOneEquiv (∀ i, A i)).symm,
    ← Equiv.sum_comp (splitPiEquiv (α l) A).symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  let b := (splitPiEquiv (α l) A).symm (b₁, b₂)
  let e1 := finOneEquiv (∀ i, A i)
  have hb1 : ∀ i : α l, b i.1 = b₁ i := fun i ↦ by
    dsimp only [b]; rw [splitPiEquiv_symm_apply]; simp [i.2]
  have hb2 : ∀ i : {i // i ∉ α l}, b i.1 = b₂ i := fun i ↦ by
    dsimp only [b]; rw [splitPiEquiv_symm_apply]; simp [i.2]
  have hcond : (aOut = W.finalOutput xOut (e1.symm b)) ↔
      ((fun i : α l ↦ aOut i.1) = (fun i : α l ↦ out i.1 (xOut i.1) (b₁ i)) ∧
       (fun i : {i // i ∉ α l} ↦ aOut i.1) =
         (fun i : {i // i ∉ α l} ↦ out i.1 (xOut i.1) (b₂ i))) := by
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun h i.1
      rw [CausalMultiWiring.finalOutput_apply] at hi
      dsimp only [out, e1, finOneEquiv, Equiv.coe_fn_symm_mk] at hi ⊢
      rw [← hb1 i]; exact hi
    · have hi := congrFun h i.1
      rw [CausalMultiWiring.finalOutput_apply] at hi
      dsimp only [out, e1, finOneEquiv, Equiv.coe_fn_symm_mk] at hi ⊢
      rw [← hb2 i]; exact hi
    · rw [CausalMultiWiring.finalOutput_apply]
      dsimp only [out, e1, finOneEquiv, Equiv.coe_fn_symm_mk]
      by_cases hi : i ∈ α l
      · have h1i := congrFun h1 ⟨i, hi⟩
        dsimp only [out] at h1i
        rw [← hb1 ⟨i, hi⟩] at h1i; exact h1i
      · have h2i := congrFun h2 ⟨i, hi⟩
        dsimp only [out] at h2i
        rw [← hb2 ⟨i, hi⟩] at h2i; exact h2i
  have hbx : W.boxInput xOut (e1.symm b) 0 = fun i ↦ xIn i (xOut i) := funext fun i ↦ by
    simp only [CausalMultiWiring.boxInput_apply, PartyCausalWiring.boxInput_def, xIn]
    exact (by rintro t rfl; congr 1; funext u; exact Fin.elim0 u : ∀ t : Fin 1, t = 0 →
      (W.party i).stepInput t (xOut i)
        (fun u : Fin t ↦ (e1.symm b) ((W.party i).order ⟨u.1, Nat.lt_trans u.2 t.2⟩) i) =
      (W.party i).stepInput 0 (xOut i) Fin.elim0) _ (Subsingleton.elim _ _)
  rw [ite_iff_ite_val hcond, ite_and_mul, hbx]
  simp only [finOneEquiv, Equiv.coe_fn_symm_mk]
  rw [show (fun i : α l ↦ b i.1) = b₁ from funext hb1,
    show (fun i : {i // i ∉ α l} ↦ b i.1) = b₂ from funext hb2]

end CausalMultiWiring

end Papers.arxiv_2609_07380
