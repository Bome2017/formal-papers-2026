module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_187.SymUpperBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Nested Block-Symmetric Depth-`2h` Upper Bound for `AND_n` (Section 5.2, Theorem 24)

Formalizes the recursive construction of depth-`2h` `Aut(T_n^k)`-symmetric `MOD_m`-circuits
computing `AND_n`, placing an instance of Theorem 20's `Sym_{k_i}`-symmetric depth-2 circuit at
every sibling block `B ∈ B(T_n^k)` of the nested symmetric tree `T_n^k` and wiring child block
outputs into parent block inputs.
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

private lemma block_gateDepth_le_rank {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    ∀ g : Fin C.numGates, C.gateDepth g ≤ C.rank g := by
  suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r → C.gateDepth g ≤ r from
    fun g => h (C.rank g) g le_rfl
  intro r
  induction r with
  | zero =>
    intro g hrg
    rw [C.gateDepth_eq_sup]
    exact Finset.sup_le fun u _ => by
      by_cases hw : 0 < C.wireMult u g
      · have hlt := C.rank_lt_of_wire u g hw; omega
      · simp [hw]
  | succ r ih =>
    intro g hrg
    rw [C.gateDepth_eq_sup]
    refine Finset.sup_le fun u _ => ?_
    by_cases hw : 0 < C.wireMult u g
    · simp only [hw, ↓reduceIte]
      have hlt := C.rank_lt_of_wire u g hw
      exact Nat.succ_le_succ (ih u (by omega))
    · simp [hw]

private noncomputable instance instFintypeTreeBlock {h : ℕ} {k : Fin h → ℕ} :
    Fintype (TreeBlock k) :=
  let e : TreeBlock k ≃ Σ ℓ : Fin h, TreeNode k ⟨ℓ.val + 1, by omega⟩ :=
    { toFun := fun b => ⟨b.level, b.parent⟩
      invFun := fun ⟨ℓ, p⟩ => ⟨ℓ, p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  Fintype.ofEquiv _ e.symm

private lemma card_treeBlock_le {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) :
    Fintype.card (TreeBlock k) ≤ h * Fintype.card (TreeLeaves k) := by
  classical
  let f : TreeBlock k → TreeLeaves k × Fin h :=
    fun b => (sampleLeaf hk b ⟨0, hk b.level⟩, b.level)
  have hf : Function.Injective f := by
    intro b₁ b₂ heq
    have hleaf : sampleLeaf hk b₁ ⟨0, hk b₁.level⟩ = sampleLeaf hk b₂ ⟨0, hk b₂.level⟩ :=
      (Prod.ext_iff.1 heq).1
    have hlev : b₁.level = b₂.level := (Prod.ext_iff.1 heq).2
    cases b₁ with | mk l₁ p₁ =>
    cases b₂ with | mk l₂ p₂ =>
    dsimp only at hlev hleaf
    subst hlev
    congr 1
    have hanc := congrArg (ancestor k ⟨l₁.val + 1, by omega⟩) hleaf
    rwa [sampleLeaf_ancestor hk ⟨l₁, p₁⟩ ⟨0, hk l₁⟩,
      sampleLeaf_ancestor hk ⟨l₁, p₂⟩ ⟨0, hk l₁⟩] at hanc
  have hle := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, mul_comm] using hle

private def IsChildBlock {h : ℕ} {k : Fin h → ℕ} (b₁ b₂ : TreeBlock k) : Prop :=
  ∃ hstep : b₁.level.val + 1 = b₂.level.val,
    ∀ (i : Fin h) (hi : b₂.level.val + 1 ≤ i.val),
      b₂.parent ⟨i, hi⟩ = b₁.parent ⟨i, by dsimp only at *; omega⟩

private lemma treeBlock_ext {h : ℕ} {k : Fin h → ℕ} {b₁ b₂ : TreeBlock k}
    (hl : b₁.level = b₂.level)
    (hp : ∀ (i : Fin h) (hi : b₁.level.val + 1 ≤ i.val),
      b₁.parent ⟨i, hi⟩ = b₂.parent ⟨i, by rw [← hl]; exact hi⟩) : b₁ = b₂ := by
  cases b₁ with | mk l₁ p₁ =>
  cases b₂ with | mk l₂ p₂ =>
  dsimp only at hl hp
  subst hl
  congr 1
  funext ⟨i, hi⟩
  exact hp i hi

private lemma isChildBlock_actBlock_iff {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) (b₁ b₂ : TreeBlock k) :
    IsChildBlock (actBlock hk π b₁) (actBlock hk π b₂) ↔ IsChildBlock b₁ b₂ := by
  constructor
  · rintro ⟨hstep, hpar⟩
    rw [actBlock_level, actBlock_level] at hstep
    refine ⟨hstep, fun i hi => ?_⟩
    have h_eq_π : ancestor k ⟨b₂.level.val + 1, by omega⟩
        (π.1 (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩)) =
        ancestor k ⟨b₂.level.val + 1, by omega⟩
        (π.1 (sampleLeaf hk b₂ ⟨0, hk b₂.level⟩)) := by
      funext ⟨j, hj⟩
      dsimp only at hj
      have hparj := hpar j (by rw [actBlock_level]; exact hj)
      rw [actBlock_parent, actBlock_parent] at hparj
      exact hparj.symm
    have h_eq := (π.2 ⟨b₂.level.val + 1, by omega⟩
      (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩)
      (sampleLeaf hk b₂ ⟨0, hk b₂.level⟩)).2 h_eq_π
    have hi_val := congrFun h_eq ⟨i, hi⟩
    have h_rhs := congrFun (sampleLeaf_ancestor hk b₂ ⟨0, hk b₂.level⟩) ⟨i, hi⟩
    have h_lhs := congrFun (sampleLeaf_ancestor hk b₁ ⟨0, hk b₁.level⟩)
      ⟨i, by dsimp only at *; omega⟩
    exact h_rhs.symm.trans (hi_val.symm.trans h_lhs)
  · rintro ⟨hstep, hpar⟩
    refine ⟨by rw [actBlock_level, actBlock_level]; exact hstep, fun i hi => ?_⟩
    rw [actBlock_level] at hi
    have h_eq : ancestor k ⟨b₂.level.val + 1, by omega⟩ (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩) =
        ancestor k ⟨b₂.level.val + 1, by omega⟩ (sampleLeaf hk b₂ ⟨0, hk b₂.level⟩) := by
      funext ⟨j, hj⟩
      dsimp only at hj
      have h1 := congrFun (sampleLeaf_ancestor hk b₁ ⟨0, hk b₁.level⟩)
        ⟨j, by dsimp only at *; omega⟩
      have h2 := congrFun (sampleLeaf_ancestor hk b₂ ⟨0, hk b₂.level⟩) ⟨j, hj⟩
      exact h1.trans ((hpar j hj).symm.trans h2.symm)
    have h_eq_π := (π.2 ⟨b₂.level.val + 1, by omega⟩
      (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩)
      (sampleLeaf hk b₂ ⟨0, hk b₂.level⟩)).1 h_eq
    rw [actBlock_parent, actBlock_parent]
    exact (congrFun h_eq_π ⟨i, hi⟩).symm

private lemma actBlock_injective {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π : treeAut k) : Function.Injective (actBlock hk π) := by
  intro b₁ b₂ heq
  have hlev : b₁.level = b₂.level := by
    have h1 := congrArg TreeBlock.level heq
    rwa [actBlock_level, actBlock_level] at h1
  cases b₁ with | mk l₁ p₁ =>
  cases b₂ with | mk l₂ p₂ =>
  dsimp only at hlev
  subst hlev
  congr 1
  have heq_anc : ancestor k ⟨l₁.val + 1, by omega⟩ (π.1 (sampleLeaf hk ⟨l₁, p₁⟩ ⟨0, hk l₁⟩)) =
      ancestor k ⟨l₁.val + 1, by omega⟩ (π.1 (sampleLeaf hk ⟨l₁, p₂⟩ ⟨0, hk l₁⟩)) := by
    funext ⟨i, hi⟩
    have hp : ∀ {b₁ b₂ : TreeBlock k} (h1 : b₁.level = l₁) (h2 : b₂.level = l₁),
        b₁ = b₂ → b₁.parent ⟨i, by rw [h1]; exact hi⟩ = b₂.parent ⟨i, by rw [h2]; exact hi⟩ := by
      rintro b₁ b₂ h1 h2 rfl
      rfl
    have hp' := hp (actBlock_level hk π ⟨l₁, p₁⟩) (actBlock_level hk π ⟨l₁, p₂⟩) heq
    rw [actBlock_parent, actBlock_parent] at hp'
    exact hp'
  have hanc := (π.2 ⟨l₁.val + 1, by omega⟩ _ _).2 heq_anc
  rwa [sampleLeaf_ancestor hk ⟨l₁, p₁⟩ ⟨0, hk l₁⟩,
    sampleLeaf_ancestor hk ⟨l₁, p₂⟩ ⟨0, hk l₁⟩] at hanc

private lemma actBlock_one {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) (b : TreeBlock k) :
    actBlock hk 1 b = b := by
  refine treeBlock_ext (actBlock_level hk 1 b) fun i hi => ?_
  rw [actBlock_parent]
  exact congrFun (sampleLeaf_ancestor hk b ⟨0, hk b.level⟩) ⟨i,
    by rw [actBlock_level] at hi; exact hi⟩

private lemma actBlock_mul {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (π₁ π₂ : treeAut k) (b : TreeBlock k) :
    actBlock hk (π₁ * π₂) b = actBlock hk π₁ (actBlock hk π₂ b) := by
  have hmem : ancestor k ⟨b.level.val + 1, by omega⟩
      (π₂.1 (sampleLeaf hk b ⟨0, hk b.level⟩)) = (actBlock hk π₂ b).parent :=
    (actBlock_parent hk π₂ b).symm
  have h1 := actBlock_parent_eq hk π₁ (actBlock hk π₂ b) hmem
  refine treeBlock_ext ((actBlock_level hk (π₁ * π₂) b).trans
    ((actBlock_level hk π₂ b).symm.trans (actBlock_level hk π₁ _).symm)) fun i hi => ?_
  have hi_b : b.level.val + 1 ≤ i.val := by rw [actBlock_level] at hi; exact hi
  have h_lhs := congrFun (actBlock_parent hk (π₁ * π₂) b) ⟨i, hi_b⟩
  have h1i := congrFun h1 ⟨i, by dsimp only; rw [actBlock_level]; exact hi_b⟩
  have ha1 := ancestor_apply k ⟨b.level.val + 1, by omega⟩
    ((π₁ * π₂).1 (sampleLeaf hk b ⟨0, hk b.level⟩)) ⟨i, hi_b⟩
  have ha2 := ancestor_apply k ⟨(actBlock hk π₂ b).level.val + 1, by omega⟩
    (π₁.1 (π₂.1 (sampleLeaf hk b ⟨0, hk b.level⟩)))
    ⟨i, by dsimp only; rw [actBlock_level]; exact hi_b⟩
  exact h_lhs.trans (ha1.trans (ha2.symm.trans h1i))

private def childBlock {h : ℕ} {k : Fin h → ℕ} (b : TreeBlock k) (hb : 0 < b.level.val)
    (v : Fin (k b.level)) : TreeBlock k :=
  let childLvl : Fin h := ⟨b.level.val - 1, by omega⟩
  ⟨childLvl, fun ⟨i, hi⟩ =>
    if h_eq : i = b.level then h_eq ▸ v
    else b.parent ⟨i, by
      have := Fin.val_ne_of_ne h_eq; dsimp only [childLvl] at hi ⊢; omega⟩⟩

private lemma childBlock_level {h : ℕ} {k : Fin h → ℕ} (b : TreeBlock k) (hb : 0 < b.level.val)
    (v : Fin (k b.level)) : (childBlock b hb v).level.val + 1 = b.level.val := by
  dsimp only [childBlock]
  omega

private lemma childBlock_parent_self {h : ℕ} {k : Fin h → ℕ} (b : TreeBlock k)
    (hb : 0 < b.level.val) (v : Fin (k b.level)) :
    (childBlock b hb v).parent ⟨b.level, by dsimp only [childBlock]; omega⟩ = v := by
  dsimp only [childBlock]
  simp

private lemma childBlock_injective {h : ℕ} {k : Fin h → ℕ}
    (b : TreeBlock k) (hb : 0 < b.level.val) :
    Function.Injective (childBlock b hb) := by
  intro v₁ v₂ h
  have hp := congrArg (fun tb : TreeBlock k =>
    if h_eq : tb.level.val + 1 ≤ b.level.val then tb.parent ⟨b.level, h_eq⟩ else v₁) h
  dsimp only [childBlock] at hp
  simpa [hb] using hp

private lemma isChildBlock_childBlock {h : ℕ} {k : Fin h → ℕ} (b : TreeBlock k)
    (hb : 0 < b.level.val) (v : Fin (k b.level)) :
    IsChildBlock (childBlock b hb v) b := by
  refine ⟨childBlock_level b hb v, fun i hi => ?_⟩
  have hne : i ≠ b.level := fun heq => by subst heq; omega
  simp [childBlock, hne]

private lemma childBlock_unique {h : ℕ} {k : Fin h → ℕ} (b₁ b₂ : TreeBlock k)
    (hc : IsChildBlock b₁ b₂) :
    ∀ b₁' (hc' : IsChildBlock b₁' b₂),
      b₁'.parent ⟨b₂.level, Nat.le_of_eq (Classical.choose hc')⟩ =
        b₁.parent ⟨b₂.level, Nat.le_of_eq (Classical.choose hc)⟩ →
      b₁' = b₁ := by
  intro b₁' hc' hv
  have hstep1 := Classical.choose_spec hc
  have hstep1' := Classical.choose_spec hc'
  have hs1 : b₁.level.val + 1 = b₂.level.val := Classical.choose hc
  have hs2 : b₁'.level.val + 1 = b₂.level.val := Classical.choose hc'
  have hlev : b₁'.level = b₁.level := Fin.ext (by omega)
  cases b₁ with | mk l₁ p₁ =>
  cases b₁' with | mk l₁' p₁' =>
  dsimp only at hlev hv hs1 hs2
  subst hlev
  congr 1
  funext ⟨i, hi⟩
  dsimp only at hi
  by_cases hi_eq : i = b₂.level
  · subst hi_eq; exact hv
  · have hne : i.val ≠ b₂.level.val := fun heq => hi_eq (Fin.ext heq)
    have hi2 : b₂.level.val + 1 ≤ i.val := by omega
    exact (hstep1' i hi2).symm.trans (hstep1 i hi2)

private lemma isChildBlock_iff_childBlock {h : ℕ} {k : Fin h → ℕ} (b₁ b₂ : TreeBlock k)
    (hb : 0 < b₂.level.val) :
    IsChildBlock b₁ b₂ ↔ ∃ v : Fin (k b₂.level), b₁ = childBlock b₂ hb v := by
  constructor
  · intro hc
    let v := b₁.parent ⟨b₂.level, Nat.le_of_eq (Classical.choose hc)⟩
    refine ⟨v, childBlock_unique (childBlock b₂ hb v) b₂ (isChildBlock_childBlock b₂ hb v) b₁ hc ?_⟩
    dsimp only [v, childBlock]
    simp
  · rintro ⟨v, rfl⟩
    exact isChildBlock_childBlock b₂ hb v

private def leafBlockEquiv {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (b : TreeBlock k) (hb0 : b.level.val = 0) :
    Fin (k b.level) ≃ { y : TreeLeaves k // ancestor k ⟨b.level.val + 1, by omega⟩ y =
      b.parent } where
  toFun v := ⟨sampleLeaf hk b v, sampleLeaf_ancestor hk b v⟩
  invFun y := y.1 b.level
  left_inv v := sampleLeaf_level hk b v
  right_inv := fun ⟨y, hy⟩ => Subtype.ext <| funext fun i => by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = b.level := Fin.ext (by omega)
      subst hi_eq; dsimp only; rw [sampleLeaf_level]
    · have h1 : b.level.val + 1 ≤ i.val := by omega
      exact (congrFun (sampleLeaf_ancestor hk b (y b.level)) ⟨i, h1⟩).trans
        (congrFun hy ⟨i, h1⟩).symm

/-- Explicit combinatorial version of **Theorem 24**: for `m > 0` with `r ≥ 2` prime factors and
any nested tree parameters `k : Fin h → ℕ` (`∀ i, k i > 0`), there exists an
`Aut(T_n^k)`-symmetric `MOD_m`-circuit computing `AND_n` of depth `≤ 2h` and explicit size bound
polynomial in `(n, k_max^{k_max^{1/r}})`. -/
theorem theorem_24_block_upper_bound_explicit {m h : ℕ} {k : Fin h → ℕ}
    (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) (hk : ∀ i, 0 < k i) :
    let n := Fintype.card (TreeLeaves k)
    let kMax := (Finset.univ : Finset (Fin h)).sup k
    let r := m.primeFactors.card
    let K := minRootUpper kMax r (by omega)
    let Q := m * K
    let T := Q * kMax ^ Q * 2 ^ Q * (2 * m)
    ∃ C : ModCircuit m (TreeLeaves k),
      C.depth ≤ 2 * h ∧
      C.IsSymmetric (treeAut k) ∧
      C.Computes andFn ∧
      C.numGates ≤ n + (h * n) * ((kMax + 1) * (r + 1) * (T + 1)) + 1 ∧
      C.size ≤ (n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) * 2) := by
  classical
  intro n kMax r K Q T
  by_cases hh : h = 0
  · subst hh
    let x₀ : TreeLeaves k := fun i => Fin.elim0 i
    let C0 : ModCircuit m (TreeLeaves k) :=
      { numGates := 1
        label := fun _ => GateLabel.input x₀
        wireMult := fun _ _ => 0
        rank := fun _ => 0
        outputGate := 0
        rank_lt_of_wire := fun _ _ hw => by simp at hw
        input_no_wires := fun _ _ _ _ => rfl
        input_unique := fun x => by
          refine ⟨0, ?_, fun g _ => Fin.eq_zero g⟩
          have hx : x = x₀ := funext fun i => Fin.elim0 i
          rw [hx] }
    refine ⟨C0, by rw [ModCircuit.depth_eq, C0.gateDepth_eq_zero_of_rank rfl],
      ?_, ?_, ?_, ?_⟩
    · intro π _
      refine ⟨1, ?_⟩
      apply Equiv.Perm.ext; intro x
      have hx : x = x₀ := funext fun i => Fin.elim0 i
      have hπ : π x = x₀ := funext fun i => Fin.elim0 i
      have h1 : C0.actionHom 1 x = x := by simp
      rw [h1, hπ, hx]
    · intro x
      change C0.evalGate x 0 = andFn x
      rw [C0.evalGate_input x (by rfl)]
      have hiff : x x₀ = true ↔ andFn x = true := by
        rw [andFn_eq_true_iff]
        have heq1 : ∀ y : TreeLeaves k, y = x₀ := fun y => funext fun i => Fin.elim0 i
        by_cases hx0 : x x₀ = true
        · simp only [hx0, true_iff]
          rw [hammingWeight_eq_card, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
          intro y
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [heq1 y]; exact hx0⟩
        · have hx_false : x x₀ = false := Bool.eq_false_iff.2 hx0
          rw [hx_false]
          constructor
          · exact Bool.false_ne_true.elim
          · intro hcard
            have hsub : Finset.univ.filter (fun i => x i = true) = ∅ := by
              apply Finset.eq_empty_of_forall_notMem
              intro y hy
              rw [Finset.mem_filter] at hy
              rw [heq1 y, hx_false] at hy
              exact Bool.false_ne_true hy.2
            rw [hammingWeight_eq_card, hsub, Finset.card_empty] at hcard
            have hcard1 : Fintype.card (TreeLeaves k) = 1 := by rw [card_treeLeaves]; simp
            omega
      exact Bool.eq_iff_iff.2 hiff
    · have hn1 : n = 1 := by dsimp only [n]; rw [card_treeLeaves]; simp
      simp [C0, hn1]
    · have hn1 : n = 1 := by dsimp only [n]; rw [card_treeLeaves]; simp
      change C0.numGates + C0.numWires ≤ _
      have hnw0 : C0.numWires = 0 := by rw [ModCircuit.numWires_eq]; simp [C0]
      simp [C0, hnw0, hn1]
  have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero hh
  have hex_lvl : ∀ ℓ : Fin h, ∃ Cℓ : ModCircuit m (Fin (k ℓ)),
      Cℓ.depth ≤ 2 ∧
      Cℓ.IsSymmetric ⊤ ∧
      Cℓ.Computes andFn ∧
      (∀ i, Cℓ.label Cℓ.outputGate ≠ GateLabel.input i) ∧
      Cℓ.numGates ≤ (kMax + 1) * (r + 1) * (T + 1) ∧
      Cℓ.size ≤ (kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by
    intro ℓ
    obtain ⟨Cℓ, hdep, hsym, hcomp, hout, hng, hsz⟩ :=
      theorem_20_sym_depth2_upper_bound_explicit hm hr (Fin (k ℓ))
    have hcard_ℓ : Fintype.card (Fin (k ℓ)) = k ℓ := Fintype.card_fin (k ℓ)
    rw [hcard_ℓ] at hng hsz
    have hk_le : k ℓ ≤ kMax := Finset.le_sup (Finset.mem_univ ℓ)
    have hK_le : minRootUpper (k ℓ) r (by omega) ≤ K := minRootUpper_mono (by omega) hk_le
    have hQ_le : m * minRootUpper (k ℓ) r (by omega) ≤ Q := Nat.mul_le_mul_left m hK_le
    have hk_pow_le : (k ℓ) ^ (m * minRootUpper (k ℓ) r (by omega)) ≤ kMax ^ Q :=
      calc (k ℓ) ^ (m * minRootUpper (k ℓ) r (by omega))
          ≤ kMax ^ (m * minRootUpper (k ℓ) r (by omega)) := Nat.pow_le_pow_left hk_le _
        _ ≤ kMax ^ Q := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (hk ℓ) hk_le) hQ_le
    have hT_le :
        (m * minRootUpper (k ℓ) r (by omega)) * (k ℓ) ^ (m * minRootUpper (k ℓ) r (by omega)) *
          2 ^ (m * minRootUpper (k ℓ) r (by omega)) * (2 * m) ≤ T :=
      Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul hQ_le hk_pow_le) (Nat.pow_le_pow_right (by omega) hQ_le))
    refine ⟨Cℓ, hdep, hsym, hcomp, hout, ?_, ?_⟩
    · calc Cℓ.numGates ≤ (k ℓ + 1) * (r + 1) * (_ + 1) := hng
        _ ≤ (kMax + 1) * (r + 1) * (T + 1) := by gcongr
    · calc Cℓ.size ≤ (k ℓ + 1) * (r + 1) * (2 * m + 1) * (_ + 1) := hsz
        _ ≤ (kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by gcongr
  choose C_lvl hC_dep hC_sym hC_comp hC_out hC_ng hC_sz using hex_lvl
  let IsIn (ℓ : Fin h) (g : Fin (C_lvl ℓ).numGates) : Prop :=
    ∃ v : Fin (k ℓ), (C_lvl ℓ).label g = GateLabel.input v
  let NonIn (ℓ : Fin h) := { g : Fin (C_lvl ℓ).numGates // ¬ IsIn ℓ g }
  let eIn_lvl (ℓ : Fin h) : Fin (k ℓ) ≃ { u : Fin (C_lvl ℓ).numGates // IsIn ℓ u } :=
    { toFun := fun v => ⟨(C_lvl ℓ).inputGate v, ⟨v, (C_lvl ℓ).label_inputGate v⟩⟩
      invFun := fun ⟨u, hu⟩ => Classical.choose hu
      left_inv := fun v => (C_lvl ℓ).inputGate_injective
        ((C_lvl ℓ).eq_inputGate_of_label
          (Classical.choose_spec (⟨v, (C_lvl ℓ).label_inputGate v⟩ : IsIn ℓ _))).symm
      right_inv := fun ⟨u, hu⟩ => Subtype.ext
        ((C_lvl ℓ).eq_inputGate_of_label (Classical.choose_spec hu)).symm }
  let V := TreeLeaves k ⊕ (Σ b : TreeBlock k, NonIn b.level)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let rootLevel : Fin h := ⟨h - 1, by omega⟩
  let rootParent : TreeNode k ⟨rootLevel.val + 1, by omega⟩ := fun ⟨i, hi⟩ =>
    False.elim (by have := i.isLt; dsimp only [rootLevel] at hi; omega)
  let rootBlock : TreeBlock k := ⟨rootLevel, rootParent⟩
  let outNonIn : NonIn rootLevel := ⟨(C_lvl rootLevel).outputGate, fun ⟨v, hv⟩ =>
    hC_out rootLevel v hv⟩
  let labelV : V → GateLabel m (TreeLeaves k) := fun v => match v with
    | Sum.inl x => GateLabel.input x
    | Sum.inr ⟨b, g⟩ => match hlab : (C_lvl b.level).label g.1 with
      | GateLabel.input v => False.elim (g.2 ⟨v, hlab⟩)
      | GateLabel.mod R => GateLabel.mod R
  let wireMultV : V → V → ℕ := fun u v => match u, v with
    | Sum.inl x, Sum.inr ⟨b, g⟩ =>
      if h0 : b.level.val = 0 then
        if ancestor k ⟨b.level.val + 1, by omega⟩ x = b.parent then
          (C_lvl b.level).wireMult ((C_lvl b.level).inputGate (x b.level)) g.1
        else 0
      else 0
    | Sum.inr ⟨b₁, u₁⟩, Sum.inr ⟨b₂, g₂⟩ =>
      if heq : b₁ = b₂ then
        (C_lvl b₁.level).wireMult u₁.1 (heq ▸ g₂.1)
      else if hc : IsChildBlock b₁ b₂ then
        if u₁.1 = (C_lvl b₁.level).outputGate then
          (C_lvl b₂.level).wireMult
            ((C_lvl b₂.level).inputGate
              (b₁.parent ⟨b₂.level, Nat.le_of_eq (Classical.choose hc)⟩))
            g₂.1
        else 0
      else 0
    | _, _ => 0
  let rankV : V → ℕ := fun v => match v with
    | Sum.inl _ => 0
    | Sum.inr ⟨b, g⟩ => 2 * b.level.val + (C_lvl b.level).gateDepth g.1
  have hinp_depth0 : ∀ ℓ v, (C_lvl ℓ).gateDepth ((C_lvl ℓ).inputGate v) = 0 := by
    intro ℓ v
    rw [(C_lvl ℓ).gateDepth_eq_sup]
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun u _ => by
      have h0 := (C_lvl ℓ).input_no_wires u _ v ((C_lvl ℓ).label_inputGate v)
      rw [h0]
      simp
  let C : ModCircuit m (TreeLeaves k) :=
    { numGates := Fintype.card V
      label := fun g => labelV (eV.symm g)
      wireMult := fun g₁ g₂ => wireMultV (eV.symm g₁) (eV.symm g₂)
      rank := fun g => rankV (eV.symm g)
      outputGate := eV (Sum.inr ⟨rootBlock, outNonIn⟩)
      rank_lt_of_wire := by
        intro g₁ g₂ hw
        change 0 < wireMultV (eV.symm g₁) (eV.symm g₂) at hw
        rcases h1 : eV.symm g₁ with x | ⟨b₁, u₁⟩ <;>
          rcases h2 : eV.symm g₂ with y | ⟨b₂, g₂⟩ <;>
          simp only [h1, h2] at hw ⊢
        · simp [wireMultV] at hw
        · simp only [wireMultV] at hw
          split_ifs at hw with h0 hanc <;> try exact absurd hw (Nat.not_lt_zero _)
          have hlt := (C_lvl b₂.level).gateDepth_lt_of_wire hw
          rw [hinp_depth0] at hlt
          dsimp only [rankV]
          omega
        · simp [wireMultV] at hw
        · simp only [wireMultV] at hw
          split_ifs at hw with heq hc hout <;> try exact absurd hw (Nat.not_lt_zero _)
          · cases g₂ with | mk g₂_val hg₂ =>
            subst heq
            dsimp only at hw
            have hlt := (C_lvl b₁.level).gateDepth_lt_of_wire hw
            dsimp only [rankV]
            omega
          · have hstep : b₁.level.val + 1 = b₂.level.val := Classical.choose hc
            have hgd1 : (C_lvl b₁.level).gateDepth u₁.1 ≤ 2 := by
              rw [hout]; exact hC_dep b₁.level
            have hlt2 := (C_lvl b₂.level).gateDepth_lt_of_wire hw
            rw [hinp_depth0] at hlt2
            dsimp only [rankV]
            omega
      input_no_wires := by
        intro g₁ g₂ x hlab
        change labelV (eV.symm g₂) = GateLabel.input x at hlab
        rcases h2 : eV.symm g₂ with y | ⟨b₂, g₂⟩
        · rcases h1 : eV.symm g₁ with x₁ | ⟨b₁, u₁⟩ <;> simp [wireMultV]
        · rw [h2] at hlab
          dsimp only [labelV] at hlab
          split at hlab
          · rename_i v hv; exact absurd ⟨v, hv⟩ g₂.2
          · cases hlab
      input_unique := by
        intro x
        refine ⟨eV (Sum.inl x), by simp [labelV], fun g hg => ?_⟩
        change labelV (eV.symm g) = GateLabel.input x at hg
        rcases h : eV.symm g with y | ⟨b, g'⟩
        · simp only [h, labelV] at hg
          have hyx : y = x := GateLabel.input.inj hg
          subst hyx
          exact (Equiv.symm_apply_eq eV).1 h
        · exfalso
          rw [h] at hg
          dsimp only [labelV] at hg
          split at hg
          · rename_i v hv; exact g'.2 ⟨v, hv⟩
          · cases hg }
  have hlabelV_mod : ∀ {b : TreeBlock k} {g : NonIn b.level} {R},
      (C_lvl b.level).label g.1 = GateLabel.mod R →
      labelV (Sum.inr ⟨b, g⟩) = GateLabel.mod R := by
    intro b g R hlab
    dsimp only [labelV]
    split
    · rename_i v hv; exact absurd ⟨v, hv⟩ g.2
    · rename_i R' hR'; rw [hlab] at hR'; exact congrArg GateLabel.mod (GateLabel.mod.inj hR'.symm)
  let subtreeAnd (b : TreeBlock k) (x : TreeLeaves k → Bool) : Bool :=
    decide (∀ y : TreeLeaves k, ancestor k ⟨b.level.val + 1, by omega⟩ y = b.parent → x y = true)
  let blockInput (x : TreeLeaves k → Bool) (b : TreeBlock k) (v : Fin (k b.level)) : Bool :=
    if hb0 : b.level.val = 0 then x (sampleLeaf hk b v)
    else subtreeAnd (childBlock b (Nat.pos_of_ne_zero hb0) v) x
  have hblockInput_and : ∀ x b, andFn (blockInput x b) = subtreeAnd b x := by
    intro x b
    rw [Bool.eq_iff_iff, andFn_eq_true_iff, hammingWeight_eq_card]
    dsimp only [subtreeAnd]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall, decide_eq_true_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hb0 : b.level.val = 0
    · constructor
      · intro hv y hy
        have hys : y = sampleLeaf hk b (y b.level) := by
          funext i
          by_cases hi0 : i.val = 0
          · have hi_eq : i = b.level := Fin.ext (by omega)
            subst hi_eq; rw [sampleLeaf_level]
          · have h1 : b.level.val + 1 ≤ i.val := by omega
            exact (congrFun hy ⟨i, h1⟩).trans
              (congrFun (sampleLeaf_ancestor hk b (y b.level)) ⟨i, h1⟩).symm
        rw [hys]
        simpa [blockInput, hb0] using hv (y b.level)
      · intro hy v
        simpa [blockInput, hb0] using hy (sampleLeaf hk b v) (sampleLeaf_ancestor hk b v)
    · constructor
      · intro hv y hy
        have hchild := hv (y b.level)
        simp only [blockInput, subtreeAnd, hb0, ↓reduceDIte, decide_eq_true_eq] at hchild
        apply hchild y
        funext ⟨i, hi⟩
        dsimp only [childBlock] at hi ⊢
        by_cases hi_eq : i = b.level
        · subst hi_eq; rw [ancestor_apply]; simp
        · have := Fin.val_ne_of_ne hi_eq
          rw [ancestor_apply]
          simp only [hi_eq, ↓reduceDIte]
          exact (ancestor_apply k ⟨b.level.val + 1, by omega⟩ y
            ⟨i, by dsimp only; omega⟩).symm.trans (congrFun hy ⟨i, by dsimp only; omega⟩)
      · intro hy v
        simp only [blockInput, subtreeAnd, hb0, ↓reduceDIte, decide_eq_true_eq]
        intro y hyc
        apply hy y
        funext ⟨i, hi⟩
        dsimp only at hi
        have hne : i ≠ b.level := fun heq => by subst heq; omega
        have hc_i := congrFun hyc ⟨i, by dsimp only [childBlock]; omega⟩
        rw [ancestor_apply] at hc_i
        simp only [childBlock, hne, ↓reduceDIte] at hc_i
        exact (ancestor_apply k ⟨b.level.val + 1, by omega⟩ y ⟨i, hi⟩).trans hc_i
  have h_wireSum : ∀ (W : V → ℕ) (b : TreeBlock k) (g : NonIn b.level),
      (∑ u : V, wireMultV u (Sum.inr ⟨b, g⟩) * W u) =
      (∑ u₁ : NonIn b.level, (C_lvl b.level).wireMult u₁.1 g.1 * W (Sum.inr ⟨b, u₁⟩)) +
      ∑ v : Fin (k b.level), (C_lvl b.level).wireMult ((C_lvl b.level).inputGate v) g.1 *
        (if hb0 : b.level.val = 0 then W (Sum.inl (sampleLeaf hk b v))
         else W (Sum.inr ⟨childBlock b (Nat.pos_of_ne_zero hb0) v,
           ⟨(C_lvl (childBlock b (Nat.pos_of_ne_zero hb0) v).level).outputGate,
             fun ⟨w, hw⟩ => hC_out _ w hw⟩⟩)) := by
    intro W b g
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    by_cases hb0 : b.level.val = 0
    · have h_in : (∑ y : TreeLeaves k, wireMultV (Sum.inl y) (Sum.inr ⟨b, g⟩) * W (Sum.inl y)) =
          ∑ v : Fin (k b.level),
            (C_lvl b.level).wireMult ((C_lvl b.level).inputGate v) g.1 *
              W (Sum.inl (sampleLeaf hk b v)) := by
        let eL := leafBlockEquiv hk b hb0
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun y : TreeLeaves k => ancestor k ⟨b.level.val + 1, by omega⟩ y = b.parent)]
        have h0_out : (∑ y : { y : TreeLeaves k //
            ¬ ancestor k ⟨b.level.val + 1, by omega⟩ y = b.parent },
            wireMultV (Sum.inl y.1) (Sum.inr ⟨b, g⟩) * W (Sum.inl y.1)) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            simp only [wireMultV, hb0, ↓reduceDIte, y.2, ↓reduceIte, zero_mul]
        rw [h0_out, add_zero]
        exact (Fintype.sum_equiv eL _ _ fun v => by
          dsimp only [eL, leafBlockEquiv, Equiv.coe_fn_mk, wireMultV]
          simp only [hb0, ↓reduceDIte, sampleLeaf_ancestor hk b v, ↓reduceIte,
            sampleLeaf_level]).symm
      have h_non : (∑ b₁ : TreeBlock k, ∑ u₁ : NonIn b₁.level,
          wireMultV (Sum.inr ⟨b₁, u₁⟩) (Sum.inr ⟨b, g⟩) * W (Sum.inr ⟨b₁, u₁⟩)) =
          ∑ u₁ : NonIn b.level, (C_lvl b.level).wireMult u₁.1 g.1 * W (Sum.inr ⟨b, u₁⟩) := by
        rw [Finset.sum_eq_single b]
        · exact Finset.sum_congr rfl fun u₁ _ => by simp only [wireMultV, ↓reduceDIte]
        · intro b₁ _ hb₁
          refine Finset.sum_eq_zero fun u₁ _ => ?_
          have hnc : ¬ IsChildBlock b₁ b := fun hc => by have := Classical.choose hc; omega
          simp only [wireMultV, hb₁, hnc, ↓reduceDIte, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ b) hmem
      rw [h_in, h_non, add_comm]
      exact congrArg _ (Finset.sum_congr rfl fun v _ => by simp only [hb0, ↓reduceDIte])
    · have hb_pos : 0 < b.level.val := Nat.pos_of_ne_zero hb0
      have h_in_0 : (∑ y : TreeLeaves k, wireMultV (Sum.inl y) (Sum.inr ⟨b, g⟩) * W (Sum.inl y)) =
          0 := Finset.sum_eq_zero fun y _ => by simp only [wireMultV, hb0, ↓reduceDIte, zero_mul]
      rw [h_in_0, zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      congr 1
      · exact Finset.sum_congr rfl fun u₁ _ => by simp only [wireMultV, ↓reduceDIte]
      · let cb := childBlock b hb_pos
        have hsub : Finset.univ.image cb ⊆ Finset.univ.erase b := by
          intro b₁ hb₁
          rcases Finset.mem_image.1 hb₁ with ⟨v, _, rfl⟩
          refine Finset.mem_erase.2 ⟨fun heq => ?_, Finset.mem_univ _⟩
          have hl := congrArg (fun tb : TreeBlock k => tb.level.val) heq
          have hlev := childBlock_level b hb_pos v
          dsimp only [cb] at hl; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun v₁ _ v₂ _ h => childBlock_injective b hb_pos h)]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hc := isChildBlock_childBlock b hb_pos v
          have hne : cb v ≠ b := fun heq => by
            have hl := congrArg (fun tb : TreeBlock k => tb.level.val) heq
            have hlev := childBlock_level b hb_pos v
            dsimp only [cb] at hl; omega
          let out₁ : NonIn (cb v).level :=
            ⟨(C_lvl (cb v).level).outputGate, fun ⟨w, hw⟩ => hC_out _ w hw⟩
          rw [Finset.sum_eq_single out₁]
          · simp only [wireMultV, cb, hne, hc, ↓reduceDIte, ↓reduceIte, out₁,
              childBlock_parent_self b hb_pos v, hb0]
          · intro u₁ _ hu₁
            have hu_ne : u₁.1 ≠ (C_lvl (cb v).level).outputGate := fun h => hu₁ (Subtype.ext h)
            simp only [wireMultV, cb, hne, hc, hu_ne, ↓reduceDIte, ↓reduceIte, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro b₁ hb₁_er hb₁_nim
          have hne := (Finset.mem_erase.1 hb₁_er).1
          have hnc : ¬ IsChildBlock b₁ b := fun hc => by
            rcases (isChildBlock_iff_childBlock b₁ b hb_pos).1 hc with ⟨v, rfl⟩
            exact hb₁_nim (Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩)
          exact Finset.sum_eq_zero fun u₁ _ => by
            simp only [wireMultV, hne, hnc, ↓reduceDIte, zero_mul]
  have heval_block : ∀ (x : TreeLeaves k → Bool) (ℓ : ℕ) (b : TreeBlock k)
      (hle : b.level.val ≤ ℓ) (g : NonIn b.level),
      C.evalGate x (eV (Sum.inr ⟨b, g⟩)) = (C_lvl b.level).evalGate (blockInput x b) g.1 := by
    intro x ℓ
    induction ℓ with
    | zero =>
      intro b hle g
      have hb0 : b.level.val = 0 := by omega
      suffices hrank : ∀ (d : ℕ) (g : NonIn b.level), (C_lvl b.level).rank g.1 ≤ d →
          C.evalGate x (eV (Sum.inr ⟨b, g⟩)) =
            (C_lvl b.level).evalGate (blockInput x b) g.1 from
        hrank ((C_lvl b.level).rank g.1) g le_rfl
      intro d
      induction d with
      | zero =>
        intro g hrd
        rcases hlab : (C_lvl b.level).label g.1 with v | R
        · exact absurd ⟨v, hlab⟩ g.2
        · have hlabC : C.label (eV (Sum.inr ⟨b, g⟩)) = GateLabel.mod R := by
            change labelV (eV.symm (eV (Sum.inr ⟨b, g⟩))) = _
            rw [eV.symm_apply_apply]; exact hlabelV_mod hlab
          rw [C.evalGate_mod x hlabC, (C_lvl b.level).evalGate_mod (blockInput x b) hlab]
          have hz1 : ∀ u, C.wireMult u (eV (Sum.inr ⟨b, g⟩)) = 0 := fun u => by
            change wireMultV (eV.symm u) (eV.symm (eV (Sum.inr ⟨b, g⟩))) = 0
            rw [eV.symm_apply_apply]
            rcases eV.symm u with y | ⟨b₁, u₁⟩
            · simp only [wireMultV, hb0, ↓reduceDIte]
              split_ifs with hanc
              · by_contra hne
                have hlt := (C_lvl b.level).rank_lt_of_wire _ g.1 (Nat.pos_of_ne_zero hne)
                omega
              · rfl
            · by_cases heq : b₁ = b
              · subst heq
                simp only [wireMultV, ↓reduceDIte]
                by_contra hne
                have hlt := (C_lvl b₁.level).rank_lt_of_wire _ g.1 (Nat.pos_of_ne_zero hne)
                omega
              · have hnc : ¬ IsChildBlock b₁ b := fun hc => by have := Classical.choose hc; omega
                simp only [wireMultV, heq, hnc, ↓reduceDIte]
          have hz2 : ∀ u, (C_lvl b.level).wireMult u g.1 = 0 := fun u => by
            by_contra hne
            have hlt := (C_lvl b.level).rank_lt_of_wire u g.1 (Nat.pos_of_ne_zero hne)
            omega
          simp [hz1, hz2]
      | succ d ih_d =>
        intro g hrd
        rcases hlab : (C_lvl b.level).label g.1 with v | R
        · exact absurd ⟨v, hlab⟩ g.2
        · have hlabC : C.label (eV (Sum.inr ⟨b, g⟩)) = GateLabel.mod R := by
            change labelV (eV.symm (eV (Sum.inr ⟨b, g⟩))) = _
            rw [eV.symm_apply_apply]; exact hlabelV_mod hlab
          rw [C.evalGate_mod x hlabC, (C_lvl b.level).evalGate_mod (blockInput x b) hlab]
          congr 2; congr 1
          have h_eqV :
              (∑ u : Fin C.numGates, C.wireMult u (eV (Sum.inr ⟨b, g⟩)) *
                if C.evalGate x u then 1 else 0) =
              ∑ u : V, wireMultV u (Sum.inr ⟨b, g⟩) *
                if C.evalGate x (eV u) then 1 else 0 :=
            Fintype.sum_equiv eV.symm _ _ fun u => by
              change wireMultV (eV.symm u) (eV.symm (eV (Sum.inr ⟨b, g⟩))) *
                (if C.evalGate x u then 1 else 0) = _
              rw [eV.symm_apply_apply, eV.apply_symm_apply]
          rw [h_eqV, h_wireSum (fun u => if C.evalGate x (eV u) then 1 else 0) b g]
          simp only [hb0, ↓reduceDIte]
          have h_non :
              (∑ u₁ : NonIn b.level, (C_lvl b.level).wireMult u₁.1 g.1 *
                if C.evalGate x (eV (Sum.inr ⟨b, u₁⟩)) then 1 else 0) =
              ∑ u₁ : NonIn b.level, (C_lvl b.level).wireMult u₁.1 g.1 *
                if (C_lvl b.level).evalGate (blockInput x b) u₁.1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            by_cases hw0 : (C_lvl b.level).wireMult u₁.1 g.1 = 0
            · simp [hw0]
            · have hlt := (C_lvl b.level).rank_lt_of_wire u₁.1 g.1 (Nat.pos_of_ne_zero hw0)
              rw [ih_d u₁ (by omega)]
          have h_in :
              (∑ v : Fin (k b.level), (C_lvl b.level).wireMult ((C_lvl b.level).inputGate v) g.1 *
                if C.evalGate x (eV (Sum.inl (sampleLeaf hk b v))) then 1 else 0) =
              ∑ v : Fin (k b.level), (C_lvl b.level).wireMult ((C_lvl b.level).inputGate v) g.1 *
                if (C_lvl b.level).evalGate (blockInput x b) ((C_lvl b.level).inputGate v)
                then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hinp : C.label (eV (Sum.inl (sampleLeaf hk b v))) =
                GateLabel.input (sampleLeaf hk b v) := by
              change labelV (eV.symm (eV (Sum.inl (sampleLeaf hk b v)))) = _
              rw [eV.symm_apply_apply]
            rw [C.evalGate_input x hinp,
              (C_lvl b.level).evalGate_inputGate (blockInput x b) v]
            simp only [blockInput, hb0, ↓reduceDIte]
          rw [h_non, h_in, ← Fintype.sum_subtype_add_sum_subtype (IsIn b.level)
            (fun u => (C_lvl b.level).wireMult u g.1 *
              if (C_lvl b.level).evalGate (blockInput x b) u then 1 else 0), add_comm]
          congr 1
          exact Fintype.sum_equiv (eIn_lvl b.level) _ _ fun v => rfl
    | succ ℓ ih_ℓ =>
      intro b hle g
      by_cases hbl : b.level.val ≤ ℓ
      · exact ih_ℓ b hbl g
      · have hbeq : b.level.val = ℓ + 1 := by omega
        have hb0_ne : ¬ b.level.val = 0 := by omega
        suffices hrank : ∀ (d : ℕ) (g : NonIn b.level), (C_lvl b.level).rank g.1 ≤ d →
            C.evalGate x (eV (Sum.inr ⟨b, g⟩)) =
              (C_lvl b.level).evalGate (blockInput x b) g.1 from
          hrank ((C_lvl b.level).rank g.1) g le_rfl
        intro d
        induction d with
        | zero =>
          intro g hrd
          rcases hlab : (C_lvl b.level).label g.1 with v | R
          · exact absurd ⟨v, hlab⟩ g.2
          · have hlabC : C.label (eV (Sum.inr ⟨b, g⟩)) = GateLabel.mod R := by
              change labelV (eV.symm (eV (Sum.inr ⟨b, g⟩))) = _
              rw [eV.symm_apply_apply]; exact hlabelV_mod hlab
            rw [C.evalGate_mod x hlabC, (C_lvl b.level).evalGate_mod (blockInput x b) hlab]
            have hz1 : ∀ u, C.wireMult u (eV (Sum.inr ⟨b, g⟩)) = 0 := fun u => by
              change wireMultV (eV.symm u) (eV.symm (eV (Sum.inr ⟨b, g⟩))) = 0
              rw [eV.symm_apply_apply]
              rcases eV.symm u with y | ⟨b₁, u₁⟩
              · simp only [wireMultV, hb0_ne, ↓reduceDIte]
              · simp only [wireMultV]
                split_ifs with heq hc hout
                · subst heq
                  by_contra hne
                  have hlt := (C_lvl b₁.level).rank_lt_of_wire _ g.1 (Nat.pos_of_ne_zero hne)
                  omega
                · by_contra hne
                  have hlt := (C_lvl b.level).rank_lt_of_wire _ g.1 (Nat.pos_of_ne_zero hne)
                  omega
                · rfl
                · rfl
            have hz2 : ∀ u, (C_lvl b.level).wireMult u g.1 = 0 := fun u => by
              by_contra hne
              have hlt := (C_lvl b.level).rank_lt_of_wire u g.1 (Nat.pos_of_ne_zero hne)
              omega
            simp [hz1, hz2]
        | succ d ih_d =>
          intro g hrd
          rcases hlab : (C_lvl b.level).label g.1 with v | R
          · exact absurd ⟨v, hlab⟩ g.2
          · have hlabC : C.label (eV (Sum.inr ⟨b, g⟩)) = GateLabel.mod R := by
              change labelV (eV.symm (eV (Sum.inr ⟨b, g⟩))) = _
              rw [eV.symm_apply_apply]; exact hlabelV_mod hlab
            rw [C.evalGate_mod x hlabC, (C_lvl b.level).evalGate_mod (blockInput x b) hlab]
            congr 2; congr 1
            have h_eqV :
                (∑ u : Fin C.numGates, C.wireMult u (eV (Sum.inr ⟨b, g⟩)) *
                  if C.evalGate x u then 1 else 0) =
                ∑ u : V, wireMultV u (Sum.inr ⟨b, g⟩) *
                  if C.evalGate x (eV u) then 1 else 0 :=
              Fintype.sum_equiv eV.symm _ _ fun u => by
                change wireMultV (eV.symm u) (eV.symm (eV (Sum.inr ⟨b, g⟩))) *
                  (if C.evalGate x u then 1 else 0) = _
                rw [eV.symm_apply_apply, eV.apply_symm_apply]
            rw [h_eqV, h_wireSum (fun u => if C.evalGate x (eV u) then 1 else 0) b g]
            have h_non :
                (∑ u₁ : NonIn b.level, (C_lvl b.level).wireMult u₁.1 g.1 *
                  if C.evalGate x (eV (Sum.inr ⟨b, u₁⟩)) then 1 else 0) =
                ∑ u₁ : NonIn b.level, (C_lvl b.level).wireMult u₁.1 g.1 *
                  if (C_lvl b.level).evalGate (blockInput x b) u₁.1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              by_cases hw0 : (C_lvl b.level).wireMult u₁.1 g.1 = 0
              · simp [hw0]
              · have hlt := (C_lvl b.level).rank_lt_of_wire u₁.1 g.1 (Nat.pos_of_ne_zero hw0)
                rw [ih_d u₁ (by omega)]
            have h_in :
                (∑ v : Fin (k b.level), (C_lvl b.level).wireMult ((C_lvl b.level).inputGate v) g.1 *
                  (if hb0' : b.level.val = 0 then
                    if C.evalGate x (eV (Sum.inl (sampleLeaf hk b v))) then 1 else 0
                  else
                    if C.evalGate x (eV (Sum.inr ⟨childBlock b (Nat.pos_of_ne_zero hb0') v,
                      ⟨(C_lvl (childBlock b (Nat.pos_of_ne_zero hb0') v).level).outputGate,
                        fun ⟨w, hw⟩ => hC_out _ w hw⟩⟩)) then 1 else 0)) =
                ∑ v : Fin (k b.level), (C_lvl b.level).wireMult ((C_lvl b.level).inputGate v) g.1 *
                  if (C_lvl b.level).evalGate (blockInput x b) ((C_lvl b.level).inputGate v)
                  then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp only [hb0_ne, ↓reduceDIte, (C_lvl b.level).evalGate_inputGate (blockInput x b) v]
              have hlev_le : (childBlock b (Nat.pos_of_ne_zero hb0_ne) v).level.val ≤ ℓ := by
                have := childBlock_level b (Nat.pos_of_ne_zero hb0_ne) v; omega
              have h_ih := ih_ℓ (childBlock b (Nat.pos_of_ne_zero hb0_ne) v) hlev_le
                ⟨(C_lvl _).outputGate, fun ⟨w, hw⟩ => hC_out _ w hw⟩
              rw [h_ih]
              have hcomp₁ : (C_lvl _).evalGate (blockInput x (childBlock b
                  (Nat.pos_of_ne_zero hb0_ne) v)) (C_lvl _).outputGate =
                  subtreeAnd (childBlock b (Nat.pos_of_ne_zero hb0_ne) v) x := by
                change (C_lvl _).eval _ = _
                rw [hC_comp _, hblockInput_and]
              rw [hcomp₁]
              simp only [blockInput, hb0_ne, ↓reduceDIte]
            rw [h_non, h_in, ← Fintype.sum_subtype_add_sum_subtype (IsIn b.level)
              (fun u => (C_lvl b.level).wireMult u g.1 *
                if (C_lvl b.level).evalGate (blockInput x b) u then 1 else 0), add_comm]
            congr 1
            exact Fintype.sum_equiv (eIn_lvl b.level) _ _ fun v => rfl
  have hdep_C : C.depth ≤ 2 * h := by
    change C.gateDepth C.outputGate ≤ 2 * h
    calc C.gateDepth C.outputGate
        ≤ C.rank C.outputGate := block_gateDepth_le_rank C C.outputGate
      _ = 2 * (h - 1) + (C_lvl rootLevel).gateDepth (C_lvl rootLevel).outputGate := by
          simp [C, rankV, rootBlock, rootLevel, outNonIn]
      _ ≤ 2 * (h - 1) + 2 := Nat.add_le_add_left (hC_dep rootLevel) _
      _ = 2 * h := by omega
  have hcomp_C : C.Computes andFn := by
    intro x
    change C.evalGate x (eV (Sum.inr ⟨rootBlock, outNonIn⟩)) = andFn x
    rw [heval_block x (h - 1) rootBlock le_rfl outNonIn]
    change (C_lvl rootLevel).eval (blockInput x rootBlock) = _
    rw [hC_comp rootLevel, hblockInput_and]
    dsimp only [subtreeAnd]
    have hanc_all : ∀ y : TreeLeaves k,
        ancestor k ⟨rootBlock.level.val + 1, by omega⟩ y = rootBlock.parent := by
      intro y
      funext ⟨i, hi⟩
      exfalso
      have := i.isLt
      dsimp only at hi
      have : rootBlock.level.val + 1 = h := by simp [rootBlock, rootLevel]; omega
      omega
    rw [Bool.eq_iff_iff, andFn_eq_true_iff, decide_eq_true_eq, hammingWeight_eq_card]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hy y => hy y (hanc_all y), fun hy y _ => hy y⟩
  have hsym_C : C.IsSymmetric (treeAut k) := by
    let autFor (π : treeAut k) (b : TreeBlock k) : (C_lvl b.level).Aut :=
      Classical.choose (hC_sym b.level (Subgroup.mem_top (actBlockElem hk π b)))
    have hautFor_act : ∀ π b,
        (C_lvl b.level).actionHom (autFor π b) = actBlockElem hk π b := fun π b =>
      Classical.choose_spec (hC_sym b.level (Subgroup.mem_top (actBlockElem hk π b)))
    let actNonIn (π : treeAut k) (b : TreeBlock k) (g : NonIn b.level) : NonIn b.level :=
      ⟨(autFor π b).1 g.1, fun ⟨v, hv⟩ =>
        g.2 (((C_lvl b.level).mem_Aut.1 (autFor π b).2).2.2.2 g.1 |>.2 ⟨v, hv⟩)⟩
    let actNonInInv (π : treeAut k) (b : TreeBlock k) (g : NonIn b.level) : NonIn b.level :=
      ⟨((autFor π (actBlock hk π⁻¹ b))⁻¹).1 g.1, fun ⟨v, hv⟩ =>
        g.2 (((C_lvl b.level).mem_Aut.1 (autFor π (actBlock hk π⁻¹ b))⁻¹.2).2.2.2 g.1 |>.2
          ⟨v, hv⟩)⟩
    let actV (π : treeAut k) : Equiv.Perm V :=
      { toFun := fun v => match v with
          | Sum.inl x => Sum.inl (π.1 x)
          | Sum.inr ⟨b, g⟩ =>
              Sum.inr ⟨actBlock hk π b, actNonIn π b g⟩
        invFun := fun v => match v with
          | Sum.inl x => Sum.inl (π.1⁻¹ x)
          | Sum.inr ⟨b, g⟩ =>
              Sum.inr ⟨actBlock hk π⁻¹ b, actNonInInv π b g⟩
        left_inv := fun v => by
          rcases v with x | ⟨⟨l, p⟩, g⟩
          · simp
          · have hb_eq : actBlock hk π⁻¹ (actBlock hk π ⟨l, p⟩) = ⟨l, p⟩ := by
              rw [← actBlock_mul hk π⁻¹ π ⟨l, p⟩, inv_mul_cancel, actBlock_one hk ⟨l, p⟩]
            refine congrArg Sum.inr ?_
            have h_eq : ∀ {p₁ p₂ : TreeNode k ⟨l.val + 1, by omega⟩} {g₁ g₂ : NonIn l},
                (⟨l, p₁⟩ : TreeBlock k) = ⟨l, p₂⟩ → g₁.1 = g₂.1 →
                (⟨⟨l, p₁⟩, g₁⟩ : Σ b : TreeBlock k, NonIn b.level) = ⟨⟨l, p₂⟩, g₂⟩ := by
              intro p₁ p₂ g₁ g₂ hb hg
              injection hb with _ hp
              subst hp
              exact congrArg (fun g' => (⟨⟨l, p₁⟩, g'⟩ : Σ b : TreeBlock k, NonIn b.level))
                (Subtype.ext hg)
            refine h_eq hb_eq ?_
            dsimp only [actNonInInv, actNonIn]
            have hcancel : ∀ (p' : TreeNode k ⟨l.val + 1, by omega⟩),
                (⟨l, p'⟩ : TreeBlock k) = ⟨l, p⟩ →
                ((autFor π ⟨l, p'⟩)⁻¹).1 ((autFor π ⟨l, p⟩).1 g.1) = g.1 := by
              intro p' hp'
              injection hp' with _ hpeq
              subst hpeq
              exact Equiv.symm_apply_apply (autFor π ⟨l, p'⟩).1 g.1
            exact hcancel (actBlock hk π⁻¹ (actBlock hk π ⟨l, p⟩)).parent hb_eq
        right_inv := fun v => by
          rcases v with x | ⟨⟨l, p⟩, g⟩
          · simp
          · have hb_eq : actBlock hk π (actBlock hk π⁻¹ ⟨l, p⟩) = ⟨l, p⟩ := by
              rw [← actBlock_mul hk π π⁻¹ ⟨l, p⟩, mul_inv_cancel, actBlock_one hk ⟨l, p⟩]
            refine congrArg Sum.inr ?_
            have h_eq : ∀ {p₁ p₂ : TreeNode k ⟨l.val + 1, by omega⟩} {g₁ g₂ : NonIn l},
                (⟨l, p₁⟩ : TreeBlock k) = ⟨l, p₂⟩ → g₁.1 = g₂.1 →
                (⟨⟨l, p₁⟩, g₁⟩ : Σ b : TreeBlock k, NonIn b.level) = ⟨⟨l, p₂⟩, g₂⟩ := by
              intro p₁ p₂ g₁ g₂ hb hg
              injection hb with _ hp
              subst hp
              exact congrArg (fun g' => (⟨⟨l, p₁⟩, g'⟩ : Σ b : TreeBlock k, NonIn b.level))
                (Subtype.ext hg)
            refine h_eq hb_eq ?_
            dsimp only [actNonIn, actNonInInv]
            exact Equiv.apply_symm_apply (autFor π (actBlock hk π⁻¹ ⟨l, p⟩)).1 g.1 }
    have hact_root : ∀ π : treeAut k, actBlock hk π rootBlock = rootBlock := fun π => by
      refine treeBlock_ext (actBlock_level hk π rootBlock) fun i hi => ?_
      exfalso
      have := i.isLt
      rw [actBlock_level] at hi
      have : rootBlock.level.val + 1 = h := by simp [rootBlock, rootLevel]; omega
      omega
    have hσ_aut : ∀ π : treeAut k,
        C.IsAut (eV.symm.trans ((actV π).trans eV)) := by
      intro π
      let σ := eV.symm.trans ((actV π).trans eV)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [σ, Equiv.trans_apply, C]
        rw [eV.symm_apply_apply]
        dsimp only [actV, Equiv.coe_fn_mk]
        congr 1
        refine congrArg Sum.inr ?_
        have h_eq : ∀ {p₁ p₂ : TreeNode k ⟨rootLevel.val + 1, by omega⟩}
            {g₁ g₂ : NonIn rootLevel},
            (⟨rootLevel, p₁⟩ : TreeBlock k) = ⟨rootLevel, p₂⟩ → g₁.1 = g₂.1 →
            (⟨⟨rootLevel, p₁⟩, g₁⟩ : Σ b : TreeBlock k, NonIn b.level) =
              ⟨⟨rootLevel, p₂⟩, g₂⟩ := by
          intro p₁ p₂ g₁ g₂ hb hg
          injection hb with _ hp
          subst hp
          exact congrArg (fun g' => (⟨⟨rootLevel, p₁⟩, g'⟩ : Σ b : TreeBlock k, NonIn b.level))
            (Subtype.ext hg)
        exact h_eq (hact_root π)
          ((C_lvl rootLevel).mem_Aut.1 (autFor π rootBlock).2).1
      · intro u v
        change wireMultV (eV.symm (σ u)) (eV.symm (σ v)) = wireMultV (eV.symm u) (eV.symm v)
        have hsu : eV.symm (σ u) = actV π (eV.symm u) := by simp [σ]
        have hsv : eV.symm (σ v) = actV π (eV.symm v) := by simp [σ]
        rw [hsu, hsv]
        rcases eV.symm u with x | ⟨b₁, u₁⟩ <;> rcases eV.symm v with y | ⟨b₂, g₂⟩
        · rfl
        · dsimp only [actV, Equiv.coe_fn_mk, wireMultV]
          by_cases h0 : b₂.level.val = 0
          · have h0' : (actBlock hk π b₂).level.val = 0 := h0
            simp only [h0, h0', ↓reduceDIte]
            have hanc_iff :
                ancestor k ⟨b₂.level.val + 1, by omega⟩ (π.1 x) = (actBlock hk π b₂).parent ↔
                ancestor k ⟨b₂.level.val + 1, by omega⟩ x = b₂.parent := by
              constructor
              · intro h
                have h2 := (π.2 ⟨b₂.level.val + 1, by omega⟩ x
                  (sampleLeaf hk b₂ ⟨0, hk b₂.level⟩)).2 h
                exact h2.trans (sampleLeaf_ancestor hk b₂ ⟨0, hk b₂.level⟩)
              · intro h; exact actBlock_parent_eq hk π b₂ h
            by_cases hanc : ancestor k ⟨b₂.level.val + 1, by omega⟩ x = b₂.parent
            · have hanc' : ancestor k ⟨(actBlock hk π b₂).level.val + 1, by omega⟩ (π.1 x) =
                  (actBlock hk π b₂).parent := hanc_iff.2 hanc
              simp only [hanc, hanc', ↓reduceIte, actNonIn]
              have hin : (C_lvl b₂.level).inputGate ((π.1 x) b₂.level) =
                  (autFor π b₂).1 ((C_lvl b₂.level).inputGate (x b₂.level)) := by
                rw [actBlockElem_apply_of_mem hk π b₂ hanc, ← hautFor_act π b₂,
                  (C_lvl b₂.level).actionHom_inputGate]
              change (C_lvl b₂.level).wireMult
                ((C_lvl b₂.level).inputGate ((π.1 x) b₂.level)) ((autFor π b₂).1 g₂.1) = _
              rw [hin]
              exact ((C_lvl b₂.level).mem_Aut.1 (autFor π b₂).2).2.1 _ _
            · have hanc' : ancestor k ⟨(actBlock hk π b₂).level.val + 1, by omega⟩ (π.1 x) ≠
                  (actBlock hk π b₂).parent := fun h => hanc (hanc_iff.1 h)
              simp only [hanc, hanc', ↓reduceIte]
          · have h0' : ¬ (actBlock hk π b₂).level.val = 0 := h0
            simp only [h0, h0', ↓reduceDIte]
        · rfl
        · dsimp only [actV, Equiv.coe_fn_mk, wireMultV]
          by_cases heq : b₁ = b₂
          · subst heq
            simp only [↓reduceDIte, actNonIn]
            exact ((C_lvl b₁.level).mem_Aut.1 (autFor π b₁).2).2.1 u₁.1 g₂.1
          · have heq' : actBlock hk π b₁ ≠ actBlock hk π b₂ := fun h =>
              heq (actBlock_injective hk π h)
            simp only [heq, heq', ↓reduceDIte]
            by_cases hc : IsChildBlock b₁ b₂
            · have hc' : IsChildBlock (actBlock hk π b₁) (actBlock hk π b₂) :=
                (isChildBlock_actBlock_iff hk π b₁ b₂).2 hc
              simp only [hc, hc', ↓reduceDIte, actNonIn]
              have hstep : b₁.level.val + 1 = b₂.level.val := Classical.choose hc
              have hsanc : ancestor k ⟨b₂.level.val + 1, by omega⟩
                  (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩) = b₂.parent := by
                funext x
                rcases x with ⟨i, hi⟩
                have hpar := (Classical.choose_spec hc) i hi
                have hsa := congrFun (sampleLeaf_ancestor hk b₁ ⟨0, hk b₁.level⟩)
                  ⟨i, by dsimp only at hi ⊢; omega⟩
                exact hsa.trans hpar.symm
              have hpar_eq :
                  (actBlock hk π b₁).parent ⟨(actBlock hk π b₂).level,
                    Nat.le_of_eq (Classical.choose hc')⟩ =
                  actBlockElem hk π b₂ (b₁.parent ⟨b₂.level, Nat.le_of_eq hstep⟩) := by
                have ha1 : (actBlock hk π b₁).parent ⟨(actBlock hk π b₂).level,
                      Nat.le_of_eq (Classical.choose hc')⟩ =
                    (π.1 (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩)) b₂.level := rfl
                have ha2 := actBlockElem_apply_of_mem hk π b₂ hsanc
                have ha3 : (sampleLeaf hk b₁ ⟨0, hk b₁.level⟩) b₂.level =
                    b₁.parent ⟨b₂.level, Nat.le_of_eq hstep⟩ :=
                  congrFun (sampleLeaf_ancestor hk b₁ ⟨0, hk b₁.level⟩)
                    ⟨b₂.level, Nat.le_of_eq hstep⟩
                rw [ha1, ha2, ha3]
              have hin :
                  (C_lvl (actBlock hk π b₂).level).inputGate
                    ((actBlock hk π b₁).parent ⟨(actBlock hk π b₂).level,
                      Nat.le_of_eq (Classical.choose hc')⟩) =
                  (autFor π b₂).1 ((C_lvl b₂.level).inputGate
                    (b₁.parent ⟨b₂.level, Nat.le_of_eq hstep⟩)) := by
                change (C_lvl b₂.level).inputGate _ = _
                rw [hpar_eq, ← hautFor_act π b₂, (C_lvl b₂.level).actionHom_inputGate]
              have hout_iff : (autFor π b₁).1 u₁.1 = (C_lvl (actBlock hk π b₁).level).outputGate ↔
                  u₁.1 = (C_lvl b₁.level).outputGate := by
                have hfix := ((C_lvl b₁.level).mem_Aut.1 (autFor π b₁).2).1
                constructor
                · intro h; apply (autFor π b₁).1.injective; exact h.trans hfix.symm
                · intro h; exact (congrArg (autFor π b₁).1 h).trans hfix
              apply ite_congr (propext hout_iff)
              · intro _
                change (C_lvl b₂.level).wireMult _ ((autFor π b₂).1 g₂.1) = _
                rw [hin]
                exact ((C_lvl b₂.level).mem_Aut.1 (autFor π b₂).2).2.1 _ _
              · intro _; rfl
            · have hc' : ¬ IsChildBlock (actBlock hk π b₁) (actBlock hk π b₂) := fun h =>
                hc ((isChildBlock_actBlock_iff hk π b₁ b₂).1 h)
              simp only [hc, hc', ↓reduceDIte]
      · intro g R hg
        change labelV (eV.symm (σ g)) = GateLabel.mod R
        change labelV (eV.symm g) = GateLabel.mod R at hg
        have hsg : eV.symm (σ g) = actV π (eV.symm g) := by simp [σ]
        rw [hsg]
        rcases hg_eq : eV.symm g with x | ⟨b, g'⟩
        · rw [hg_eq] at hg; simp [labelV] at hg
        · rw [hg_eq] at hg
          rcases hlab : (C_lvl b.level).label g'.1 with v | R'
          · exact absurd ⟨v, hlab⟩ g'.2
          · rw [hlabelV_mod hlab] at hg
            have hR : R' = R := GateLabel.mod.inj hg
            subst hR
            dsimp only [actV, Equiv.coe_fn_mk]
            exact hlabelV_mod (((C_lvl b.level).mem_Aut.1 (autFor π b).2).2.2.1 g'.1 R' hlab)
      · intro g
        change (∃ x, labelV (eV.symm g) = GateLabel.input x) ↔
          (∃ x, labelV (eV.symm (σ g)) = GateLabel.input x)
        have hsg : eV.symm (σ g) = actV π (eV.symm g) := by simp [σ]
        rw [hsg]
        rcases eV.symm g with x | ⟨b, g'⟩
        · exact ⟨fun _ => ⟨π.1 x, rfl⟩, fun _ => ⟨x, rfl⟩⟩
        · constructor
          · rintro ⟨x, hx⟩
            dsimp only [labelV] at hx
            split at hx
            · rename_i v hv; exact absurd ⟨v, hv⟩ g'.2
            · cases hx
          · rintro ⟨x, hx⟩
            dsimp only [actV, Equiv.coe_fn_mk, labelV] at hx
            split at hx
            · rename_i v hv; exact absurd ⟨v, hv⟩ (actNonIn π b g').2
            · cases hx
    intro π hπ
    let πSub : treeAut k := ⟨π, hπ⟩
    refine ⟨⟨eV.symm.trans ((actV πSub).trans eV), hσ_aut πSub⟩, ?_⟩
    apply Equiv.Perm.ext; intro x
    apply C.inputGate_injective
    rw [← C.actionHom_inputGate]
    have hx1 : C.inputGate x = eV (Sum.inl x) :=
      (C.eq_inputGate_of_label (g := eV (Sum.inl x)) (by simp [C, labelV])).symm
    have hx2 : C.inputGate (π x) = eV (Sum.inl (π x)) :=
      (C.eq_inputGate_of_label (g := eV (Sum.inl (π x))) (by simp [C, labelV])).symm
    rw [hx1, hx2]
    change eV (actV πSub (eV.symm (eV (Sum.inl x)))) = _
    rw [eV.symm_apply_apply]
    rfl
  have hng_C : C.numGates ≤ n + (h * n) * ((kMax + 1) * (r + 1) * (T + 1)) + 1 := by
    change Fintype.card V ≤ _
    simp only [V, Fintype.card_sum, Fintype.card_sigma]
    have hsum : (∑ b : TreeBlock k, Fintype.card (NonIn b.level)) ≤
        (h * n) * ((kMax + 1) * (r + 1) * (T + 1)) := by
      calc (∑ b : TreeBlock k, Fintype.card (NonIn b.level))
          ≤ ∑ b : TreeBlock k, (C_lvl b.level).numGates :=
            Finset.sum_le_sum fun b _ =>
              (Fintype.card_subtype_le (fun g => ¬ IsIn b.level g)).trans_eq (Fintype.card_fin _)
        _ ≤ ∑ _b : TreeBlock k, ((kMax + 1) * (r + 1) * (T + 1)) :=
            Finset.sum_le_sum fun b _ => hC_ng b.level
        _ = Fintype.card (TreeBlock k) * ((kMax + 1) * (r + 1) * (T + 1)) := by simp
        _ ≤ (h * n) * ((kMax + 1) * (r + 1) * (T + 1)) :=
            Nat.mul_le_mul_right _ (card_treeBlock_le hk)
    omega
  have hnw_C : C.numWires ≤ ∑ b : TreeBlock k, (C_lvl b.level).numWires := by
    change (∑ u : Fin C.numGates, ∑ v : Fin C.numGates, C.wireMult u v) ≤ _
    have h_eqV :
        (∑ u : Fin C.numGates, ∑ v : Fin C.numGates, C.wireMult u v) =
        ∑ v : V, ∑ u : V, wireMultV u v := by
      rw [Fintype.sum_equiv eV.symm _ (fun u => ∑ v : Fin C.numGates, wireMultV u (eV.symm v))
        (fun _ => rfl)]
      rw [Finset.sum_comm]
      exact Fintype.sum_equiv eV.symm _ (fun v => ∑ u : V, wireMultV u v) (fun _ => rfl)
    rw [h_eqV, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h_inl_0 : ∑ y : TreeLeaves k, ∑ u : V, wireMultV u (Sum.inl y) = 0 :=
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ => by
        rcases u with x | ⟨b₁, u₁⟩ <;> rfl
    rw [h_inl_0, zero_add]
    refine Finset.sum_le_sum fun b _ => ?_
    have h_per_g : ∀ g : NonIn b.level,
        (∑ u : V, wireMultV u (Sum.inr ⟨b, g⟩)) =
        ∑ u : Fin (C_lvl b.level).numGates, (C_lvl b.level).wireMult u g.1 := by
      intro g
      have hs := h_wireSum (fun _ => 1) b g
      simp only [mul_one, dite_eq_ite, ite_self] at hs
      rw [hs, ← Fintype.sum_subtype_add_sum_subtype (IsIn b.level)
        (fun u => (C_lvl b.level).wireMult u g.1), add_comm]
      congr 1
      exact Fintype.sum_equiv (eIn_lvl b.level) _ _ fun v => rfl
    simp_rw [h_per_g]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Fintype.sum_subtype_add_sum_subtype (IsIn b.level)
      (fun g => (C_lvl b.level).wireMult u g)]
    exact Nat.le_add_left _ _
  have hnw_bound : C.numWires ≤ (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) := by
    calc C.numWires
        ≤ ∑ b : TreeBlock k, (C_lvl b.level).numWires := hnw_C
      _ ≤ ∑ b : TreeBlock k, (C_lvl b.level).size :=
          Finset.sum_le_sum fun b _ => Nat.le_add_left _ _
      _ ≤ ∑ _b : TreeBlock k, ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) :=
          Finset.sum_le_sum fun b _ => hC_sz b.level
      _ = Fintype.card (TreeBlock k) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) := by simp
      _ ≤ (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) :=
          Nat.mul_le_mul_right _ (card_treeBlock_le hk)
  have hsz_C : C.size ≤ (n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) * 2) := by
    change C.numGates + C.numWires ≤ _
    have hmul : (kMax + 1) * (r + 1) * (T + 1) ≤
        (kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by
      have h2m : 1 ≤ 2 * m + 1 := by omega
      calc (kMax + 1) * (r + 1) * (T + 1)
          = (kMax + 1) * (r + 1) * 1 * (T + 1) := by ring
        _ ≤ (kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by gcongr
    have hng' : C.numGates ≤
      (n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) := by
      calc C.numGates
          ≤ n + (h * n) * ((kMax + 1) * (r + 1) * (T + 1)) + 1 := hng_C
        _ ≤ (n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) := by
            have := Nat.mul_le_mul_left (h * n) hmul
            omega
    calc C.numGates + C.numWires
        ≤ ((n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1))) +
            (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1)) :=
          Nat.add_le_add hng' hnw_bound
      _ = (n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) * 2) := by ring
  exact ⟨C, hdep_C, hsym_C, hcomp_C, hng_C, hsz_C⟩

/-- **Theorem 24**: For fixed `m` with `r ≥ 2` distinct prime factors and depth `h ≥ 1`, every
`k : Fin h → ℕ` with `∀ i, 0 < k i` and `k_max = max_i k_i ≥ 2` admits an
`Aut(T_n^k)`-symmetric `MOD_m`-circuit computing `AND_n` of depth `≤ 2h` and size at most
`exp(c * k_max^{1/r} * log k_max)` (`2^{O(k_max^{1/r} log k_max)}`), where `c` depends only on
`m` and `h` (uniform across all `k`). -/
theorem theorem_24_block_upper_bound {m h : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : Fin h → ℕ), (∀ i, 0 < k i) →
      let kMax := (Finset.univ : Finset (Fin h)).sup k
      ∃ C : ModCircuit m (TreeLeaves k),
        C.depth ≤ 2 * h ∧
        C.IsSymmetric (treeAut k) ∧
        C.Computes andFn ∧
        (2 ≤ kMax →
          (C.numGates : ℝ) ≤
            Real.exp (c * (kMax : ℝ) ^ (1 / (m.primeFactors.card : ℝ)) * Real.log kMax) ∧
          (C.size : ℝ) ≤
            Real.exp (c * (kMax : ℝ) ^ (1 / (m.primeFactors.card : ℝ)) * Real.log kMax)) := by
  let r := m.primeFactors.card
  refine ⟨14 * (m : ℝ) * (r : ℝ) + 4 * (h : ℝ), by positivity, fun k hk => ?_⟩
  intro kMax
  obtain ⟨C, hdep, hsym, hcomp, _, hsz⟩ :=
    theorem_24_block_upper_bound_explicit hm hr hk
  refine ⟨C, hdep, hsym, hcomp, fun hkMax2 => ?_⟩
  let n := Fintype.card (TreeLeaves k)
  let K := minRootUpper kMax r (by omega)
  let Q := m * K
  let T := Q * kMax ^ Q * 2 ^ Q * (2 * m)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hk_pos : (0 : ℝ) < kMax := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log kMax :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hkMax2)
  have hlogk_pos : 0 < Real.log kMax := lt_of_lt_of_le hlog2_pos hlog_ge
  have hk1r_ge1 : (1 : ℝ) ≤ (kMax : ℝ) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ kMax by omega)) (by positivity)
  have hn_le : n ≤ kMax ^ h := by
    dsimp only [n]
    rw [card_treeLeaves]
    calc ∏ i : Fin h, k i ≤ ∏ _i : Fin h, kMax :=
          Finset.prod_le_prod fun i _ => Finset.le_sup (Finset.mem_univ i)
      _ = kMax ^ h := by simp
  have hK_pred_le : (K - 1 : ℕ) ^ r ≤ kMax := pred_minRootUpper_pow_le (by omega)
  have hK_real_le : (K : ℝ) ≤ 2 * (kMax : ℝ) ^ (1 / (r : ℝ)) := by
    have hpow_r : ((K - 1 : ℕ) : ℝ) ^ (r : ℝ) ≤ (kMax : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hK_pred_le
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (kMax : ℝ) ^ (1 / (r : ℝ)) := by
      calc ((K - 1 : ℕ) : ℝ)
          = (((K - 1 : ℕ) : ℝ) ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        _ ≤ (kMax : ℝ) ^ (1 / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow_r (by positivity)
    have hK_pos : 1 ≤ K := minRootUpper_pos (by omega)
    have hK_cast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    linarith
  have hQ_real_le : (Q : ℝ) ≤ 2 * (m : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) := by
    dsimp only [Q]; push_cast
    calc (m : ℝ) * (K : ℝ)
        ≤ (m : ℝ) * (2 * (kMax : ℝ) ^ (1 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_real_le (Nat.cast_nonneg _)
      _ = 2 * (m : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) := by ring
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m = 1 := by omega
    rw [hm1] at hr; simp at hr
  have hm_le_exp : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  have hr_le_exp : (r : ℝ) ≤ Real.exp (r : ℝ) := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hh_le_exp : (h : ℝ) ≤ Real.exp (h : ℝ) := by linarith [Real.add_one_le_exp (h : ℝ)]
  have h1_le_T : 1 ≤ T := by
    dsimp only [T]
    have h1 : 1 ≤ Q := Nat.mul_pos hm (minRootUpper_pos (by omega))
    have h2 : 1 ≤ kMax ^ Q := Nat.one_le_pow Q kMax (by omega)
    have h3 : 1 ≤ 2 ^ Q := Nat.one_le_pow Q 2 (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) (by omega)
  have hn_pos : 1 ≤ n := by
    dsimp only [n]
    rw [card_treeLeaves]
    exact Finset.prod_pos fun i _ => hk i
  have hsz_nat : C.size ≤
      (h + 1) * (kMax ^ h) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) := by
    have h2_le_big : 1 ≤ (kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have h1 : n + 1 ≤ kMax ^ h * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) := by
      have hk_h : 1 ≤ kMax ^ h := Nat.one_le_pow h kMax (by omega)
      calc n + 1 ≤ kMax ^ h + kMax ^ h := Nat.add_le_add hn_le hk_h
        _ = kMax ^ h * (1 * 2) := by ring
        _ ≤ kMax ^ h * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 h2_le_big)
    have h2 : h * n * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) * 2) ≤
        h * (kMax ^ h) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) := by
      gcongr
      omega
    calc C.size
        ≤ (n + 1) + (h * n) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (T + 1) * 2) := hsz
      _ ≤ kMax ^ h * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) +
            h * (kMax ^ h) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) :=
          Nat.add_le_add h1 h2
      _ = (h + 1) * (kMax ^ h) * ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) := by ring
  have h_prod_bound : (C.size : ℝ) ≤
      Real.exp ((14 * (m : ℝ) * (r : ℝ) + 4 * (h : ℝ)) *
        (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax) := by
    have hsz_r : (C.size : ℝ) ≤
        ((h : ℝ) + 1) * (kMax : ℝ) ^ (h : ℝ) *
          (((kMax : ℝ) + 1) * ((r : ℝ) + 1) * (2 * (m : ℝ) + 1) *
            (2 * ((Q : ℝ) * (kMax : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) * 2) := by
      have hcast : (((h + 1) * (kMax ^ h) *
          ((kMax + 1) * (r + 1) * (2 * m + 1) * (2 * T) * 2) : ℕ) : ℝ) =
          ((h : ℝ) + 1) * (kMax : ℝ) ^ (h : ℝ) *
            (((kMax : ℝ) + 1) * ((r : ℝ) + 1) * (2 * (m : ℝ) + 1) *
              (2 * ((Q : ℝ) * (kMax : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) * 2) := by
        dsimp only [T]
        push_cast
        rw [← Real.rpow_natCast (kMax : ℝ) h, ← Real.rpow_natCast (kMax : ℝ) Q,
          ← Real.rpow_natCast (2 : ℝ) Q]
      rw [← hcast]
      exact_mod_cast hsz_nat
    have hk_exp : (kMax : ℝ) ≤ Real.exp (Real.log kMax) := by rw [Real.exp_log hk_pos]
    have hkh_exp : (kMax : ℝ) ^ (h : ℝ) = Real.exp ((h : ℝ) * Real.log kMax) := by
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    have hkQ_exp : (kMax : ℝ) ^ (Q : ℝ) = Real.exp ((Q : ℝ) * Real.log kMax) := by
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    have h2Q_exp : (2 : ℝ) ^ (Q : ℝ) ≤ Real.exp ((Q : ℝ) * Real.log kMax) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.2
      calc Real.log 2 * (Q : ℝ) = (Q : ℝ) * Real.log 2 := by ring
        _ ≤ (Q : ℝ) * Real.log kMax := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
    have hQ_exp : (Q : ℝ) ≤ Real.exp ((Q : ℝ) * Real.log kMax) := by
      have h2Q : Q ≤ 2 ^ Q := Nat.lt_two_pow_self.le
      calc (Q : ℝ) ≤ (2 : ℝ) ^ (Q : ℝ) := by exact_mod_cast h2Q
        _ ≤ Real.exp ((Q : ℝ) * Real.log kMax) := h2Q_exp
    have hk1_le : (kMax : ℝ) + 1 ≤ 2 * (kMax : ℝ) := by
      have : (2 : ℝ) ≤ kMax := by exact_mod_cast hkMax2
      linarith
    have hh1_le : (h : ℝ) + 1 ≤ 2 * (h : ℝ) := by
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh
      linarith
    have hr1_le : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hm2_le : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
      linarith
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3_le_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    have hstep1 :
        ((h : ℝ) + 1) * (kMax : ℝ) ^ (h : ℝ) *
          (((kMax : ℝ) + 1) * ((r : ℝ) + 1) * (2 * (m : ℝ) + 1) *
            (2 * ((Q : ℝ) * (kMax : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) * 2) ≤
        (2 * (h : ℝ)) * (kMax : ℝ) ^ (h : ℝ) *
          ((2 * (kMax : ℝ)) * (2 * (r : ℝ)) * (3 * (m : ℝ)) *
            (2 * ((Q : ℝ) * (kMax : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) * 2) := by
      gcongr
    have hstep2 :
        (2 * (h : ℝ)) * (kMax : ℝ) ^ (h : ℝ) *
          ((2 * (kMax : ℝ)) * (2 * (r : ℝ)) * (3 * (m : ℝ)) *
            (2 * ((Q : ℝ) * (kMax : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) * 2) ≤
        (Real.exp 1 * Real.exp (h : ℝ)) * Real.exp ((h : ℝ) * Real.log kMax) *
          ((Real.exp 1 * Real.exp (Real.log kMax)) * (Real.exp 1 * Real.exp (r : ℝ)) *
            (Real.exp 2 * Real.exp (m : ℝ)) *
            (Real.exp 1 * (Real.exp ((Q : ℝ) * Real.log kMax) *
              Real.exp ((Q : ℝ) * Real.log kMax) * Real.exp ((Q : ℝ) * Real.log kMax) *
              (Real.exp 1 * Real.exp (m : ℝ)))) * Real.exp 1) := by
      rw [hkh_exp, hkQ_exp]
      gcongr
    have hsum_exp :
        (Real.exp 1 * Real.exp (h : ℝ)) * Real.exp ((h : ℝ) * Real.log kMax) *
          ((Real.exp 1 * Real.exp (Real.log kMax)) * (Real.exp 1 * Real.exp (r : ℝ)) *
            (Real.exp 2 * Real.exp (m : ℝ)) *
            (Real.exp 1 * (Real.exp ((Q : ℝ) * Real.log kMax) *
              Real.exp ((Q : ℝ) * Real.log kMax) * Real.exp ((Q : ℝ) * Real.log kMax) *
              (Real.exp 1 * Real.exp (m : ℝ)))) * Real.exp 1) =
        Real.exp (8 + Real.log kMax + (h : ℝ) + (h : ℝ) * Real.log kMax + (r : ℝ) +
          2 * (m : ℝ) + 3 * (Q : ℝ) * Real.log kMax) := by
      simp only [← Real.exp_add]
      ring_nf
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogk_half : (1 / 2 : ℝ) ≤ Real.log kMax := le_trans hlog2_half hlog_ge
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
    have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hconst_le :
        8 + Real.log kMax + (h : ℝ) + (h : ℝ) * Real.log kMax + (r : ℝ) +
          2 * (m : ℝ) + 3 * (Q : ℝ) * Real.log kMax ≤
        (14 * (m : ℝ) * (r : ℝ) + 4 * (h : ℝ)) *
          (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by
      have h12 : (1 : ℝ) ≤ 2 * Real.log kMax := by linarith
      have h1 : (8 : ℝ) ≤ 16 * Real.log kMax := by linarith
      have h2 : (r : ℝ) ≤ 2 * (r : ℝ) * Real.log kMax := by
        simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg r)
      have h3 : 2 * (m : ℝ) ≤ 4 * (m : ℝ) * Real.log kMax := by
        calc 2 * (m : ℝ) = (m : ℝ) * 2 * 1 := by ring
          _ ≤ (m : ℝ) * 2 * (2 * Real.log kMax) := by gcongr
          _ = 4 * (m : ℝ) * Real.log kMax := by ring
      have h4 : (h : ℝ) ≤ 2 * (h : ℝ) * Real.log kMax := by
        simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg h)
      have h5a : (17 : ℝ) + 2 * (r : ℝ) + 4 * (m : ℝ) ≤ 8 * (m : ℝ) * (r : ℝ) := by
        have ha1 : (17 : ℝ) ≤ 5 * (m : ℝ) * (r : ℝ) := by
          calc (17 : ℝ) ≤ 5 * 2 * 2 := by norm_num
            _ ≤ 5 * (m : ℝ) * (r : ℝ) := by gcongr
        have ha2 : 2 * (r : ℝ) ≤ (m : ℝ) * (r : ℝ) := by gcongr
        have ha3 : 4 * (m : ℝ) ≤ 2 * (m : ℝ) * (r : ℝ) := by
          calc 4 * (m : ℝ) = 2 * (m : ℝ) * 2 := by ring
            _ ≤ 2 * (m : ℝ) * (r : ℝ) := by gcongr
        linarith
      have h5 : (17 + 2 * (r : ℝ) + 4 * (m : ℝ)) * Real.log kMax ≤
          8 * (m : ℝ) * (r : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by
        calc (17 + 2 * (r : ℝ) + 4 * (m : ℝ)) * Real.log kMax
            ≤ (8 * (m : ℝ) * (r : ℝ)) * Real.log kMax := by gcongr
          _ = 8 * (m : ℝ) * (r : ℝ) * 1 * Real.log kMax := by ring
          _ ≤ 8 * (m : ℝ) * (r : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by gcongr
      have h6 : 3 * (Q : ℝ) * Real.log kMax ≤
          6 * (m : ℝ) * (r : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
        calc 3 * (Q : ℝ) * Real.log kMax
            ≤ 3 * (2 * (m : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ))) * Real.log kMax := by gcongr
          _ = 6 * (m : ℝ) * 1 * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by ring
          _ ≤ 6 * (m : ℝ) * (r : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by gcongr
      have h7 : 3 * (h : ℝ) * Real.log kMax ≤
          4 * (h : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by
        have : (0 : ℝ) ≤ (h : ℝ) * Real.log kMax := by positivity
        calc 3 * (h : ℝ) * Real.log kMax ≤ 4 * (h : ℝ) * 1 * Real.log kMax := by linarith
          _ ≤ 4 * (h : ℝ) * (kMax : ℝ) ^ (1 / (r : ℝ)) * Real.log kMax := by gcongr
      linarith
    exact hsz_r.trans <| hstep1.trans <| hstep2.trans <| by
      rw [hsum_exp]; exact Real.exp_le_exp.2 hconst_le
  have hng_le_sz : (C.numGates : ℝ) ≤ (C.size : ℝ) := by
    change (C.numGates : ℝ) ≤ ((C.numGates + C.numWires : ℕ) : ℝ)
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) C.numWires]
  exact ⟨hng_le_sz.trans h_prod_bound, h_prod_bound⟩

end

end Papers.lipics_icalp_2026_187
