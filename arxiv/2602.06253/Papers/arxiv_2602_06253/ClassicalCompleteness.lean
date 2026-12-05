module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.Semantics
import all Papers.arxiv_2602_06253.Semantics
public import Papers.arxiv_2602_06253.SequentAdmissibility

/-!
# Classical Cut-Free Completeness via Proof Search

Formalizes Section 5 (`CutElim-classical.tex`) of `arXiv:2602.06253v1`:
- countable fair enumeration of proof-search activities (`ClassActivity`,
  `adeq-enum-activ`);
- the proof-search branch `classBranch` of unprovable `LabKt2 false` sequents;
- limit disjointness (`LHS-RHS-disjoint-prf-search`) and partial-valuation
  closure (`partial-val-props-classical`, items 1–8);
- canonical possible-extension relational countermodel (`counterRelModel`),
  `compatibility`, `R-is-countermodel`, `R-is-comprehensive`, and
  `classical_cut_free_completeness` (`cut-free-completeness-classical`).
-/

namespace Papers.arxiv_2602_06253

public section

universe u

private theorem consSubst_zero_eq (C : Formula) (σ : ℕ → Formula) :
    Formula.consSubst C σ 0 = C := rfl
private theorem consSubst_succ_eq (C : Formula) (σ : ℕ → Formula) (j : ℕ) :
    Formula.consSubst C σ (j + 1) = σ j := rfl

/-! ### Proof Search Activities and Fair Enumeration (`adeq-enum-activ`) -/

/-- Inference step activities for the classical monotone macro rules (`eq:mon-rules`). -/
inductive ClassActivity : Type
  | impL (v : WorldSym) (A B : Formula)
  | impR (v : WorldSym) (A B : Formula)
  | allL (v : WorldSym) (A C : Formula)
  | allR (v : WorldSym) (A : Formula)
  | boxL (v w : WorldSym) (A : Formula)
  | boxR (v : WorldSym) (A : Formula)
  | bboxL (u v : WorldSym) (A : Formula)
  | bboxR (v : WorldSym) (A : Formula)
  deriving DecidableEq

namespace ClassActivity

private def encode : ClassActivity → ℕ
  | impL v A B => Nat.pair 0 (Nat.pair v (Nat.pair A.encode B.encode))
  | impR v A B => Nat.pair 1 (Nat.pair v (Nat.pair A.encode B.encode))
  | allL v A C => Nat.pair 2 (Nat.pair v (Nat.pair A.encode C.encode))
  | allR v A => Nat.pair 3 (Nat.pair v A.encode)
  | boxL v w A => Nat.pair 4 (Nat.pair v (Nat.pair w A.encode))
  | boxR v A => Nat.pair 5 (Nat.pair v A.encode)
  | bboxL u v A => Nat.pair 6 (Nat.pair u (Nat.pair v A.encode))
  | bboxR v A => Nat.pair 7 (Nat.pair v A.encode)

private theorem encode_injective : Function.Injective encode := by
  intro a b h
  cases a <;> cases b <;>
    simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and, true_and] at h
  · rcases h with ⟨rfl, h1, h2⟩
    rw [Formula.encode_injective h1, Formula.encode_injective h2]
  · rcases h with ⟨rfl, h1, h2⟩
    rw [Formula.encode_injective h1, Formula.encode_injective h2]
  · rcases h with ⟨rfl, h1, h2⟩
    rw [Formula.encode_injective h1, Formula.encode_injective h2]
  · rcases h with ⟨rfl, h1⟩
    rw [Formula.encode_injective h1]
  · rcases h with ⟨rfl, rfl, h1⟩
    rw [Formula.encode_injective h1]
  · rcases h with ⟨rfl, h1⟩
    rw [Formula.encode_injective h1]
  · rcases h with ⟨rfl, rfl, h1⟩
    rw [Formula.encode_injective h1]
  · rcases h with ⟨rfl, h1⟩
    rw [Formula.encode_injective h1]

private noncomputable def enumAt (i : ℕ) : ClassActivity := by
  classical
  let k := (Nat.unpair i).1
  exact if h : ∃ a : ClassActivity, a.encode = k then Classical.choose h else .allR 0 (.prop 0)

private theorem enumAt_surjective_after (α : ClassActivity) (n : ℕ) :
    ∃ j ≥ n, enumAt j = α := by
  refine ⟨Nat.pair α.encode n, Nat.right_le_pair α.encode n, ?_⟩
  dsimp [enumAt]
  rw [Nat.unpair_pair]
  have hex : ∃ a : ClassActivity, a.encode = α.encode := ⟨α, rfl⟩
  split_ifs with h
  · exact encode_injective (Classical.choose_spec h)
  · exact absurd hex h

end ClassActivity

/-! ### Classical Proof Search Branch (`sec:prf-srch-brnch`) -/

/-- A closed labelled sequent state along the classical proof-search branch. -/
structure ClassSeq where
  /-- Relational context `R`. -/
  rel : RelCtx
  /-- Left-hand cedent `Γ`. -/
  lhs : Cedent
  /-- Right-hand cedent `Δ`. -/
  rhs : Cedent
  /-- Closedness of all formulas in `lhs`. -/
  closedL : IsClosedCedent lhs
  /-- Closedness of all formulas in `rhs`. -/
  closedR : IsClosedCedent rhs

/-- Cut-free `LabKt2` provability of a `ClassSeq`. -/
def ClassSeq.Provable (S : ClassSeq) : Prop :=
  LabKt2 false S.rel S.lhs S.rhs

private def freshPropFor (S : ClassSeq) (A : Formula) : ℕ :=
  Formula.freshNat (propSymsCedent S.lhs ∪ propSymsCedent S.rhs ∪ A.propSyms)

private theorem freshPropFor_spec (S : ClassSeq) (A : Formula) :
    freshPropFor S A ∉ propSymsCedent S.lhs ∧
    freshPropFor S A ∉ propSymsCedent S.rhs ∧
    freshPropFor S A ∉ A.propSyms := by
  have h := Formula.freshNat_not_mem (propSymsCedent S.lhs ∪ propSymsCedent S.rhs ∪ A.propSyms)
  simp only [Finset.mem_union, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def freshWorldFor (S : ClassSeq) (v : WorldSym) : WorldSym :=
  Formula.freshNat (worldSymsRel S.rel ∪ worldSymsCedent S.lhs ∪ worldSymsCedent S.rhs ∪ {v})

private theorem freshWorldFor_spec (S : ClassSeq) (v : WorldSym) :
    freshWorldFor S v ∉ worldSymsRel S.rel ∧
    freshWorldFor S v ∉ worldSymsCedent S.lhs ∧
    freshWorldFor S v ∉ worldSymsCedent S.rhs ∧
    freshWorldFor S v ≠ v := by
  have h := Formula.freshNat_not_mem
    (worldSymsRel S.rel ∪ worldSymsCedent S.lhs ∪ worldSymsCedent S.rhs ∪ {v})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private noncomputable def classStep (S : ClassSeq) (α : ClassActivity) : ClassSeq :=
  match α with
  | .impL v A B =>
    if hm : ⟨v, .imp A B⟩ ∈ S.lhs then
      have hc := S.closedL ⟨v, .imp A B⟩ hm
      let S₁ : ClassSeq :=
        ⟨S.rel, S.lhs, ⟨v, A⟩ ::ₘ S.rhs, S.closedL, isClosedCedent_cons.mpr ⟨hc.1, S.closedR⟩⟩
      let S₂ : ClassSeq :=
        ⟨S.rel, ⟨v, B⟩ ::ₘ S.lhs, S.rhs, isClosedCedent_cons.mpr ⟨hc.2, S.closedL⟩, S.closedR⟩
      by
        classical
        exact if ¬ S₁.Provable then S₁ else S₂
    else S
  | .impR v A B =>
    if hm : ⟨v, .imp A B⟩ ∈ S.rhs then
      have hc := S.closedR ⟨v, .imp A B⟩ hm
      ⟨S.rel, ⟨v, A⟩ ::ₘ S.lhs, ⟨v, B⟩ ::ₘ S.rhs,
        isClosedCedent_cons.mpr ⟨hc.1, S.closedL⟩,
        isClosedCedent_cons.mpr ⟨hc.2, S.closedR⟩⟩
    else S
  | .allL v A C =>
    if hm : ⟨v, .all A⟩ ∈ S.lhs ∧ C.IsClosed then
      have hc := S.closedL ⟨v, .all A⟩ hm.1
      ⟨S.rel, ⟨v, A.subst0 C⟩ ::ₘ S.lhs, S.rhs,
        isClosedCedent_cons.mpr ⟨Formula.isClosed_subst0 hc hm.2, S.closedL⟩, S.closedR⟩
    else S
  | .allR v A =>
    if hm : ⟨v, .all A⟩ ∈ S.rhs then
      have hc := S.closedR ⟨v, .all A⟩ hm
      let P := freshPropFor S A
      ⟨S.rel, S.lhs, ⟨v, A.subst0 (.prop P)⟩ ::ₘ S.rhs,
        S.closedL, isClosedCedent_cons.mpr ⟨Formula.isClosed_subst0 hc trivial, S.closedR⟩⟩
    else S
  | .boxL v w A =>
    if hm : ⟨v, w⟩ ∈ S.rel ∧ ⟨v, .box A⟩ ∈ S.lhs then
      have hc := S.closedL ⟨v, .box A⟩ hm.2
      ⟨S.rel, ⟨w, A⟩ ::ₘ S.lhs, S.rhs, isClosedCedent_cons.mpr ⟨hc, S.closedL⟩, S.closedR⟩
    else S
  | .boxR v A =>
    if hm : ⟨v, .box A⟩ ∈ S.rhs then
      have hc := S.closedR ⟨v, .box A⟩ hm
      let w := freshWorldFor S v
      ⟨insert ⟨v, w⟩ S.rel, S.lhs, ⟨w, A⟩ ::ₘ S.rhs,
        S.closedL, isClosedCedent_cons.mpr ⟨hc, S.closedR⟩⟩
    else S
  | .bboxL u v A =>
    if hm : ⟨u, v⟩ ∈ S.rel ∧ ⟨v, .bbox A⟩ ∈ S.lhs then
      have hc := S.closedL ⟨v, .bbox A⟩ hm.2
      ⟨S.rel, ⟨u, A⟩ ::ₘ S.lhs, S.rhs, isClosedCedent_cons.mpr ⟨hc, S.closedL⟩, S.closedR⟩
    else S
  | .bboxR v A =>
    if hm : ⟨v, .bbox A⟩ ∈ S.rhs then
      have hc := S.closedR ⟨v, .bbox A⟩ hm
      let u := freshWorldFor S v
      ⟨insert ⟨u, v⟩ S.rel, S.lhs, ⟨u, A⟩ ::ₘ S.rhs,
        S.closedL, isClosedCedent_cons.mpr ⟨hc, S.closedR⟩⟩
    else S

private theorem classStep_mono (S : ClassSeq) (α : ClassActivity) :
    S.rel ⊆ (classStep S α).rel ∧
    (∀ x ∈ S.lhs, x ∈ (classStep S α).lhs) ∧
    (∀ y ∈ S.rhs, y ∈ (classStep S α).rhs) := by
  cases α <;> dsimp [classStep] <;>
    split_ifs <;> simp +contextual [Finset.subset_insert, Multiset.mem_cons]

private theorem classStep_unprovable {S : ClassSeq} {α : ClassActivity}
    (hun : ¬ S.Provable) : ¬ (classStep S α).Provable := by
  cases α with
  | impL v A B =>
    dsimp [classStep]
    split_ifs with hm h1
    · intro h2
      exact hun (LabKt2.mon_impL_mem hm h1 h2)
    · exact h1
    · exact hun
  | impR v A B =>
    dsimp [classStep]
    split_ifs with hm
    · intro h; exact hun (LabKt2.mon_impR_mem hm h)
    · exact hun
  | allL v A C =>
    dsimp [classStep]
    split_ifs with hm
    · intro h
      have hc := S.closedL ⟨v, .all A⟩ hm.1
      exact hun (LabKt2.mon_allL_mem hm.1 hc hm.2 h)
    · exact hun
  | allR v A =>
    dsimp [classStep]
    split_ifs with hm
    · intro h
      have hc := S.closedR ⟨v, .all A⟩ hm
      have hf := freshPropFor_spec S A
      exact hun (LabKt2.mon_allR_mem hm hc hf.1 hf.2.1 hf.2.2 h)
    · exact hun
  | boxL v w A =>
    dsimp [classStep]
    split_ifs with hm
    · intro h; exact hun (LabKt2.mon_boxL_mem hm.1 hm.2 h)
    · exact hun
  | boxR v A =>
    dsimp [classStep]
    split_ifs with hm
    · intro h
      have hf := freshWorldFor_spec S v
      exact hun (LabKt2.mon_boxR_mem hm hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 h)
    · exact hun
  | bboxL u v A =>
    dsimp [classStep]
    split_ifs with hm
    · intro h; exact hun (LabKt2.mon_bboxL_mem hm.1 hm.2 h)
    · exact hun
  | bboxR v A =>
    dsimp [classStep]
    split_ifs with hm
    · intro h
      have hf := freshWorldFor_spec S v
      exact hun (LabKt2.mon_bboxR_mem hm hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 h)
    · exact hun

/-- Proof search branch `𝔓 = (Sᵢ)_{i < ω}` starting from `S₀`. -/
noncomputable def classBranch (S₀ : ClassSeq) : ℕ → ClassSeq
  | 0 => S₀
  | i + 1 => classStep (classBranch S₀ i) (ClassActivity.enumAt i)

private theorem classBranch_mono (S₀ : ClassSeq) {i j : ℕ} (hij : i ≤ j) :
    (classBranch S₀ i).rel ⊆ (classBranch S₀ j).rel ∧
    (∀ x ∈ (classBranch S₀ i).lhs, x ∈ (classBranch S₀ j).lhs) ∧
    (∀ y ∈ (classBranch S₀ i).rhs, y ∈ (classBranch S₀ j).rhs) := by
  induction hij with
  | refl => exact ⟨Finset.Subset.rfl, fun _ hx => hx, fun _ hy => hy⟩
  | @step m _ ih =>
    have hs := classStep_mono (classBranch S₀ m) (ClassActivity.enumAt m)
    exact ⟨ih.1.trans hs.1, fun x hx => hs.2.1 x (ih.2.1 x hx),
      fun y hy => hs.2.2 y (ih.2.2 y hy)⟩

private theorem classBranch_unprovable {S₀ : ClassSeq} (hun : ¬ S₀.Provable) (i : ℕ) :
    ¬ (classBranch S₀ i).Provable := by
  induction i with
  | zero => exact hun
  | succ i ih => exact classStep_unprovable ih

/-- Limit relational atom membership `a ∈ R_ω`. -/
def BranchRelMem (S₀ : ClassSeq) (a : RelAtom) : Prop :=
  ∃ i, a ∈ (classBranch S₀ i).rel

/-- Limit LHS membership `lf ∈ Γ_ω`. -/
def BranchLHSMem (S₀ : ClassSeq) (lf : LabFormula) : Prop :=
  ∃ i, lf ∈ (classBranch S₀ i).lhs

/-- Limit RHS membership `lf ∈ Δ_ω`. -/
def BranchRHSMem (S₀ : ClassSeq) (lf : LabFormula) : Prop :=
  ∃ i, lf ∈ (classBranch S₀ i).rhs

/-- Proposition `LHS-RHS-disjoint-prf-search` (`CutElim-classical.tex` L142):
`Γ_ω ∩ Δ_ω = ∅` along any unprovable proof-search branch. -/
theorem classBranch_disjoint {S₀ : ClassSeq} (hun : ¬ S₀.Provable) (lf : LabFormula) :
    ¬ (BranchLHSMem S₀ lf ∧ BranchRHSMem S₀ lf) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  let k := max i j
  have hkL := (classBranch_mono S₀ (Nat.le_max_left i j)).2.1 lf hi
  have hkR := (classBranch_mono S₀ (Nat.le_max_right i j)).2.2 lf hj
  have hcl := (classBranch S₀ k).closedL lf hkL
  have hid : LabKt2 false (classBranch S₀ k).rel {lf} {lf} := LabKt2.id hcl
  have hprov := hid.of_subset_set Finset.Subset.rfl
    (fun x hx => by simp only [Multiset.mem_singleton] at hx; exact hx ▸ hkL)
    (fun y hy => by simp only [Multiset.mem_singleton] at hy; exact hy ▸ hkR)
    (classBranch S₀ k).closedL (classBranch S₀ k).closedR
  exact classBranch_unprovable hun k hprov

/-! ### Partial Valuation Properties (`partial-val-props-classical`) -/

private theorem partialVal_impL {S₀ : ClassSeq} {v : WorldSym}
    {A B : Formula} (h : BranchLHSMem S₀ ⟨v, .imp A B⟩) :
    BranchRHSMem S₀ ⟨v, A⟩ ∨ BranchLHSMem S₀ ⟨v, B⟩ := by
  rcases h with ⟨i, hi⟩
  rcases ClassActivity.enumAt_surjective_after (.impL v A B) i with ⟨j, hij, hj⟩
  have hmem : ⟨v, .imp A B⟩ ∈ (classBranch S₀ j).lhs := (classBranch_mono S₀ hij).2.1 _ hi
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.impL v A B) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext
  · refine Or.inr ⟨j + 1, ?_⟩
    rw [hnext]
    exact Multiset.mem_cons_self _ _
  · refine Or.inl ⟨j + 1, ?_⟩
    rw [hnext]
    exact Multiset.mem_cons_self _ _

private theorem partialVal_impR {S₀ : ClassSeq} {v : WorldSym} {A B : Formula}
    (h : BranchRHSMem S₀ ⟨v, .imp A B⟩) :
    BranchLHSMem S₀ ⟨v, A⟩ ∧ BranchRHSMem S₀ ⟨v, B⟩ := by
  rcases h with ⟨i, hi⟩
  rcases ClassActivity.enumAt_surjective_after (.impR v A B) i with ⟨j, hij, hj⟩
  have hmem : ⟨v, .imp A B⟩ ∈ (classBranch S₀ j).rhs := (classBranch_mono S₀ hij).2.2 _ hi
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.impR v A B) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext
  refine ⟨⟨j + 1, ?_⟩, ⟨j + 1, ?_⟩⟩ <;> rw [hnext] <;> exact Multiset.mem_cons_self _ _

private theorem partialVal_boxL {S₀ : ClassSeq} {v w : WorldSym} {A : Formula}
    (h : BranchLHSMem S₀ ⟨v, .box A⟩) (hr : BranchRelMem S₀ ⟨v, w⟩) :
    BranchLHSMem S₀ ⟨w, A⟩ := by
  rcases h with ⟨i, hi⟩
  rcases hr with ⟨k, hk⟩
  rcases ClassActivity.enumAt_surjective_after (.boxL v w A) (max i k) with ⟨j, hij, hj⟩
  have hmL := (classBranch_mono S₀ (le_trans (Nat.le_max_left i k) hij)).2.1 _ hi
  have hmR := (classBranch_mono S₀ (le_trans (Nat.le_max_right i k) hij)).1 hk
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.boxL v w A) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext with hm
  · refine ⟨j + 1, ?_⟩
    rw [hnext]
    exact Multiset.mem_cons_self _ _
  · exact absurd ⟨hmR, hmL⟩ hm

private theorem partialVal_boxR {S₀ : ClassSeq} {v : WorldSym} {A : Formula}
    (h : BranchRHSMem S₀ ⟨v, .box A⟩) :
    ∃ w : WorldSym, BranchRelMem S₀ ⟨v, w⟩ ∧ BranchRHSMem S₀ ⟨w, A⟩ := by
  rcases h with ⟨i, hi⟩
  rcases ClassActivity.enumAt_surjective_after (.boxR v A) i with ⟨j, hij, hj⟩
  have hmR := (classBranch_mono S₀ hij).2.2 _ hi
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.boxR v A) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext
  refine ⟨freshWorldFor (classBranch S₀ j) v, ⟨j + 1, ?_⟩, ⟨j + 1, ?_⟩⟩ <;> rw [hnext]
  · exact Finset.mem_insert_self _ _
  · exact Multiset.mem_cons_self _ _

private theorem partialVal_bboxL {S₀ : ClassSeq} {u v : WorldSym} {A : Formula}
    (h : BranchLHSMem S₀ ⟨v, .bbox A⟩) (hr : BranchRelMem S₀ ⟨u, v⟩) :
    BranchLHSMem S₀ ⟨u, A⟩ := by
  rcases h with ⟨i, hi⟩
  rcases hr with ⟨k, hk⟩
  rcases ClassActivity.enumAt_surjective_after (.bboxL u v A) (max i k) with ⟨j, hij, hj⟩
  have hmL := (classBranch_mono S₀ (le_trans (Nat.le_max_left i k) hij)).2.1 _ hi
  have hmR := (classBranch_mono S₀ (le_trans (Nat.le_max_right i k) hij)).1 hk
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.bboxL u v A) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext with hm
  · refine ⟨j + 1, ?_⟩
    rw [hnext]
    exact Multiset.mem_cons_self _ _
  · exact absurd ⟨hmR, hmL⟩ hm

private theorem partialVal_bboxR {S₀ : ClassSeq} {v : WorldSym} {A : Formula}
    (h : BranchRHSMem S₀ ⟨v, .bbox A⟩) :
    ∃ u : WorldSym, BranchRelMem S₀ ⟨u, v⟩ ∧ BranchRHSMem S₀ ⟨u, A⟩ := by
  rcases h with ⟨i, hi⟩
  rcases ClassActivity.enumAt_surjective_after (.bboxR v A) i with ⟨j, hij, hj⟩
  have hmR := (classBranch_mono S₀ hij).2.2 _ hi
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.bboxR v A) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext
  refine ⟨freshWorldFor (classBranch S₀ j) v, ⟨j + 1, ?_⟩, ⟨j + 1, ?_⟩⟩ <;> rw [hnext]
  · exact Finset.mem_insert_self _ _
  · exact Multiset.mem_cons_self _ _

private theorem partialVal_allL {S₀ : ClassSeq} {v : WorldSym} {A : Formula}
    (h : BranchLHSMem S₀ ⟨v, .all A⟩) :
    ∀ C : Formula, C.IsClosed → BranchLHSMem S₀ ⟨v, A.subst0 C⟩ := by
  intro C hC
  rcases h with ⟨i, hi⟩
  rcases ClassActivity.enumAt_surjective_after (.allL v A C) i with ⟨j, hij, hj⟩
  have hmL := (classBranch_mono S₀ hij).2.1 _ hi
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.allL v A C) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext with hm
  · refine ⟨j + 1, ?_⟩
    rw [hnext]
    exact Multiset.mem_cons_self _ _
  · exact absurd ⟨hmL, hC⟩ hm

private theorem partialVal_allR {S₀ : ClassSeq} {v : WorldSym} {A : Formula}
    (h : BranchRHSMem S₀ ⟨v, .all A⟩) :
    ∃ C : Formula, C.IsClosed ∧ BranchRHSMem S₀ ⟨v, A.subst0 C⟩ := by
  rcases h with ⟨i, hi⟩
  rcases ClassActivity.enumAt_surjective_after (.allR v A) i with ⟨j, hij, hj⟩
  have hmR := (classBranch_mono S₀ hij).2.2 _ hi
  have hnext : classBranch S₀ (j + 1) = classStep (classBranch S₀ j) (.allR v A) := by
    simp [classBranch, hj]
  dsimp [classStep] at hnext
  split_ifs at hnext
  refine ⟨.prop (freshPropFor (classBranch S₀ j) A), trivial, ⟨j + 1, ?_⟩⟩
  rw [hnext]
  exact Multiset.mem_cons_self _ _

/-! ### Canonical Possible-Extension Relational Model and Completeness -/

/-- A possible extension `V` of a formula `C` relative to proof-search branch `S₀`
(`dfn:poss-ext-classical`). -/
def PossExtRel (S₀ : ClassSeq) (C : Formula) (V : ULift.{u} WorldSym → Prop) : Prop :=
  (∀ v : WorldSym, BranchLHSMem S₀ ⟨v, C⟩ → V (ULift.up v)) ∧
  (∀ v : WorldSym, BranchRHSMem S₀ ⟨v, C⟩ → ¬ V (ULift.up v))

/-- Minimal possible extension `C^− := {v | v : C ∈ Γ_ω}`. -/
def minExtRel (S₀ : ClassSeq) (C : Formula) : ULift.{u} WorldSym → Prop :=
  fun w => BranchLHSMem S₀ ⟨w.down, C⟩

/-- The minimal extension `minExtRel S₀ C` is a possible extension of `C`. -/
theorem minExtRel_possExt {S₀ : ClassSeq} (hun : ¬ S₀.Provable) (C : Formula) :
    PossExtRel.{u} S₀ C (minExtRel.{u} S₀ C) :=
  ⟨fun _ h => h, fun v hR hL => classBranch_disjoint hun ⟨v, C⟩ ⟨hL, hR⟩⟩

/-- Canonical classical relational countermodel constructed from an unprovable branch `S₀`. -/
noncomputable abbrev counterRelModel (S₀ : ClassSeq) (hun : ¬ S₀.Provable) :
    RelModel.{u} where
  World := ULift.{u} WorldSym
  rel w₁ w₂ := BranchRelMem S₀ ⟨w₁.down, w₂.down⟩
  predDom := {V | ∃ C : Formula, C.IsClosed ∧ PossExtRel.{u} S₀ C V}
  interp P := minExtRel.{u} S₀ (.prop P)
  interp_mem P := ⟨.prop P, trivial, minExtRel_possExt hun (.prop P)⟩

/-- Lemma `compatibility` (`CutElim-classical.tex` L255): satisfaction in `counterRelModel`
is compatible with possible extensions along the proof-search branch. -/
theorem classical_compatibility {S₀ : ClassSeq} (hun : ¬ S₀.Provable)
    (A : Formula) (σ : ℕ → Formula) (hσ : ∀ i, (σ i).IsClosed)
    (ρ : ℕ → (counterRelModel.{u} S₀ hun).World → Prop)
    (hρ : ∀ i, PossExtRel.{u} S₀ (σ i) (ρ i)) (v : WorldSym) :
    (BranchLHSMem S₀ ⟨v, A.psubst σ⟩ →
      (counterRelModel.{u} S₀ hun).sat ρ (ULift.up v) A) ∧
    (BranchRHSMem S₀ ⟨v, A.psubst σ⟩ →
      ¬ (counterRelModel.{u} S₀ hun).sat ρ (ULift.up v) A) := by
  induction A generalizing σ ρ v with
  | prop P =>
    rw [Formula.psubst_prop]
    simp only [RelModel.sat_prop]
    exact ⟨fun hL => hL, fun hR hL => classBranch_disjoint hun ⟨v, .prop P⟩ ⟨hL, hR⟩⟩
  | bvar i =>
    rw [Formula.psubst_bvar]
    simp only [RelModel.sat_bvar]
    exact ⟨fun hL => (hρ i).1 v hL, fun hR => (hρ i).2 v hR⟩
  | imp A B ihA ihB =>
    rw [Formula.psubst_imp]
    simp only [RelModel.sat_imp]
    constructor
    · intro hL hAsat
      rcases partialVal_impL hL with hAR | hBL
      · exact absurd hAsat ((ihA σ hσ ρ hρ v).2 hAR)
      · exact (ihB σ hσ ρ hρ v).1 hBL
    · intro hR hImp
      have ⟨hAL, hBR⟩ := partialVal_impR hR
      exact (ihB σ hσ ρ hρ v).2 hBR (hImp ((ihA σ hσ ρ hρ v).1 hAL))
  | box A ih =>
    rw [Formula.psubst_box]
    simp only [RelModel.sat_box]
    constructor
    · intro hL w hr
      have hwL := partialVal_boxL hL hr
      have hsat := (ih σ hσ ρ hρ w.down).1 hwL
      simpa using hsat
    · intro hR hbox
      rcases partialVal_boxR hR with ⟨w, hrel, hwR⟩
      exact (ih σ hσ ρ hρ w).2 hwR (hbox (ULift.up w) hrel)
  | bbox A ih =>
    rw [Formula.psubst_bbox]
    simp only [RelModel.sat_bbox]
    constructor
    · intro hL u hr
      have huL := partialVal_bboxL hL hr
      have hsat := (ih σ hσ ρ hρ u.down).1 huL
      simpa using hsat
    · intro hR hbbox
      rcases partialVal_bboxR hR with ⟨u, hrel, huR⟩
      exact (ih σ hσ ρ hρ u).2 huR (hbbox (ULift.up u) hrel)
  | all A ih =>
    rw [Formula.psubst_all]
    simp only [RelModel.sat_all]
    constructor
    · intro hL V hV
      rcases hV with ⟨C, hC, hCV⟩
      have hCL := partialVal_allL hL C hC
      rw [Formula.subst0_psubst_lift] at hCL
      refine (ih (Formula.consSubst C σ) ?_ (consEnv V ρ) ?_ v).1 hCL
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq]; exact hC
        | succ j => rw [consSubst_succ_eq]; exact hσ j
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq, consEnv_zero]; exact hCV
        | succ j => rw [consSubst_succ_eq, consEnv_succ]; exact hρ j
    · intro hR hall
      rcases partialVal_allR hR with ⟨C, hC, hCR⟩
      rw [Formula.subst0_psubst_lift] at hCR
      have hVmem : minExtRel.{u} S₀ C ∈ (counterRelModel.{u} S₀ hun).predDom :=
        ⟨C, hC, minExtRel_possExt hun C⟩
      have hmin := hall (minExtRel.{u} S₀ C) hVmem
      refine (ih (Formula.consSubst C σ) ?_ (consEnv (minExtRel.{u} S₀ C) ρ) ?_ v).2 hCR hmin
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq]; exact hC
        | succ j => rw [consSubst_succ_eq]; exact hσ j
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq, consEnv_zero]; exact minExtRel_possExt hun C
        | succ j => rw [consSubst_succ_eq, consEnv_succ]; exact hρ j

private theorem exists_closedAt (C : Formula) : ∃ k, C.ClosedAt k := by
  induction C with
  | prop _ => exact ⟨0, trivial⟩
  | bvar i => exact ⟨i + 1, Nat.lt_succ_self i⟩
  | imp A B ihA ihB =>
    rcases ihA with ⟨k₁, h1⟩
    rcases ihB with ⟨k₂, h2⟩
    exact ⟨max k₁ k₂, h1.mono (Nat.le_max_left _ _), h2.mono (Nat.le_max_right _ _)⟩
  | box A ih | bbox A ih => exact ih
  | all A ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k, hk.mono (Nat.le_succ k)⟩

/-- Corollary `R-is-comprehensive` (`CutElim-classical.tex` L349): the canonical classical
countermodel satisfies full comprehension. -/
theorem counterRelModel_isComprehensive {S₀ : ClassSeq} (hun : ¬ S₀.Provable) :
    (counterRelModel.{u} S₀ hun).IsComprehensive := by
  intro C ρ hρ
  have hEx : ∀ i, ∃ D : Formula, D.IsClosed ∧ PossExtRel.{u} S₀ D (ρ i) := hρ
  let σ : ℕ → Formula := fun i => Classical.choose (hEx i)
  have hσClosed : ∀ i, (σ i).IsClosed := fun i => (Classical.choose_spec (hEx i)).1
  have hσExt : ∀ i, PossExtRel.{u} S₀ (σ i) (ρ i) :=
    fun i => (Classical.choose_spec (hEx i)).2
  rcases exists_closedAt C with ⟨k, hk⟩
  refine ⟨C.psubst σ, Formula.closedAt_psubst hk (fun i _ => hσClosed i), ?_⟩
  exact ⟨fun v hL => (classical_compatibility hun C σ hσClosed ρ hσExt v).1 hL,
    fun v hR => (classical_compatibility hun C σ hσClosed ρ hσExt v).2 hR⟩

/-- Proposition `R-is-countermodel` (`CutElim-classical.tex` L268): the canonical countermodel
forces all of `S₀.rel` and `S₀.lhs` true and all of `S₀.rhs` false. -/
theorem counterRelModel_refutes {S₀ : ClassSeq} (hun : ¬ S₀.Provable) :
    (∀ a ∈ S₀.rel, (counterRelModel.{u} S₀ hun).rel (ULift.up a.src) (ULift.up a.dst)) ∧
    (∀ lf ∈ S₀.lhs,
      (counterRelModel.{u} S₀ hun).sat (fun _ => (counterRelModel.{u} S₀ hun).interp 0)
        (ULift.up lf.world) lf.formula) ∧
    (∀ lf ∈ S₀.rhs,
      ¬ (counterRelModel.{u} S₀ hun).sat (fun _ => (counterRelModel.{u} S₀ hun).interp 0)
        (ULift.up lf.world) lf.formula) := by
  refine ⟨fun a ha => ⟨0, ha⟩, ?_, ?_⟩
  · intro lf hlf
    have hL : BranchLHSMem S₀ ⟨lf.world, lf.formula.psubst (fun _ => .prop 0)⟩ := by
      rw [Formula.psubst_closed (S₀.closedL lf hlf)]
      exact ⟨0, hlf⟩
    exact (classical_compatibility.{u} hun lf.formula (fun _ => .prop 0) (fun _ => trivial)
      (fun _ => (counterRelModel.{u} S₀ hun).interp 0)
      (fun _ => minExtRel_possExt hun (.prop 0)) lf.world).1 hL
  · intro lf hlf
    have hR : BranchRHSMem S₀ ⟨lf.world, lf.formula.psubst (fun _ => .prop 0)⟩ := by
      rw [Formula.psubst_closed (S₀.closedR lf hlf)]
      exact ⟨0, hlf⟩
    exact (classical_compatibility.{u} hun lf.formula (fun _ => .prop 0) (fun _ => trivial)
      (fun _ => (counterRelModel.{u} S₀ hun).interp 0)
      (fun _ => minExtRel_possExt hun (.prop 0)) lf.world).2 hR

/-- Theorem `cut-free-completeness-classical` (`CutElim-classical.tex` L21): validity across
all comprehensive classical relational models implies cut-free `LabKt2` provability. -/
theorem classical_cut_free_completeness {A : Formula} (hA : A.IsClosed)
    (hvalid : ∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A) :
    LabKt2.ProvableFormula false A := by
  by_contra hun
  let S₀ : ClassSeq := ⟨∅, 0, {⟨0, A⟩}, isClosedCedent_zero, isClosedCedent_singleton.mpr hA⟩
  have hun' : ¬ S₀.Provable := hun
  let R := counterRelModel.{u} S₀ hun'
  have hcomp : R.IsComprehensive := counterRelModel_isComprehensive hun'
  have hval := hvalid R hcomp (ULift.up 0)
  have hnot := (counterRelModel_refutes.{u} hun').2.2 ⟨0, A⟩ (Multiset.mem_singleton_self _)
  exact hnot hval

end

end Papers.arxiv_2602_06253
