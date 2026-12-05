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

public import Papers.arxiv_2602_06253.AxiomaticsProps

/-!
# Gödel–Gentzen Negative Translation (`Kt2` to `IKt2`)

Formalizes Section 8.1 of `arXiv:2602.06253v1`:
- Lemma `lem:negativity` (`ikt2_neg3_imp_neg`, `ikt2_neg2_imp`, `ikt2_neg2_all`, `ikt2_neg2_box`,
  `ikt2_neg2_bbox`);
- Proposition `cor:Neg-Transl-DNE` (`ikt2_neg2_negTrans_iff`, `ikt2_bot_iff_negTrans_bot`);
- Substitution coherence for `negTrans` under `IKt2`-equivalence (`ikt2_negTrans_subst0_iff`);
- Theorem `neg-trans-soundness` (`kt2_negTrans_sound`): `Kt2Provable A → IKt2Provable A.negTrans`.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Local Equation Lemmas and Auxiliary Syntax Facts -/

private theorem substProp_prop (P : ℕ) (C : Formula) (Q : ℕ) :
    Formula.substProp P C (.prop Q) = if Q = P then C else .prop Q := rfl
private theorem substProp_bvar (P : ℕ) (C : Formula) (i : ℕ) :
    Formula.substProp P C (.bvar i) = .bvar i := rfl
private theorem substProp_imp (P : ℕ) (C A B : Formula) :
    Formula.substProp P C (.imp A B) = .imp (Formula.substProp P C A) (Formula.substProp P C B) :=
  rfl
private theorem substProp_box (P : ℕ) (C A : Formula) :
    Formula.substProp P C (.box A) = .box (Formula.substProp P C A) := rfl
private theorem substProp_bbox (P : ℕ) (C A : Formula) :
    Formula.substProp P C (.bbox A) = .bbox (Formula.substProp P C A) := rfl
private theorem substProp_all (P : ℕ) (C A : Formula) :
    Formula.substProp P C (.all A) = .all (Formula.substProp P (C.shift 1 0) A) := rfl

private theorem shift_bvar (d c i : ℕ) :
    Formula.shift d c (.bvar i) = if c ≤ i then .bvar (i + d) else .bvar i := rfl
private theorem subst0_eq (A C : Formula) : A.subst0 C = A.psubst (Formula.consSubst C .bvar) :=
  rfl
private theorem consSubst_zero (C : Formula) (σ : ℕ → Formula) :
    Formula.consSubst C σ 0 = C := rfl
private theorem consSubst_succ (C : Formula) (σ : ℕ → Formula) (j : ℕ) :
    Formula.consSubst C σ (j + 1) = σ j := rfl
private theorem liftSubst_zero (σ : ℕ → Formula) : Formula.liftSubst σ 0 = .bvar 0 := rfl
private theorem liftSubst_succ (σ : ℕ → Formula) (j : ℕ) :
    Formula.liftSubst σ (j + 1) = (σ j).shift 1 0 := rfl
private theorem neg_eq (A : Formula) : A.neg = A.imp .bot := rfl
private theorem dia_eq (A : Formula) :
    A.dia = .all (.imp (.box (.imp (A.shift 1 0) (.bbox (.bvar 0)))) (.bvar 0)) := rfl

private theorem closedAt_substProp {k : ℕ} {P : ℕ} {C A : Formula}
    (hC : C.IsClosed) (hA : A.ClosedAt k) : (Formula.substProp P C A).ClosedAt k := by
  induction A generalizing k with
  | prop Q =>
    rw [substProp_prop]
    split_ifs
    · exact hC.mono (Nat.zero_le k)
    · trivial
  | bvar _ => exact hA
  | imp A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | box A ih => exact ih hA
  | bbox A ih => exact ih hA
  | all A ih =>
    change (Formula.substProp P (C.shift 1 0) A).ClosedAt (k + 1)
    rw [Formula.shift_closed hC]
    exact ih hA

private theorem substProp_shift (P : ℕ) {C : Formula} (hC : C.IsClosed)
    (d c : ℕ) (A : Formula) :
    Formula.substProp P C (A.shift d c) = (Formula.substProp P C A).shift d c := by
  induction A generalizing c with
  | prop Q =>
    rw [Formula.shift_prop, substProp_prop]
    split_ifs
    · exact (Formula.shift_closed hC).symm
    · rfl
  | bvar k =>
    rw [shift_bvar]
    by_cases hk : c ≤ k
    · simp only [ite_eq_left hk, substProp_bvar, shift_bvar]
    · simp only [ite_eq_right hk, substProp_bvar, shift_bvar]
  | imp A B ihA ihB =>
    rw [Formula.shift_imp, substProp_imp, ihA, ihB, substProp_imp, Formula.shift_imp]
  | box A ih =>
    rw [Formula.shift_box, substProp_box, ih, substProp_box, Formula.shift_box]
  | bbox A ih =>
    rw [Formula.shift_bbox, substProp_bbox, ih, substProp_bbox, Formula.shift_bbox]
  | all A ih =>
    rw [Formula.shift_all, substProp_all, Formula.shift_closed hC, ih, substProp_all,
      Formula.shift_closed hC, Formula.shift_all]

private theorem substProp_psubst (P : ℕ) {C : Formula} (hC : C.IsClosed)
    (σ : ℕ → Formula) (A : Formula) :
    Formula.substProp P C (A.psubst σ) =
      (Formula.substProp P C A).psubst (fun i => Formula.substProp P C (σ i)) := by
  induction A generalizing σ with
  | prop Q =>
    rw [Formula.psubst_prop, substProp_prop]
    split_ifs
    · rw [Formula.psubst_closed hC]
    · rfl
  | bvar _ => rfl
  | imp A B ihA ihB =>
    rw [Formula.psubst_imp, substProp_imp, ihA, ihB, substProp_imp, Formula.psubst_imp]
  | box A ih =>
    rw [Formula.psubst_box, substProp_box, ih, substProp_box, Formula.psubst_box]
  | bbox A ih =>
    rw [Formula.psubst_bbox, substProp_bbox, ih, substProp_bbox, Formula.psubst_bbox]
  | all A ih =>
    rw [Formula.psubst_all, substProp_all, Formula.shift_closed hC, ih, substProp_all,
      Formula.shift_closed hC, Formula.psubst_all]
    congr 1
    apply Formula.psubst_congr
    intro i
    cases i with
    | zero => rfl
    | succ j => rw [liftSubst_succ, liftSubst_succ, substProp_shift P hC]

private theorem substProp_subst0_prop (P Q : ℕ) {C : Formula} (hC : C.IsClosed)
    (hPQ : P ≠ Q) (A : Formula) :
    Formula.substProp P C (A.subst0 (.prop Q)) = (Formula.substProp P C A).subst0 (.prop Q) := by
  simp only [subst0_eq, substProp_psubst P hC]
  apply Formula.psubst_congr
  intro i
  cases i with
  | zero =>
    rw [consSubst_zero, substProp_prop, ite_eq_right hPQ.symm]
  | succ _ => rfl

private theorem substProp_subst0_self (P : ℕ) {C : Formula} (hC : C.IsClosed)
    {A : Formula} (hPA : P ∉ A.propSyms) :
    Formula.substProp P C (A.subst0 (.prop P)) = A.subst0 C := by
  rw [subst0_eq, substProp_psubst P hC, Formula.substProp_not_mem hPA, subst0_eq]
  apply Formula.psubst_congr
  intro i
  cases i with
  | zero => rw [consSubst_zero, consSubst_zero, substProp_prop, ite_eq_left rfl]
  | succ _ => rfl

private theorem negTrans_subst0_self (P : ℕ) {C : Formula} (hC : C.IsClosed)
    {A : Formula} (hPA : P ∉ A.propSyms) :
    Formula.substProp P C ((A.subst0 (.prop P)).negTrans) = A.negTrans.subst0 C := by
  rw [Formula.negTrans_subst0_prop, subst0_eq, substProp_psubst P hC]
  have hPA' : P ∉ A.negTrans.propSyms := by simpa using hPA
  rw [Formula.substProp_not_mem hPA', subst0_eq]
  apply Formula.psubst_congr
  intro i
  cases i with
  | zero => rw [consSubst_zero, consSubst_zero, substProp_prop, ite_eq_left rfl]
  | succ _ => rfl

private theorem substProp_propSyms_subset (P : ℕ) (C A : Formula) :
    (Formula.substProp P C A).propSyms ⊆ A.propSyms ∪ C.propSyms := by
  induction A generalizing C with
  | prop Q =>
    intro R hR
    rw [substProp_prop] at hR
    split_ifs at hR
    · exact Finset.mem_union_right _ hR
    · exact Finset.mem_union_left _ hR
  | bvar _ =>
    rw [substProp_bvar]
    exact Finset.empty_subset _
  | imp A B ihA ihB =>
    intro Q hQ
    rw [substProp_imp, Formula.propSyms_imp, Finset.mem_union] at hQ
    simp only [Formula.propSyms_imp, Finset.mem_union]
    rcases hQ with h | h
    · rcases Finset.mem_union.mp (ihA C h) with hA | hC
      · exact Or.inl (Or.inl hA)
      · exact Or.inr hC
    · rcases Finset.mem_union.mp (ihB C h) with hB | hC
      · exact Or.inl (Or.inr hB)
      · exact Or.inr hC
  | box A ih =>
    intro Q hQ
    rw [substProp_box, Formula.propSyms_box] at hQ
    exact ih C hQ
  | bbox A ih =>
    intro Q hQ
    rw [substProp_bbox, Formula.propSyms_bbox] at hQ
    exact ih C hQ
  | all A ih =>
    intro Q hQ
    rw [substProp_all, Formula.propSyms_all] at hQ
    have hsub := ih (C.shift 1 0) hQ
    simpa [Formula.propSyms_all, Formula.propSyms_shift] using hsub

private theorem swapBox_negTrans (A : Formula) :
    A.swapBox.negTrans = A.negTrans.swapBox := by
  induction A with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB =>
    rw [Formula.swapBox_imp, Formula.negTrans_imp, ihA, ihB, Formula.negTrans_imp,
      Formula.swapBox_imp]
  | box A ih =>
    rw [Formula.swapBox_box, Formula.negTrans_bbox, ih, Formula.negTrans_box, Formula.swapBox_box]
  | bbox A ih =>
    rw [Formula.swapBox_bbox, Formula.negTrans_box, ih, Formula.negTrans_bbox, Formula.swapBox_bbox]
  | all A ih =>
    rw [Formula.swapBox_all, Formula.negTrans_all, ih, Formula.negTrans_all, Formula.swapBox_all]

/-! ### Negativity Lemma (`lem:negativity`, Section 8.1) -/

/-- Triple negation elimination `¬¬¬A → ¬A` in `IKt2`. -/
theorem ikt2_neg3_imp_neg {A : Formula} (hA : A.IsClosed) :
    IKt2Provable (A.neg.neg.neg.imp A.neg) :=
  ikt2_imp_left (ikt2_imp_swap (ikt2_imp_refl (Formula.isClosed_neg hA))) Formula.isClosed_bot

/-- Double negation distribution over implication `¬¬(A → B) → (¬¬A → ¬¬B)` in `IKt2`. -/
theorem ikt2_neg2_imp {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.imp B).neg.neg.imp (A.neg.neg.imp B.neg.neg)) := by
  have hAB := Formula.isClosed_imp hA hB
  have hAn := Formula.isClosed_neg hA
  have hBn := Formula.isClosed_neg hB
  have hABn := Formula.isClosed_neg hAB
  have hc1 : IKt2Provable (B.neg.imp ((A.imp B).imp A.neg)) :=
    ikt2_imp_swap (ikt2_imp_comp hA hB Formula.isClosed_bot)
  have hc2 : IKt2Provable (((A.imp B).imp A.neg).imp (A.neg.neg.imp (A.imp B).neg)) :=
    ikt2_imp_comp hAB hAn Formula.isClosed_bot
  have hc3 : IKt2Provable (A.neg.neg.imp (B.neg.imp (A.imp B).neg)) :=
    ikt2_imp_swap (ikt2_imp_trans hc1 hc2)
  have hcomp : IKt2Provable (A.neg.neg.imp ((A.imp B).neg.neg.imp B.neg.neg)) :=
    ikt2_imp_trans hc3 (ikt2_imp_comp hBn hABn Formula.isClosed_bot)
  exact ikt2_imp_swap hcomp

/-- Double negation shift over universal quantifiers `¬¬(∀ X, A) → ∀ X, ¬¬A` in `IKt2`. -/
theorem ikt2_neg2_all {A : Formula} (hA : A.ClosedAt 1) :
    IKt2Provable (A.all.neg.neg.imp A.neg.neg.all) := by
  let P := Formula.freshNat A.propSyms
  have hP : P ∉ A.propSyms := Formula.freshNat_not_mem A.propSyms
  have hca : IKt2Provable (A.all.imp (A.subst0 (.prop P))) := .axCA hA trivial
  have hnn : IKt2Provable (A.all.neg.neg.imp (A.subst0 (.prop P)).neg.neg) :=
    ikt2_imp_left (ikt2_imp_left hca Formula.isClosed_bot) Formula.isClosed_bot
  have hsub : (A.neg.neg).subst0 (.prop P) = (A.subst0 (.prop P)).neg.neg := rfl
  exact ikt2_gen_imp P (Formula.isClosed_neg (Formula.isClosed_neg hA))
    (Formula.closedAt_neg (Formula.closedAt_neg hA)) (by simpa using hP) (by simpa using hP)
    (hsub ▸ hnn)

/-- Double negation shift over forward box `¬¬(□A) → □(¬¬A)` in `IKt2`. -/
theorem ikt2_neg2_box {A : Formula} (hA : A.IsClosed) :
    IKt2Provable (A.box.neg.neg.imp A.neg.neg.box) := by
  have hAn := Formula.isClosed_neg hA
  have h0 : IKt2Provable (A.imp (A.neg.imp .bot)) := ikt2_imp_swap (ikt2_imp_refl hAn)
  have h1 : IKt2Provable (A.box.imp (A.neg.imp .bot).box) := ikt2_box_map h0
  have h2 : IKt2Provable (A.box.imp (A.neg.dia.imp Formula.bot.dia)) :=
    ikt2_imp_trans h1 (.axDDia hAn Formula.isClosed_bot)
  have h3 : IKt2Provable (A.box.imp (A.neg.dia.imp .bot)) :=
    ikt2_imp_trans h2 (ikt2_imp_right (Formula.isClosed_dia hAn) ikt2_dia_bot)
  have h4 : IKt2Provable (A.neg.dia.imp A.box.neg) := ikt2_imp_swap h3
  have h5 : IKt2Provable (A.box.neg.neg.imp (A.neg.dia.imp .bot)) :=
    ikt2_imp_left h4 Formula.isClosed_bot
  have h6 : IKt2Provable (A.box.neg.neg.imp (A.neg.dia.imp Formula.bot.box)) :=
    ikt2_imp_trans h5 (ikt2_imp_right (Formula.isClosed_dia hAn)
      (ikt2_bot_elim (Formula.isClosed_box Formula.isClosed_bot)))
  exact ikt2_imp_trans h6 (ikt2_dia_imp_box hAn Formula.isClosed_bot)

/-- Double negation shift over backward box `¬¬(■A) → ■(¬¬A)` in `IKt2`. -/
theorem ikt2_neg2_bbox {A : Formula} (hA : A.IsClosed) :
    IKt2Provable (A.bbox.neg.neg.imp A.neg.neg.bbox) := by
  simpa using ikt2_swapBox (ikt2_neg2_box (Formula.closedAt_swapBox hA))

/-! ### Double-Negation Stability of Negative Translations (`cor:Neg-Transl-DNE`) -/

private theorem ikt2_neg2_negTrans_aux (n : ℕ) :
    ∀ A : Formula, A.size ≤ n → A.IsClosed →
      IKt2Provable (A.negTrans.neg.neg.imp A.negTrans) := by
  induction n with
  | zero =>
    intro A hsz _
    exact absurd A.size_pos (Nat.not_lt_of_ge hsz)
  | succ n ih =>
    intro A hsz hA
    cases A with
    | prop P =>
      change IKt2Provable ((Formula.prop P).neg.neg.neg.neg.imp (Formula.prop P).neg.neg)
      exact ikt2_neg3_imp_neg (Formula.isClosed_neg (A := .prop P) trivial)
    | bvar i => exact absurd hA (Nat.not_lt_zero _)
    | imp A B =>
      simp only [Formula.size_imp] at hsz
      have ihA := ih A (by omega) hA.1
      have ihB := ih B (by omega) hA.2
      have hAN := Formula.isClosed_negTrans hA.1
      have hBN := Formula.isClosed_negTrans hA.2
      have hfwd : IKt2Provable (A.negTrans.imp A.negTrans.neg.neg) :=
        ikt2_imp_swap (ikt2_imp_refl (Formula.isClosed_neg hAN))
      have hlift : IKt2Provable ((A.negTrans.neg.neg.imp B.negTrans.neg.neg).imp
          (A.negTrans.imp B.negTrans)) :=
        ikt2_imp_congr hfwd ihB
      exact ikt2_imp_trans (ikt2_neg2_imp hAN hBN) hlift
    | box A =>
      simp only [Formula.size_box] at hsz
      have ihA := ih A (by omega) hA
      exact ikt2_imp_trans (ikt2_neg2_box (Formula.isClosed_negTrans hA)) (ikt2_box_map ihA)
    | bbox A =>
      simp only [Formula.size_bbox] at hsz
      have ihA := ih A (by omega) hA
      exact ikt2_imp_trans (ikt2_neg2_bbox (Formula.isClosed_negTrans hA)) (ikt2_bbox_map ihA)
    | all A =>
      simp only [Formula.size_all] at hsz
      let P := Formula.freshNat A.propSyms
      have hP : P ∉ A.propSyms := Formula.freshNat_not_mem A.propSyms
      have hAP : (A.subst0 (.prop P)).IsClosed := Formula.isClosed_subst0 hA trivial
      have ihAP := ih (A.subst0 (.prop P)) (by rw [Formula.size_subst0_prop]; omega) hAP
      have hAn := Formula.closedAt_negTrans hA
      have h1 : IKt2Provable (A.negTrans.all.neg.neg.imp A.negTrans.neg.neg.all) :=
        ikt2_neg2_all hAn
      have h2 : IKt2Provable (A.negTrans.neg.neg.all.imp (A.negTrans.subst0 (.prop P)).neg.neg) :=
        .axCA (Formula.closedAt_neg (Formula.closedAt_neg hAn)) trivial
      have h3 : IKt2Provable (A.negTrans.all.neg.neg.imp (A.negTrans.subst0 (.prop P))) :=
        ikt2_imp_trans (ikt2_imp_trans h1 h2) (Formula.negTrans_subst0_prop A P ▸ ihAP)
      exact ikt2_gen_imp P (Formula.isClosed_neg (Formula.isClosed_neg hAn)) hAn
        (by simpa using hP) (by simpa using hP) h3

/-- Proposition `cor:Neg-Transl-DNE` (part 1): `IKt2` proves `¬¬A^N ↔ A^N` for closed `A`. -/
theorem ikt2_neg2_negTrans_iff {A : Formula} (hA : A.IsClosed) :
    IKt2Provable (A.negTrans.neg.neg.iff A.negTrans) :=
  have hAN := Formula.isClosed_negTrans hA
  ikt2_iff_intro (ikt2_neg2_negTrans_aux A.size A le_rfl hA)
    (ikt2_imp_swap (ikt2_imp_refl (Formula.isClosed_neg hAN)))

/-- Proposition `cor:Neg-Transl-DNE` (part 2): `IKt2` proves `⊥ ↔ ⊥^N`. -/
theorem ikt2_bot_iff_negTrans_bot :
    IKt2Provable (Formula.bot.iff Formula.bot.negTrans) := by
  have hbotN : Formula.bot.negTrans = (Formula.bvar 0).neg.neg.all := rfl
  have hfwd : IKt2Provable (Formula.bot.imp Formula.bot.negTrans) :=
    ikt2_bot_elim (Formula.isClosed_negTrans Formula.isClosed_bot)
  have hca : IKt2Provable (Formula.bot.negTrans.imp Formula.bot.neg.neg) :=
    hbotN ▸ .axCA (A := (Formula.bvar 0).neg.neg)
      (Formula.closedAt_neg (Formula.closedAt_neg (k := 1) (Nat.zero_lt_succ 0)))
      Formula.isClosed_bot
  have hbwd : IKt2Provable (Formula.bot.negTrans.imp Formula.bot) :=
    ikt2_imp_trans hca (ikt2_imp_mp_left (ikt2_imp_refl Formula.isClosed_bot) Formula.isClosed_bot)
  exact ikt2_iff_intro hfwd hbwd

/-! ### Substitution Congruence for `negTrans` in `IKt2` -/

private theorem ikt2_negTrans_substProp_aux (n : ℕ) :
    ∀ (P : ℕ) (C A : Formula), A.size ≤ n → A.IsClosed → C.IsClosed →
      IKt2Provable ((Formula.substProp P C A).negTrans.iff
        (Formula.substProp P C.negTrans A.negTrans)) := by
  induction n with
  | zero =>
    intro _ _ A hsz _ _
    exact absurd A.size_pos (Nat.not_lt_of_ge hsz)
  | succ n ih =>
    intro P C A hsz hA hC
    have hCN := Formula.isClosed_negTrans hC
    cases A with
    | prop R =>
      by_cases hRP : R = P
      · subst hRP
        rw [substProp_prop, ite_eq_left rfl, Formula.negTrans_prop, neg_eq, neg_eq,
          substProp_imp, substProp_imp, substProp_prop, ite_eq_left rfl,
          Formula.substProp_not_mem (by simp)]
        exact ikt2_iff_symm (ikt2_neg2_negTrans_iff hC)
      · rw [substProp_prop, ite_eq_right hRP, Formula.negTrans_prop, neg_eq, neg_eq,
          substProp_imp, substProp_imp, substProp_prop, ite_eq_right hRP,
          Formula.substProp_not_mem (by simp)]
        exact ikt2_iff_refl (Formula.isClosed_neg (Formula.isClosed_neg (A := .prop R) trivial))
    | bvar i => exact absurd hA (Nat.not_lt_zero _)
    | imp A B =>
      simp only [Formula.size_imp] at hsz
      rw [substProp_imp, Formula.negTrans_imp, Formula.negTrans_imp, substProp_imp]
      exact ikt2_iff_imp_congr (ih P C A (by omega) hA.1 hC) (ih P C B (by omega) hA.2 hC)
    | box A =>
      simp only [Formula.size_box] at hsz
      rw [substProp_box, Formula.negTrans_box, Formula.negTrans_box, substProp_box]
      exact ikt2_iff_box_congr (ih P C A (by omega) hA hC)
    | bbox A =>
      simp only [Formula.size_bbox] at hsz
      rw [substProp_bbox, Formula.negTrans_bbox, Formula.negTrans_bbox, substProp_bbox]
      exact ikt2_iff_bbox_congr (ih P C A (by omega) hA hC)
    | all A =>
      simp only [Formula.size_all] at hsz
      let Q := Formula.freshNat (A.propSyms ∪ C.propSyms ∪ {P})
      have hQmem := Formula.freshNat_not_mem (A.propSyms ∪ C.propSyms ∪ {P})
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hQmem
      have hQA : Q ∉ A.propSyms := hQmem.1.1
      have hQC : Q ∉ C.propSyms := hQmem.1.2
      have hQP : Q ≠ P := hQmem.2
      have hAP := ih P C (A.subst0 (.prop Q)) (by rw [Formula.size_subst0_prop]; omega)
        (Formula.isClosed_subst0 hA trivial) hC
      have hLHS : (Formula.substProp P C (A.subst0 (.prop Q))).negTrans =
          ((Formula.substProp P C A).subst0 (.prop Q)).negTrans := by
        rw [substProp_subst0_prop P Q hC hQP.symm A]
      have hRHS : Formula.substProp P C.negTrans ((A.subst0 (.prop Q)).negTrans) =
          (Formula.substProp P C.negTrans A.negTrans).subst0 (.prop Q) := by
        rw [Formula.negTrans_subst0_prop, substProp_subst0_prop P Q hCN hQP.symm A.negTrans]
      rw [hLHS, Formula.negTrans_subst0_prop, hRHS] at hAP
      have hC1 : (Formula.substProp P C A).negTrans.ClosedAt 1 :=
        Formula.closedAt_negTrans (closedAt_substProp hC hA)
      have hC2 : (Formula.substProp P C.negTrans A.negTrans).ClosedAt 1 :=
        closedAt_substProp hCN (Formula.closedAt_negTrans hA)
      have hQ1 : Q ∉ (Formula.substProp P C A).negTrans.propSyms := by
        intro hmem
        simp only [Formula.propSyms_negTrans] at hmem
        have hsub := substProp_propSyms_subset P C A hmem
        simp only [Finset.mem_union] at hsub
        exact hsub.elim hQA hQC
      have hQ2 : Q ∉ (Formula.substProp P C.negTrans A.negTrans).propSyms := by
        intro hmem
        have hsub := substProp_propSyms_subset P C.negTrans A.negTrans hmem
        simp only [Finset.mem_union, Formula.propSyms_negTrans] at hsub
        exact hsub.elim hQA hQC
      rw [substProp_all, Formula.shift_closed hC, Formula.negTrans_all,
        Formula.negTrans_all, substProp_all, Formula.shift_closed hCN]
      exact ikt2_iff_all_congr Q hC1 hC2 hQ1 hQ2 hAP

/-- Equivalence `(A[C/X])^N ↔ A^N[C^N/X]` in `IKt2` for `ClosedAt 1 A` and closed `C`. -/
theorem ikt2_negTrans_subst0_iff {A C : Formula} (hA : A.ClosedAt 1) (hC : C.IsClosed) :
    IKt2Provable ((A.subst0 C).negTrans.iff (A.negTrans.subst0 C.negTrans)) := by
  let P := Formula.freshNat A.propSyms
  have hP : P ∉ A.propSyms := Formula.freshNat_not_mem A.propSyms
  have h := ikt2_negTrans_substProp_aux (A.subst0 (.prop P)).size P C (A.subst0 (.prop P))
    le_rfl (Formula.isClosed_subst0 hA trivial) hC
  rwa [substProp_subst0_self P hC hP, negTrans_subst0_self P (Formula.isClosed_negTrans hC) hP]
    at h

/-! ### Soundness of the Negative Translation (`neg-trans-soundness`) -/

private theorem ikt2_negTrans_adjBBoxDia {A : Formula} (hA : A.IsClosed) :
    IKt2Provable (A.negTrans.imp A.dia.negTrans.bbox) := by
  have hAN := Formula.isClosed_negTrans hA
  let P := Formula.freshNat A.propSyms
  have hPA : P ∉ A.propSyms := Formula.freshNat_not_mem A.propSyms
  have hPAN : P ∉ A.negTrans.propSyms := by simpa using hPA
  let body := Formula.imp (.box (.imp (A.negTrans.shift 1 0) (.bbox (Formula.bvar 0).neg.neg)))
    (Formula.bvar 0).neg.neg
  have hbodyC : body.ClosedAt 1 :=
    ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hAN,
      Formula.closedAt_neg (Formula.closedAt_neg (k := 1) (Nat.zero_lt_succ 0))⟩,
      Formula.closedAt_neg (Formula.closedAt_neg (k := 1) (Nat.zero_lt_succ 0))⟩
  have hPdia : IKt2Provable (A.negTrans.dia.imp (body.subst0 (Formula.prop P))) := by
    let origBody := Formula.imp (.box (.imp (A.negTrans.shift 1 0) (.bbox (Formula.bvar 0))))
      (Formula.bvar 0)
    have horigC : origBody.ClosedAt 1 :=
      ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hAN, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩
    have hca : IKt2Provable (A.negTrans.dia.imp (origBody.subst0 (Formula.prop P).neg.neg)) :=
      .axCA horigC (Formula.isClosed_neg (Formula.isClosed_neg (A := .prop P) trivial))
    have hsub1 : origBody.subst0 (Formula.prop P).neg.neg =
        .imp (.box (.imp A.negTrans (.bbox (Formula.prop P).neg.neg)))
          (Formula.prop P).neg.neg := by
      simp [origBody, Formula.subst0_shift1]
    have hsub2 : body.subst0 (Formula.prop P) =
        .imp (.box (.imp A.negTrans (.bbox (Formula.prop P).neg.neg)))
          (Formula.prop P).neg.neg := by
      simp [body, neg_eq, Formula.subst0_closed Formula.isClosed_bot, Formula.subst0_shift1]
    rw [hsub1] at hca
    rwa [hsub2]
  have hgen : IKt2Provable (A.negTrans.dia.imp body.all) :=
    ikt2_gen_imp P (Formula.isClosed_dia hAN) hbodyC (by simpa using hPAN)
      (by simpa [body] using hPAN) hPdia
  have heq : A.dia.negTrans = body.all := by
    rw [dia_eq, Formula.negTrans_all, Formula.negTrans_imp, Formula.negTrans_box,
      Formula.negTrans_imp, Formula.negTrans_shift, Formula.negTrans_bbox, Formula.negTrans_bvar]
  rw [heq]
  exact ikt2_imp_trans (.axAdjBBoxDia hAN) (ikt2_bbox_map hgen)

private theorem ikt2_negTrans_of_ikt2Core {A : Formula} (h : IKt2CoreProvable A) :
    IKt2Provable A.negTrans := by
  induction h with
  | axK hA hB => exact .axK (Formula.isClosed_negTrans hA) (Formula.isClosed_negTrans hB)
  | axS hA hB hC =>
    exact .axS (Formula.isClosed_negTrans hA) (Formula.isClosed_negTrans hB)
      (Formula.isClosed_negTrans hC)
  | axFunAll hA hB =>
    exact .axFunAll (Formula.closedAt_negTrans hA) (Formula.closedAt_negTrans hB)
  | axVac hA => exact .axVac (Formula.isClosed_negTrans hA)
  | axCA hA hC =>
    have hca := IKt2Provable.axCA (Formula.closedAt_negTrans hA) (Formula.isClosed_negTrans hC)
    exact ikt2_imp_trans hca (ikt2_iff_mpr (ikt2_negTrans_subst0_iff hA hC))
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen P hA hP _ ih =>
    rw [Formula.negTrans_subst0_prop] at ih
    exact .gen P (Formula.closedAt_negTrans hA) (by simpa using hP) ih
  | axDBox hA hB => exact .axDBox (Formula.isClosed_negTrans hA) (Formula.isClosed_negTrans hB)
  | axDBBox hA hB => exact .axDBBox (Formula.isClosed_negTrans hA) (Formula.isClosed_negTrans hB)
  | necBox _ ih => exact .necBox ih
  | necBBox _ ih => exact .necBBox ih
  | axAdjBoxBdia hA =>
    have h := ikt2_swapBox (ikt2_negTrans_adjBBoxDia (Formula.closedAt_swapBox hA))
    simp only [Formula.swapBox_imp, Formula.swapBox_bbox, ← swapBox_negTrans,
      Formula.swapBox_dia, Formula.swapBox_involutive] at h
    exact h
  | axAdjBBoxDia hA => exact ikt2_negTrans_adjBBoxDia hA

/-- Theorem `neg-trans-soundness` (Section 8.1): classical provability in `Kt2` embeds into
intuitionistic provability in `IKt2` via the Gödel–Gentzen negative translation `A^N`. -/
theorem kt2_negTrans_sound {A : Formula} (h : Kt2Provable A) : IKt2Provable A.negTrans := by
  induction h with
  | ofIKt2 h => exact ikt2_negTrans_of_ikt2Core (ikt2Core_iff_ikt2.mpr h)
  | @axDNE A₀ hA =>
    have hbot := ikt2_iff_mpr ikt2_bot_iff_negTrans_bot
    have hAN := Formula.isClosed_negTrans hA
    have inner : IKt2Provable (A₀.negTrans.neg.imp (A₀.negTrans.imp Formula.bot.negTrans)) :=
      ikt2_imp_right hAN (ikt2_iff_mp ikt2_bot_iff_negTrans_bot)
    have himp1 : IKt2Provable
        (((A₀.negTrans.imp Formula.bot.negTrans).imp Formula.bot.negTrans).imp
          A₀.negTrans.neg.neg) :=
      ikt2_imp_trans (ikt2_imp_left inner (Formula.isClosed_negTrans Formula.isClosed_bot))
        (ikt2_imp_right (Formula.isClosed_neg hAN) hbot)
    exact ikt2_imp_trans himp1 (ikt2_iff_mp (ikt2_neg2_negTrans_iff hA))
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen P hA hP _ ih =>
    rw [Formula.negTrans_subst0_prop] at ih
    exact .gen P (Formula.closedAt_negTrans hA) (by simpa using hP) ih
  | necBox _ ih => exact .necBox ih
  | necBBox _ ih => exact .necBBox ih

end

end Papers.arxiv_2602_06253
