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

public import Papers.arxiv_2602_06253.AxiomaticsCore

/-!
# Derived Properties of `IKt2` and Classical Theory `Kt2`

Formalizes Sections 2.2–2.4 of `arXiv:2602.06253v1`:
- the intuitionistic second-order modal helper library (`ikt2_imp_*`, `ikt2_bot_elim`,
  `ikt2_top*`, `ikt2_and_*`, `ikt2_or_*`, `ikt2_iff_*`, modal congruences);
- Barcan-like distributivity (`ikt2_box_dist_forall`, `ikt2_forall_dist_box`), derived `IKt`
  principles, and repaired `prop:IK-thm` (`ikt2_dia_imp_repaired`, `ikt2_bdia_imp_repaired`);
- the classical extension `Kt2Provable` by double-negation elimination and classical De Morgan /
  modal duality equivalences.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Intuitionistic Second-Order Modal Helper Library -/

/-- Implication reflexivity `A → A` in `IKt2`. -/
theorem ikt2_imp_refl {A : Formula} (hA : A.IsClosed) : IKt2Provable (A.imp A) :=
  .mp (.mp (.axS (B := A.imp A) hA (Formula.isClosed_imp hA hA) hA)
    (.axK hA (Formula.isClosed_imp hA hA))) (.axK hA hA)

/-- Covariant implication lifting `B → C ⊢ (A → B) → (A → C)`. -/
theorem ikt2_imp_right {A B C : Formula} (hA : A.IsClosed) (h : IKt2Provable (B.imp C)) :
    IKt2Provable ((A.imp B).imp (A.imp C)) :=
  have ⟨hB, hC⟩ := ikt2_isClosed h
  .mp (.axS hA hB hC) (.mp (.axK (Formula.isClosed_imp hB hC) hA) h)

/-- Implication transitivity `A → B, B → C ⊢ A → C`. -/
theorem ikt2_imp_trans {A B C : Formula}
    (h1 : IKt2Provable (A.imp B)) (h2 : IKt2Provable (B.imp C)) :
    IKt2Provable (A.imp C) :=
  .mp (ikt2_imp_right (ikt2_isClosed h1).1 h2) h1

/-- Hypothesis exchange `A → B → C ⊢ B → A → C`. -/
theorem ikt2_imp_swap {A B C : Formula} (h : IKt2Provable (A.imp (B.imp C))) :
    IKt2Provable (B.imp (A.imp C)) :=
  have ⟨hA, hB, hC⟩ := ikt2_isClosed h
  ikt2_imp_trans (.axK hB hA) (.mp (.axS hA hB hC) h)

/-- Internalized implication composition `(A → B) → (B → C) → (A → C)`. -/
theorem ikt2_imp_comp {A B C : Formula} (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable ((A.imp B).imp ((B.imp C).imp (A.imp C))) :=
  ikt2_imp_swap (ikt2_imp_trans (.axK (Formula.isClosed_imp hB hC) hA) (.axS hA hB hC))

/-- Left modus-ponens application `A ⊢ (A → B) → B`. -/
theorem ikt2_imp_mp_left {A B : Formula} (hA : IKt2Provable A) (hB : B.IsClosed) :
    IKt2Provable ((A.imp B).imp B) :=
  .mp (ikt2_imp_swap (ikt2_imp_refl (Formula.isClosed_imp (ikt2_isClosed hA) hB))) hA

/-- Contravariant implication lifting `A' → A ⊢ (A → B) → (A' → B)`. -/
theorem ikt2_imp_left {A A' B : Formula} (h : IKt2Provable (A'.imp A)) (hB : B.IsClosed) :
    IKt2Provable ((A.imp B).imp (A'.imp B)) :=
  have ⟨hA', hA⟩ := ikt2_isClosed h
  .mp (ikt2_imp_comp hA' hA hB) h

/-- Congruence of implication `A' → A, B → B' ⊢ (A → B) → (A' → B')`. -/
theorem ikt2_imp_congr {A A' B B' : Formula}
    (h1 : IKt2Provable (A'.imp A)) (h2 : IKt2Provable (B.imp B')) :
    IKt2Provable ((A.imp B).imp (A'.imp B')) :=
  ikt2_imp_trans (ikt2_imp_left h1 (ikt2_isClosed h2).1) (ikt2_imp_right (ikt2_isClosed h1).1 h2)

/-- Internalized `S`-combinator rule `A → B → C, A → B ⊢ A → C`. -/
theorem ikt2_imp_s {A B C : Formula}
    (h1 : IKt2Provable (A.imp (B.imp C))) (h2 : IKt2Provable (A.imp B)) :
    IKt2Provable (A.imp C) :=
  have ⟨hA, hB, hC⟩ := ikt2_isClosed h1
  .mp (.mp (.axS hA hB hC) h1) h2

/-- Ex falso quodlibet `⊥ → A`. -/
theorem ikt2_bot_elim {A : Formula} (hA : A.IsClosed) : IKt2Provable (Formula.bot.imp A) :=
  .axCA (Nat.zero_lt_succ 0) hA

/-- Provability of `⊤`. -/
theorem ikt2_top : IKt2Provable Formula.top :=
  ikt2_imp_refl Formula.isClosed_bot

/-- Weakening into truth `A → ⊤`. -/
theorem ikt2_imp_top {A : Formula} (hA : A.IsClosed) : IKt2Provable (A.imp Formula.top) :=
  .mp (.axK Formula.isClosed_top hA) ikt2_top

/-- Eliminating a `⊤` hypothesis `⊤ → A ⊢ A`. -/
theorem ikt2_top_imp_elim {A : Formula} (h : IKt2Provable (Formula.top.imp A)) : IKt2Provable A :=
  .mp h ikt2_top

/-- Generalized implication introduction `A → B[P/X] ⊢ A → ∀ X B` for fresh `P`. -/
theorem ikt2_gen_imp {A B : Formula} (P : ℕ) (hA : A.IsClosed) (hB : Formula.ClosedAt 1 B)
    (hPA : P ∉ A.propSyms) (hPB : P ∉ B.propSyms)
    (h : IKt2Provable (A.imp (B.subst0 (Formula.prop P)))) : IKt2Provable (A.imp B.all) := by
  have hsubst : (A.imp B).subst0 (Formula.prop P) = A.imp (B.subst0 (Formula.prop P)) := by
    simp [Formula.subst0_closed hA]
  have hgen : IKt2Provable (A.imp B).all :=
    .gen P ⟨hA.mono (Nat.zero_le 1), hB⟩ (by simp [hPA, hPB]) (hsubst ▸ h)
  exact ikt2_imp_trans (.axVac hA) (.mp (.axFunAll (hA.mono (Nat.zero_le 1)) hB) hgen)

private def andBody (A B : Formula) : Formula :=
  .imp (.imp (A.shift 1 0) (.imp (B.shift 1 0) (.bvar 0))) (.bvar 0)

private theorem closedAt_andBody {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    Formula.ClosedAt 1 (andBody A B) :=
  ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hA,
    ⟨Formula.closedAt_shift (d := 1) (c := 0) hB, Nat.zero_lt_succ 0⟩⟩, Nat.zero_lt_succ 0⟩

private theorem subst0_andBody (A B C : Formula) :
    (andBody A B).subst0 C = .imp (.imp A (.imp B C)) C := by
  simp [andBody, Formula.subst0_shift1]

private def orBody (A B : Formula) : Formula :=
  .imp (.imp (A.shift 1 0) (.bvar 0)) (.imp (.imp (B.shift 1 0) (.bvar 0)) (.bvar 0))

private theorem closedAt_orBody {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    Formula.ClosedAt 1 (orBody A B) :=
  ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hA, Nat.zero_lt_succ 0⟩,
    ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hB, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩⟩

private theorem subst0_orBody (A B C : Formula) :
    (orBody A B).subst0 C = .imp (.imp A C) (.imp (.imp B C) C) := by
  simp [orBody, Formula.subst0_shift1]

/-- Conjunction introduction `A → B → A ∧ B`. -/
theorem ikt2_and_intro {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable (A.imp (B.imp (A.and B))) := by
  let P := Formula.freshNat (A.propSyms ∪ B.propSyms)
  have hPA : P ∉ A.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_left _ hm)
  have hPB : P ∉ B.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_right _ hm)
  have hP : (Formula.prop P).IsClosed := trivial
  have hBP : (B.imp (.prop P)).IsClosed := Formula.isClosed_imp hB hP
  have hABP : (A.imp (B.imp (.prop P))).IsClosed := Formula.isClosed_imp hA hBP
  have heval1 := ikt2_imp_swap (ikt2_imp_refl hABP)
  have heval2 := ikt2_imp_swap (ikt2_imp_refl hBP)
  have hcomp := ikt2_imp_comp hABP hBP hP
  have hstep2 := ikt2_imp_swap (ikt2_imp_trans heval2 (ikt2_imp_swap (ikt2_imp_trans heval1 hcomp)))
  have hsubst : (B.imp (andBody A B)).subst0 (.prop P) =
      .imp B (.imp (.imp A (.imp B (.prop P))) (.prop P)) := by
    simp [andBody, Formula.subst0_closed hB, Formula.subst0_shift1]
  have hgen : IKt2Provable (A.imp (B.imp (andBody A B)).all) :=
    ikt2_gen_imp P hA ⟨hB.mono (Nat.zero_le 1), closedAt_andBody hA hB⟩
      hPA (by simp [andBody, hPA, hPB]) (hsubst ▸ hstep2)
  have hlift : IKt2Provable ((B.imp (andBody A B)).all.imp (B.imp (A.and B))) :=
    ikt2_imp_swap (ikt2_imp_trans (.axVac hB)
      (ikt2_imp_swap (.axFunAll (hB.mono (Nat.zero_le 1)) (closedAt_andBody hA hB))))
  exact ikt2_imp_trans hgen hlift

/-- Conjunction introduction from two conditional proofs `G → A, G → B ⊢ G → A ∧ B`. -/
theorem ikt2_and_intro_imp {G A B : Formula}
    (h1 : IKt2Provable (G.imp A)) (h2 : IKt2Provable (G.imp B)) :
    IKt2Provable (G.imp (A.and B)) :=
  have ⟨_, hA⟩ := ikt2_isClosed h1
  have ⟨_, hB⟩ := ikt2_isClosed h2
  ikt2_imp_s (ikt2_imp_trans h1 (ikt2_and_intro hA hB)) h2

/-- Left conjunction projection `(A ∧ B) → A`. -/
theorem ikt2_and_elim_l {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.and B).imp A) :=
  ikt2_imp_trans (subst0_andBody A B A ▸ IKt2Provable.axCA (closedAt_andBody hA hB) hA)
    (ikt2_imp_mp_left (.axK hA hB) hA)

/-- Right conjunction projection `(A ∧ B) → B`. -/
theorem ikt2_and_elim_r {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.and B).imp B) :=
  ikt2_imp_trans (subst0_andBody A B B ▸ IKt2Provable.axCA (closedAt_andBody hA hB) hB)
    (ikt2_imp_mp_left (.mp (.axK (Formula.isClosed_imp hB hB) hA) (ikt2_imp_refl hB)) hB)

/-- Currying `((A ∧ B) → C) → (A → B → C)`. -/
theorem ikt2_and_curry {A B C : Formula} (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable (((A.and B).imp C).imp (A.imp (B.imp C))) :=
  ikt2_imp_swap (ikt2_imp_trans (ikt2_and_intro hA hB)
    (ikt2_imp_comp hB (Formula.isClosed_and hA hB) hC))

/-- Uncurrying `(A → B → C) → ((A ∧ B) → C)`. -/
theorem ikt2_and_uncurry {A B C : Formula} (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable ((A.imp (B.imp C)).imp ((A.and B).imp C)) :=
  have h1 := ikt2_imp_left (ikt2_and_elim_l hA hB) (Formula.isClosed_imp hB hC)
  have h2 := ikt2_imp_trans h1 (.axS (Formula.isClosed_and hA hB) hB hC)
  .mp (ikt2_imp_swap h2) (ikt2_and_elim_r hA hB)

private theorem isClosed_of_iff {A B : Formula} (h : (A.iff B).IsClosed) :
    A.IsClosed ∧ B.IsClosed := by
  have h1 : (Formula.subst0 ((A.imp B).shift 1 0) Formula.bot).IsClosed :=
    Formula.closedAt_subst0 h.1.1 Formula.isClosed_bot
  rwa [Formula.subst0_shift1] at h1

/-- Equivalence introduction `A → B, B → A ⊢ A ↔ B`. -/
theorem ikt2_iff_intro {A B : Formula}
    (h1 : IKt2Provable (A.imp B)) (h2 : IKt2Provable (B.imp A)) :
    IKt2Provable (A.iff B) :=
  .mp (.mp (ikt2_and_intro (ikt2_isClosed h1) (ikt2_isClosed h2)) h1) h2

/-- Forward elimination of equivalence `(A ↔ B) ⊢ A → B`. -/
theorem ikt2_iff_mp {A B : Formula} (h : IKt2Provable (A.iff B)) : IKt2Provable (A.imp B) :=
  have ⟨hA, hB⟩ := isClosed_of_iff (ikt2_isClosed h)
  .mp (ikt2_and_elim_l (Formula.isClosed_imp hA hB) (Formula.isClosed_imp hB hA)) h

/-- Backward elimination of equivalence `(A ↔ B) ⊢ B → A`. -/
theorem ikt2_iff_mpr {A B : Formula} (h : IKt2Provable (A.iff B)) : IKt2Provable (B.imp A) :=
  have ⟨hA, hB⟩ := isClosed_of_iff (ikt2_isClosed h)
  .mp (ikt2_and_elim_r (Formula.isClosed_imp hA hB) (Formula.isClosed_imp hB hA)) h

/-- Commutativity of conjunction `(A ∧ B) ↔ (B ∧ A)`. -/
theorem ikt2_and_comm {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.and B).iff (B.and A)) :=
  ikt2_iff_intro
    (ikt2_and_intro_imp (ikt2_and_elim_r hA hB) (ikt2_and_elim_l hA hB))
    (ikt2_and_intro_imp (ikt2_and_elim_r hB hA) (ikt2_and_elim_l hB hA))

/-- Associativity of conjunction `((A ∧ B) ∧ C) ↔ (A ∧ (B ∧ C))`. -/
theorem ikt2_and_assoc {A B C : Formula} (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable (((A.and B).and C).iff (A.and (B.and C))) :=
  have hAB := Formula.isClosed_and hA hB
  have hBC := Formula.isClosed_and hB hC
  ikt2_iff_intro
    (ikt2_and_intro_imp (ikt2_imp_trans (ikt2_and_elim_l hAB hC) (ikt2_and_elim_l hA hB))
      (ikt2_and_intro_imp (ikt2_imp_trans (ikt2_and_elim_l hAB hC) (ikt2_and_elim_r hA hB))
        (ikt2_and_elim_r hAB hC)))
    (ikt2_and_intro_imp
      (ikt2_and_intro_imp (ikt2_and_elim_l hA hBC)
        (ikt2_imp_trans (ikt2_and_elim_r hA hBC) (ikt2_and_elim_l hB hC)))
      (ikt2_imp_trans (ikt2_and_elim_r hA hBC) (ikt2_and_elim_r hB hC)))

/-- Right identity of `⊤` for conjunction `(A ∧ ⊤) ↔ A`. -/
theorem ikt2_and_top_r {A : Formula} (hA : A.IsClosed) :
    IKt2Provable ((A.and Formula.top).iff A) :=
  ikt2_iff_intro (ikt2_and_elim_l hA Formula.isClosed_top)
    (ikt2_and_intro_imp (ikt2_imp_refl hA) (ikt2_imp_top hA))

/-- Left identity of `⊤` for conjunction `(⊤ ∧ A) ↔ A`. -/
theorem ikt2_and_top_l {A : Formula} (hA : A.IsClosed) :
    IKt2Provable ((Formula.top.and A).iff A) :=
  ikt2_iff_intro (ikt2_and_elim_r Formula.isClosed_top hA)
    (ikt2_and_intro_imp (ikt2_imp_top hA) (ikt2_imp_refl hA))

/-- Diagonal of conjunction `A → (A ∧ A)`. -/
theorem ikt2_and_diag {A : Formula} (hA : A.IsClosed) : IKt2Provable (A.imp (A.and A)) :=
  ikt2_and_intro_imp (ikt2_imp_refl hA) (ikt2_imp_refl hA)

/-- Monotonicity of conjunction `A → A', B → B' ⊢ (A ∧ B) → (A' ∧ B')`. -/
theorem ikt2_and_congr {A A' B B' : Formula}
    (h1 : IKt2Provable (A.imp A')) (h2 : IKt2Provable (B.imp B')) :
    IKt2Provable ((A.and B).imp (A'.and B')) :=
  have hA := (ikt2_isClosed h1).1
  have hB := (ikt2_isClosed h2).1
  ikt2_and_intro_imp (ikt2_imp_trans (ikt2_and_elim_l hA hB) h1)
    (ikt2_imp_trans (ikt2_and_elim_r hA hB) h2)

/-- Left disjunction introduction `A → (A ∨ B)`. -/
theorem ikt2_or_intro_l {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable (A.imp (A.or B)) := by
  let P := Formula.freshNat (A.propSyms ∪ B.propSyms)
  have hPA : P ∉ A.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_left _ hm)
  have hPB : P ∉ B.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_right _ hm)
  have hP : (Formula.prop P).IsClosed := trivial
  have hAP : (A.imp (.prop P)).IsClosed := Formula.isClosed_imp hA hP
  have hBP : (B.imp (.prop P)).IsClosed := Formula.isClosed_imp hB hP
  have heval := ikt2_imp_swap (ikt2_imp_refl hAP)
  have hlift := ikt2_imp_right hAP (.axK hP hBP)
  exact ikt2_gen_imp P hA (closedAt_orBody hA hB) hPA (by simp [hPA, hPB])
    (subst0_orBody A B (.prop P) ▸ ikt2_imp_trans heval hlift)

/-- Right disjunction introduction `B → (A ∨ B)`. -/
theorem ikt2_or_intro_r {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable (B.imp (A.or B)) := by
  let P := Formula.freshNat (A.propSyms ∪ B.propSyms)
  have hPA : P ∉ A.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_left _ hm)
  have hPB : P ∉ B.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_right _ hm)
  have hP : (Formula.prop P).IsClosed := trivial
  have hBP : (B.imp (.prop P)).IsClosed := Formula.isClosed_imp hB hP
  have hAP : (A.imp (.prop P)).IsClosed := Formula.isClosed_imp hA hP
  have heval := ikt2_imp_swap (ikt2_imp_refl hBP)
  have hlift := ikt2_imp_trans heval (.axK (Formula.isClosed_imp hBP hP) hAP)
  exact ikt2_gen_imp P hB (closedAt_orBody hA hB) hPB (by simp [hPA, hPB])
    (subst0_orBody A B (.prop P) ▸ hlift)

private theorem ikt2_imp_swap_ax {A B C : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable ((A.imp (B.imp C)).imp (B.imp (A.imp C))) :=
  ikt2_imp_trans (.axS hA hB hC)
    (.mp (ikt2_imp_comp hB (Formula.isClosed_imp hA hB) (Formula.isClosed_imp hA hC)) (.axK hB hA))

/-- Disjunction elimination `(A → C) → (B → C) → (A ∨ B → C)`. -/
theorem ikt2_or_elim {A B C : Formula} (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C))) :=
  have h1 : IKt2Provable ((A.imp C).imp ((A.or B).imp ((B.imp C).imp C))) :=
    ikt2_imp_swap (subst0_orBody A B C ▸ IKt2Provable.axCA (closedAt_orBody hA hB) hC)
  ikt2_imp_trans h1
    (ikt2_imp_swap_ax (Formula.isClosed_or hA hB) (Formula.isClosed_imp hB hC) hC)

/-- Disjunction elimination rule `A → C, B → C ⊢ (A ∨ B) → C`. -/
theorem ikt2_or_elim_imp {A B C : Formula}
    (h1 : IKt2Provable (A.imp C)) (h2 : IKt2Provable (B.imp C)) :
    IKt2Provable ((A.or B).imp C) :=
  have ⟨hA, hC⟩ := ikt2_isClosed h1
  have hB := (ikt2_isClosed h2).1
  .mp (.mp (ikt2_or_elim hA hB hC) h1) h2

/-- Commutativity of disjunction `(A ∨ B) ↔ (B ∨ A)`. -/
theorem ikt2_or_comm {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.or B).iff (B.or A)) :=
  ikt2_iff_intro
    (ikt2_or_elim_imp (ikt2_or_intro_r hB hA) (ikt2_or_intro_l hB hA))
    (ikt2_or_elim_imp (ikt2_or_intro_r hA hB) (ikt2_or_intro_l hA hB))

/-- Associativity of disjunction `((A ∨ B) ∨ C) ↔ (A ∨ (B ∨ C))`. -/
theorem ikt2_or_assoc {A B C : Formula} (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2Provable (((A.or B).or C).iff (A.or (B.or C))) :=
  have hAB := Formula.isClosed_or hA hB
  have hBC := Formula.isClosed_or hB hC
  ikt2_iff_intro
    (ikt2_or_elim_imp
      (ikt2_or_elim_imp (ikt2_or_intro_l hA hBC)
        (ikt2_imp_trans (ikt2_or_intro_l hB hC) (ikt2_or_intro_r hA hBC)))
      (ikt2_imp_trans (ikt2_or_intro_r hB hC) (ikt2_or_intro_r hA hBC)))
    (ikt2_or_elim_imp
      (ikt2_imp_trans (ikt2_or_intro_l hA hB) (ikt2_or_intro_l hAB hC))
      (ikt2_or_elim_imp (ikt2_imp_trans (ikt2_or_intro_r hA hB) (ikt2_or_intro_l hAB hC))
        (ikt2_or_intro_r hAB hC)))

/-- Right identity of `⊥` for disjunction `(A ∨ ⊥) ↔ A`. -/
theorem ikt2_or_bot_r {A : Formula} (hA : A.IsClosed) :
    IKt2Provable ((A.or Formula.bot).iff A) :=
  ikt2_iff_intro (ikt2_or_elim_imp (ikt2_imp_refl hA) (ikt2_bot_elim hA))
    (ikt2_or_intro_l hA Formula.isClosed_bot)

/-- Left identity of `⊥` for disjunction `(⊥ ∨ A) ↔ A`. -/
theorem ikt2_or_bot_l {A : Formula} (hA : A.IsClosed) :
    IKt2Provable ((Formula.bot.or A).iff A) :=
  ikt2_iff_intro (ikt2_or_elim_imp (ikt2_bot_elim hA) (ikt2_imp_refl hA))
    (ikt2_or_intro_r Formula.isClosed_bot hA)

/-- Monotonicity of disjunction `A → A', B → B' ⊢ (A ∨ B) → (A' ∨ B')`. -/
theorem ikt2_or_congr {A A' B B' : Formula}
    (h1 : IKt2Provable (A.imp A')) (h2 : IKt2Provable (B.imp B')) :
    IKt2Provable ((A.or B).imp (A'.or B')) :=
  have hA' := (ikt2_isClosed h1).2
  have hB' := (ikt2_isClosed h2).2
  ikt2_or_elim_imp (ikt2_imp_trans h1 (ikt2_or_intro_l hA' hB'))
    (ikt2_imp_trans h2 (ikt2_or_intro_r hA' hB'))

/-- Reflexivity of bi-implication `A ↔ A`. -/
theorem ikt2_iff_refl {A : Formula} (hA : A.IsClosed) : IKt2Provable (A.iff A) :=
  ikt2_iff_intro (ikt2_imp_refl hA) (ikt2_imp_refl hA)

/-- Symmetry of bi-implication `A ↔ B ⊢ B ↔ A`. -/
theorem ikt2_iff_symm {A B : Formula} (h : IKt2Provable (A.iff B)) : IKt2Provable (B.iff A) :=
  ikt2_iff_intro (ikt2_iff_mpr h) (ikt2_iff_mp h)

/-- Transitivity of bi-implication `A ↔ B, B ↔ C ⊢ A ↔ C`. -/
theorem ikt2_iff_trans {A B C : Formula}
    (h1 : IKt2Provable (A.iff B)) (h2 : IKt2Provable (B.iff C)) :
    IKt2Provable (A.iff C) :=
  ikt2_iff_intro (ikt2_imp_trans (ikt2_iff_mp h1) (ikt2_iff_mp h2))
    (ikt2_imp_trans (ikt2_iff_mpr h2) (ikt2_iff_mpr h1))

/-- Congruence of implication under bi-implication. -/
theorem ikt2_iff_imp_congr {A A' B B' : Formula}
    (h1 : IKt2Provable (A.iff A')) (h2 : IKt2Provable (B.iff B')) :
    IKt2Provable ((A.imp B).iff (A'.imp B')) :=
  ikt2_iff_intro (ikt2_imp_congr (ikt2_iff_mpr h1) (ikt2_iff_mp h2))
    (ikt2_imp_congr (ikt2_iff_mp h1) (ikt2_iff_mpr h2))

/-- Congruence of conjunction under bi-implication. -/
theorem ikt2_iff_and_congr {A A' B B' : Formula}
    (h1 : IKt2Provable (A.iff A')) (h2 : IKt2Provable (B.iff B')) :
    IKt2Provable ((A.and B).iff (A'.and B')) :=
  ikt2_iff_intro (ikt2_and_congr (ikt2_iff_mp h1) (ikt2_iff_mp h2))
    (ikt2_and_congr (ikt2_iff_mpr h1) (ikt2_iff_mpr h2))

/-- Congruence of disjunction under bi-implication. -/
theorem ikt2_iff_or_congr {A A' B B' : Formula}
    (h1 : IKt2Provable (A.iff A')) (h2 : IKt2Provable (B.iff B')) :
    IKt2Provable ((A.or B).iff (A'.or B')) :=
  ikt2_iff_intro (ikt2_or_congr (ikt2_iff_mp h1) (ikt2_iff_mp h2))
    (ikt2_or_congr (ikt2_iff_mpr h1) (ikt2_iff_mpr h2))

/-- Monotonicity of `□`: `A → B ⊢ □A → □B`. -/
theorem ikt2_box_map {A B : Formula} (h : IKt2Provable (A.imp B)) :
    IKt2Provable (A.box.imp B.box) :=
  have ⟨hA, hB⟩ := ikt2_isClosed h
  .mp (.axDBox hA hB) (.necBox h)

/-- Monotonicity of `■`: `A → B ⊢ ■A → ■B`. -/
theorem ikt2_bbox_map {A B : Formula} (h : IKt2Provable (A.imp B)) :
    IKt2Provable (A.bbox.imp B.bbox) :=
  have ⟨hA, hB⟩ := ikt2_isClosed h
  .mp (.axDBBox hA hB) (.necBBox h)

/-- Monotonicity of `◇`: `A → B ⊢ ◇A → ◇B`. -/
theorem ikt2_dia_map {A B : Formula} (h : IKt2Provable (A.imp B)) :
    IKt2Provable (A.dia.imp B.dia) :=
  have ⟨hA, hB⟩ := ikt2_isClosed h
  .mp (.axDDia hA hB) (.necBox h)

/-- Monotonicity of `◆`: `A → B ⊢ ◆A → ◆B`. -/
theorem ikt2_bdia_map {A B : Formula} (h : IKt2Provable (A.imp B)) :
    IKt2Provable (A.bdia.imp B.bdia) :=
  have ⟨hA, hB⟩ := ikt2_isClosed h
  .mp (.axDBDia hA hB) (.necBBox h)

/-- Congruence of `□` under bi-implication. -/
theorem ikt2_iff_box_congr {A B : Formula} (h : IKt2Provable (A.iff B)) :
    IKt2Provable (A.box.iff B.box) :=
  ikt2_iff_intro (ikt2_box_map (ikt2_iff_mp h)) (ikt2_box_map (ikt2_iff_mpr h))

/-- Congruence of `■` under bi-implication. -/
theorem ikt2_iff_bbox_congr {A B : Formula} (h : IKt2Provable (A.iff B)) :
    IKt2Provable (A.bbox.iff B.bbox) :=
  ikt2_iff_intro (ikt2_bbox_map (ikt2_iff_mp h)) (ikt2_bbox_map (ikt2_iff_mpr h))

/-- Congruence of `◇` under bi-implication. -/
theorem ikt2_iff_dia_congr {A B : Formula} (h : IKt2Provable (A.iff B)) :
    IKt2Provable (A.dia.iff B.dia) :=
  ikt2_iff_intro (ikt2_dia_map (ikt2_iff_mp h)) (ikt2_dia_map (ikt2_iff_mpr h))

/-- Congruence of `◆` under bi-implication. -/
theorem ikt2_iff_bdia_congr {A B : Formula} (h : IKt2Provable (A.iff B)) :
    IKt2Provable (A.bdia.iff B.bdia) :=
  ikt2_iff_intro (ikt2_bdia_map (ikt2_iff_mp h)) (ikt2_bdia_map (ikt2_iff_mpr h))

/-- Congruence of `∀` under bi-implication for a fresh propositional symbol `P`. -/
theorem ikt2_iff_all_congr {A B : Formula} (P : ℕ) (hA : Formula.ClosedAt 1 A)
    (hB : Formula.ClosedAt 1 B) (hPA : P ∉ A.propSyms) (hPB : P ∉ B.propSyms)
    (h : IKt2Provable ((A.subst0 (Formula.prop P)).iff (B.subst0 (Formula.prop P)))) :
    IKt2Provable (A.all.iff B.all) :=
  have hfwd : IKt2Provable (A.all.imp B.all) :=
    .mp (.axFunAll hA hB) (.gen P ⟨hA, hB⟩ (by simp [hPA, hPB]) (ikt2_iff_mp h))
  have hbwd : IKt2Provable (B.all.imp A.all) :=
    .mp (.axFunAll hB hA) (.gen P ⟨hB, hA⟩ (by simp [hPB, hPA]) (ikt2_iff_mpr h))
  ikt2_iff_intro hfwd hbwd

/-! ### Section 2 Distributivity, `IKt` Principles, and Repaired Tense Propositions -/

private def diaBody (A : Formula) : Formula :=
  .imp (.box (.imp (A.shift 1 0) (.bbox (.bvar 0)))) (.bvar 0)

private theorem closedAt_diaBody {A : Formula} (hA : A.IsClosed) :
    Formula.ClosedAt 1 (diaBody A) :=
  ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hA, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩

private theorem subst0_diaBody (A C : Formula) :
    (diaBody A).subst0 C = .imp (.box (.imp A (.bbox C))) C := by
  simp [diaBody, Formula.subst0_shift1]

/-- Distributivity of `□` over `∀`: `□(∀ X, A) → ∀ X, □A`. -/
theorem ikt2_box_dist_forall {A : Formula} (hA : Formula.ClosedAt 1 A) :
    IKt2Provable (A.all.box.imp A.box.all) := by
  let P := Formula.freshNat A.propSyms
  have hPA : P ∉ A.propSyms := Formula.freshNat_not_mem _
  exact ikt2_gen_imp P hA hA hPA hPA (ikt2_box_map (.axCA hA trivial))

/-- Distributivity of `■` over `∀`: `■(∀ X, A) → ∀ X, ■A`. -/
theorem ikt2_bbox_dist_forall {A : Formula} (hA : Formula.ClosedAt 1 A) :
    IKt2Provable (A.all.bbox.imp A.bbox.all) := by
  simpa using ikt2_swapBox (ikt2_box_dist_forall (Formula.closedAt_swapBox hA))

/-- Barcan principle for `□`: `(∀ X, □A) → □(∀ X, A)`. -/
theorem ikt2_forall_dist_box {A : Formula} (hA : Formula.ClosedAt 1 A) :
    IKt2Provable (A.box.all.imp A.all.box) := by
  let P := Formula.freshNat A.propSyms
  have hPA : P ∉ A.propSyms := Formula.freshNat_not_mem _
  have hnec : IKt2Provable (A.box.all.imp (A.subst0 (.prop P)).box).bbox :=
    .necBBox (.axCA hA trivial)
  have hAP : (A.subst0 (.prop P)).IsClosed := Formula.isClosed_subst0 hA trivial
  have heval := ikt2_imp_mp_left hnec hAP
  let body := Formula.imp (Formula.bbox
    (Formula.imp (A.box.all.shift 1 0) (Formula.box (Formula.bvar 0)))) (Formula.bvar 0)
  have hbody : Formula.ClosedAt 1 body :=
    ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) (A := A.box.all) hA,
      Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩
  have hsubst : body.subst0 (A.subst0 (.prop P)) =
      .imp (.bbox (.imp A.box.all (A.subst0 (.prop P)).box)) (A.subst0 (.prop P)) := by
    simp only [body, Formula.subst0_imp, Formula.subst0_bbox, Formula.subst0_box,
      Formula.subst0_bvar_zero, Formula.subst0_shift1]
  have hbdia := ikt2_imp_trans (hsubst ▸ IKt2Provable.axCA hbody hAP) heval
  have hgen := ikt2_gen_imp P (Formula.isClosed_bdia (A := A.box.all) hA) hA
    (by simpa using hPA) hPA hbdia
  exact ikt2_imp_trans (.axAdjBoxBdia hA) (ikt2_box_map hgen)

/-- Barcan principle for `■`: `(∀ X, ■A) → ■(∀ X, A)`. -/
theorem ikt2_forall_dist_bbox {A : Formula} (hA : Formula.ClosedAt 1 A) :
    IKt2Provable (A.bbox.all.imp A.all.bbox) := by
  simpa using ikt2_swapBox (ikt2_forall_dist_box (Formula.closedAt_swapBox hA))

/-- Distribution of `◇` over `⊥`: `◇⊥ → ⊥`. -/
theorem ikt2_dia_bot : IKt2Provable (Formula.bot.dia.imp Formula.bot) :=
  have heval := ikt2_imp_mp_left
    (.necBox (ikt2_bot_elim (Formula.isClosed_bbox Formula.isClosed_bot))) Formula.isClosed_bot
  ikt2_imp_trans (subst0_diaBody Formula.bot Formula.bot ▸
    IKt2Provable.axCA (closedAt_diaBody Formula.isClosed_bot) Formula.isClosed_bot) heval

/-- Distribution of `◆` over `⊥`: `◆⊥ → ⊥`. -/
theorem ikt2_bdia_bot : IKt2Provable (Formula.bot.bdia.imp Formula.bot) := by
  simpa using ikt2_swapBox ikt2_dia_bot

/-- Distribution of `◇` over `∨`: `◇(A ∨ B) → ◇A ∨ ◇B`. -/
theorem ikt2_dia_or {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.or B).dia.imp (A.dia.or B.dia)) :=
  have hAdia := Formula.isClosed_dia hA
  have hBdia := Formula.isClosed_dia hB
  have hl := ikt2_imp_trans (.axAdjBBoxDia hA) (ikt2_bbox_map (ikt2_or_intro_l hAdia hBdia))
  have hr := ikt2_imp_trans (.axAdjBBoxDia hB) (ikt2_bbox_map (ikt2_or_intro_r hAdia hBdia))
  have heval := ikt2_imp_mp_left (.necBox (ikt2_or_elim_imp hl hr))
    (Formula.isClosed_or hAdia hBdia)
  ikt2_imp_trans (subst0_diaBody (A.or B) (A.dia.or B.dia) ▸
    IKt2Provable.axCA (closedAt_diaBody (Formula.isClosed_or hA hB))
      (Formula.isClosed_or hAdia hBdia)) heval

/-- Distribution of `◆` over `∨`: `◆(A ∨ B) → ◆A ∨ ◆B`. -/
theorem ikt2_bdia_or {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.or B).bdia.imp (A.bdia.or B.bdia)) := by
  simpa using ikt2_swapBox (ikt2_dia_or (Formula.closedAt_swapBox hA)
    (Formula.closedAt_swapBox hB))

/-- Repaired Fischer Servi interaction `◇(A → B) → (□A → ◇B)` (`prop:IK-thm` item 5). -/
theorem ikt2_dia_imp_repaired {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.imp B).dia.imp (A.box.imp B.dia)) :=
  have heval := ikt2_imp_swap (ikt2_imp_refl (Formula.isClosed_imp hA hB))
  ikt2_imp_swap (ikt2_imp_trans (ikt2_box_map heval) (.axDDia (Formula.isClosed_imp hA hB) hB))

/-- Repaired backward Fischer Servi interaction `◆(A → B) → (■A → ◆B)` (`prop:IK-thm` item 6). -/
theorem ikt2_bdia_imp_repaired {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.imp B).bdia.imp (A.bbox.imp B.bdia)) := by
  simpa using ikt2_swapBox (ikt2_dia_imp_repaired (Formula.closedAt_swapBox hA)
    (Formula.closedAt_swapBox hB))

/-- Fischer Servi interaction `(◇A → □B) → □(A → B)` (`prop:IK-thm` item 3). -/
theorem ikt2_dia_imp_box {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.dia.imp B.box).imp (A.imp B).box) :=
  have h1 := ikt2_bdia_imp_repaired (Formula.isClosed_dia hA) (Formula.isClosed_box hB)
  have h2 := ikt2_imp_congr (.axAdjBBoxDia hA) (.axAdjBdiaBox hB)
  ikt2_imp_trans (.axAdjBoxBdia (Formula.isClosed_imp (Formula.isClosed_dia hA) hB))
    (ikt2_box_map (ikt2_imp_trans h1 h2))

/-- Backward Fischer Servi interaction `(◆A → ■B) → ■(A → B)` (`prop:IK-thm` item 4). -/
theorem ikt2_bdia_imp_bbox {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.bdia.imp B.bbox).imp (A.imp B).bbox) := by
  simpa using ikt2_swapBox (ikt2_dia_imp_box (Formula.closedAt_swapBox hA)
    (Formula.closedAt_swapBox hB))

/-- Strength `(□A ∧ ◇B) → ◇(A ∧ B)` (`prop:IK-thm` item 1). -/
theorem ikt2_box_and_dia {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.box.and B.dia).imp (A.and B).dia) :=
  .mp (ikt2_and_uncurry hA (Formula.isClosed_dia hB)
      (Formula.isClosed_dia (Formula.isClosed_and hA hB)))
    (ikt2_imp_trans (ikt2_box_map (ikt2_and_intro hA hB))
      (.axDDia hB (Formula.isClosed_and hA hB)))

/-- Backward strength `(■A ∧ ◆B) → ◆(A ∧ B)` (`prop:IK-thm` item 2). -/
theorem ikt2_bbox_and_bdia {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((A.bbox.and B.bdia).imp (A.and B).bdia) := by
  simpa using ikt2_swapBox (ikt2_box_and_dia (Formula.closedAt_swapBox hA)
    (Formula.closedAt_swapBox hB))

/-! ### Classical Extension (`Kt2Provable`) and Dualities -/

/-- Axiomatic provability in classical second-order tense logic `Kt2`. -/
inductive Kt2Provable : Formula → Prop
  | ofIKt2 {A : Formula} : IKt2Provable A → Kt2Provable A
  | axDNE {A : Formula} : A.IsClosed → Kt2Provable (A.neg.neg.imp A)
  | mp {A B : Formula} : Kt2Provable (A.imp B) → Kt2Provable A → Kt2Provable B
  | gen {A : Formula} (P : ℕ) : Formula.ClosedAt 1 A → P ∉ A.propSyms →
      Kt2Provable (A.subst0 (Formula.prop P)) → Kt2Provable A.all
  | necBox {A : Formula} : Kt2Provable A → Kt2Provable A.box
  | necBBox {A : Formula} : Kt2Provable A → Kt2Provable A.bbox

/-- Embedding of `IKt2` provability into `Kt2`. -/
theorem ikt2_to_kt2 {A : Formula} (h : IKt2Provable A) : Kt2Provable A :=
  .ofIKt2 h

/-- Every formula provable in `Kt2` is closed. -/
theorem kt2_isClosed {A : Formula} (h : Kt2Provable A) : A.IsClosed := by
  induction h with
  | ofIKt2 h => exact ikt2_isClosed h
  | axDNE hA => exact ⟨⟨⟨hA, Formula.isClosed_bot⟩, Formula.isClosed_bot⟩, hA⟩
  | mp _ _ ih1 _ => exact ih1.2
  | gen _ hA _ _ _ => exact hA
  | necBox _ ih | necBBox _ ih => exact ih

/-- Symmetry of `Kt2`: swapping `□` and `■` preserves provability. -/
theorem kt2_swapBox {A : Formula} (h : Kt2Provable A) : Kt2Provable A.swapBox := by
  induction h with
  | ofIKt2 h => exact .ofIKt2 (ikt2_swapBox h)
  | axDNE hA => exact .axDNE (Formula.closedAt_swapBox hA)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen P hA hP _ ih =>
    rw [Formula.swapBox_all]
    refine .gen P (Formula.closedAt_swapBox hA) (by simpa using hP) ?_
    simpa [Formula.swapBox_subst0] using ih
  | necBox _ ih => exact .necBBox ih
  | necBBox _ ih => exact .necBox ih

/-- Modus ponens in `Kt2`. -/
theorem kt2_mp {A B : Formula} (h1 : Kt2Provable (A.imp B)) (h2 : Kt2Provable A) :
    Kt2Provable B :=
  .mp h1 h2

/-- Necessitation for `□` in `Kt2`. -/
theorem kt2_necBox {A : Formula} (h : Kt2Provable A) : Kt2Provable A.box :=
  .necBox h

/-- Necessitation for `■` in `Kt2`. -/
theorem kt2_necBBox {A : Formula} (h : Kt2Provable A) : Kt2Provable A.bbox :=
  .necBBox h

private theorem kt2_imp_trans {A B C : Formula}
    (h1 : Kt2Provable (A.imp B)) (h2 : Kt2Provable (B.imp C)) : Kt2Provable (A.imp C) :=
  have ⟨hA, hB⟩ := kt2_isClosed h1
  have hC := (kt2_isClosed h2).2
  .mp (.mp (.ofIKt2 (ikt2_imp_comp hA hB hC)) h1) h2

private theorem kt2_iff_intro {A B : Formula}
    (h1 : Kt2Provable (A.imp B)) (h2 : Kt2Provable (B.imp A)) : Kt2Provable (A.iff B) :=
  .mp (.mp (.ofIKt2 (ikt2_and_intro (kt2_isClosed h1) (kt2_isClosed h2))) h1) h2

/-- Double negation equivalence `¬¬A ↔ A` in `Kt2`. -/
theorem kt2_neg_neg_iff {A : Formula} (hA : A.IsClosed) :
    Kt2Provable (A.neg.neg.iff A) :=
  kt2_iff_intro (.axDNE hA)
    (.ofIKt2 (ikt2_imp_swap (ikt2_imp_refl (Formula.isClosed_neg hA))))

/-- Classical negation of truth `¬⊤ ↔ ⊥` in `Kt2`. -/
theorem kt2_neg_top_iff_bot : Kt2Provable (Formula.top.neg.iff Formula.bot) :=
  .ofIKt2 (ikt2_iff_intro (ikt2_imp_mp_left ikt2_top Formula.isClosed_bot)
    (ikt2_bot_elim (Formula.isClosed_neg Formula.isClosed_top)))

/-- Classical De Morgan law `¬(A ∧ B) ↔ (¬A ∨ ¬B)` in `Kt2`. -/
theorem kt2_neg_and_iff_or_neg {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    Kt2Provable ((A.and B).neg.iff (A.neg.or B.neg)) := by
  have hAn := Formula.isClosed_neg hA
  have hBn := Formula.isClosed_neg hB
  let fOr := A.neg.or B.neg
  have hfOr : fOr.IsClosed := Formula.isClosed_or hAn hBn
  have hfOrn := Formula.isClosed_neg hfOr
  have hAnd := Formula.isClosed_and hA hB
  have hToA : Kt2Provable (fOr.neg.imp A) :=
    kt2_imp_trans (.ofIKt2 (ikt2_imp_left (ikt2_or_intro_l hAn hBn) Formula.isClosed_bot))
      (.axDNE hA)
  have hToB : Kt2Provable (fOr.neg.imp B) :=
    kt2_imp_trans (.ofIKt2 (ikt2_imp_left (ikt2_or_intro_r hAn hBn) Formula.isClosed_bot))
      (.axDNE hB)
  have hToAnd : Kt2Provable (fOr.neg.imp (A.and B)) :=
    .mp (.mp (.ofIKt2 (.axS hfOrn hB hAnd))
      (kt2_imp_trans hToA (.ofIKt2 (ikt2_and_intro hA hB)))) hToB
  have hcontra : Kt2Provable ((A.and B).neg.imp fOr.neg.neg) :=
    .mp (.ofIKt2 (ikt2_imp_comp hfOrn hAnd Formula.isClosed_bot)) hToAnd
  have hfwd : Kt2Provable ((A.and B).neg.imp fOr) :=
    kt2_imp_trans hcontra (.axDNE hfOr)
  have hbwd : Kt2Provable (fOr.imp (A.and B).neg) :=
    .ofIKt2 (ikt2_or_elim_imp (ikt2_imp_left (ikt2_and_elim_l hA hB) Formula.isClosed_bot)
      (ikt2_imp_left (ikt2_and_elim_r hA hB) Formula.isClosed_bot))
  exact kt2_iff_intro hfwd hbwd

/-- Classical modal duality `¬◇(¬A) ↔ □A` in `Kt2`. -/
theorem kt2_neg_dia_neg_iff_box {A : Formula} (hA : A.IsClosed) :
    Kt2Provable ((A.neg.dia).neg.iff A.box) := by
  have hAn := Formula.isClosed_neg hA
  have hbot : IKt2Provable ((A.neg.dia).neg.imp (A.neg.dia.imp Formula.bot.box)) :=
    ikt2_imp_right (Formula.isClosed_dia hAn) (ikt2_bot_elim Formula.isClosed_bot)
  have hfwd0 : IKt2Provable ((A.neg.dia).neg.imp A.neg.neg.box) :=
    ikt2_imp_trans hbot (ikt2_dia_imp_box hAn Formula.isClosed_bot)
  have hbox : Kt2Provable (A.neg.neg.box.imp A.box) :=
    .mp (.ofIKt2 (.axDBox (Formula.isClosed_neg hAn) hA)) (.necBox (.axDNE hA))
  have hfwd : Kt2Provable ((A.neg.dia).neg.imp A.box) :=
    kt2_imp_trans (.ofIKt2 hfwd0) hbox
  have hbwd0 : IKt2Provable (A.neg.dia.imp (A.box.imp Formula.bot.dia)) :=
    ikt2_dia_imp_repaired hA Formula.isClosed_bot
  have hbwd1 : IKt2Provable (A.neg.dia.imp (A.box.imp Formula.bot)) :=
    ikt2_imp_trans hbwd0 (ikt2_imp_right hA ikt2_dia_bot)
  exact kt2_iff_intro hfwd (.ofIKt2 (ikt2_imp_swap hbwd1))

/-- Classical backward modal duality `¬◆(¬A) ↔ ■A` in `Kt2`. -/
theorem kt2_neg_bdia_neg_iff_bbox {A : Formula} (hA : A.IsClosed) :
    Kt2Provable ((A.neg.bdia).neg.iff A.bbox) := by
  simpa using kt2_swapBox (kt2_neg_dia_neg_iff_box (Formula.closedAt_swapBox hA))

end

end Papers.arxiv_2602_06253
