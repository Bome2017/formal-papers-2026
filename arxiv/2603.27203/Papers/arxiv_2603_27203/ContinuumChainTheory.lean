module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27203.ContinuumChainOrder

/-!
# Łukasiewicz Semilattice-with-Operators Theory and Chain Models (Remark 3.5)

Constructs a countable-language equational theory `jmtTheory` of join-semilattices with bottom
and unary Łukasiewicz-type endomorphisms `{f_q : q ∈ ℚ ∩ [0, 1]}` realizing the chain of
downsets `LowerSet RatUnit` as its lattice of equational extensions (Remark 3.5,
`\label{remark open 1}` of Aguilera, Bezhanishvili, and Takahashi, `arXiv:2603.27203v2`; cf. Ježek,
Pudlák, and Tůma, *Bulletin of the Australian Mathematical Society* 42 (1990), Theorem 3.1).

- `JmtSym`, `JmtLang`: countably infinite algebraic signature `{0, ∨} ∪ {f_q : q ∈ RatUnit}`.
- `JmtAxiom`, `jmtTheory`: axioms of `(0, ∨)`-semilattices with monotone idempotent-semiring
  endomorphisms `f_q` satisfying `f_1(x) ≈ x` and `f_p(f_q(x)) ≈ f_{max(0, p+q-1)}(x)` (vanishing
  when `p + q < 1`).
- `lukMul`, `DownChain D`, `downChainStruct D`: the chain algebra `WithBot {q : RatUnit // q ∉ D}`
  modeling `jmtTheory` and `{f_q(x) ≈ 0 | q ∈ D}`.
-/

public section

open FirstOrder FirstOrder.Language Cardinal

namespace Papers.arxiv_2603_27203

section ChainTheory

/-- Function symbols of the countably infinite language `JmtLang`: bottom `0`, unary operators
`f_q` (`q : RatUnit`), and binary join `∨`. -/
inductive JmtSym : ℕ → Type
  | zero : JmtSym 0
  | mul (q : RatUnit) : JmtSym 1
  | join : JmtSym 2
  deriving DecidableEq

/-- The countably infinite first-order language `{0, ∨} ∪ {f_q : q ∈ ℚ ∩ [0, 1]}`. -/
abbrev JmtLang : FirstOrder.Language.{0, 0} where
  Functions := JmtSym
  Relations _ := Empty

scoped instance instCountableJmtLangFunctions : Countable (Σ k, JmtLang.Functions k) := by
  let embed : (Σ k, JmtLang.Functions k) → Fin 2 ⊕ RatUnit
    | ⟨0, .zero⟩ => Sum.inl 0
    | ⟨2, .join⟩ => Sum.inl 1
    | ⟨1, .mul q⟩ => Sum.inr q
  refine Function.Injective.countable (f := embed) ?_
  intro a b h
  rcases a with ⟨ka, fa⟩
  rcases b with ⟨kb, fb⟩
  cases fa <;> cases fb <;> simp only [embed, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  all_goals first | rfl | (subst h; rfl) | cases h

/-- Bottom constant term `0` in `JmtLang`. -/
abbrev jmtZero {n : ℕ} : JmtLang.Term (Fin n) :=
  Term.func JmtSym.zero Fin.elim0

theorem jmtZero_def {n : ℕ} :
    (jmtZero : JmtLang.Term (Fin n)) = Term.func JmtSym.zero Fin.elim0 :=
  rfl

/-- Unary operator term `f_q(s)` in `JmtLang`. -/
abbrev jmtMul {n : ℕ} (q : RatUnit) (s : JmtLang.Term (Fin n)) : JmtLang.Term (Fin n) :=
  Term.func (JmtSym.mul q) ![s]

theorem jmtMul_def {n : ℕ} (q : RatUnit) (s : JmtLang.Term (Fin n)) :
    jmtMul q s = Term.func (JmtSym.mul q) ![s] :=
  rfl

/-- Binary join term `s ∨ t` in `JmtLang`. -/
abbrev jmtJoin {n : ℕ} (s t : JmtLang.Term (Fin n)) : JmtLang.Term (Fin n) :=
  Term.func JmtSym.join ![s, t]

theorem jmtJoin_def {n : ℕ} (s t : JmtLang.Term (Fin n)) :
    jmtJoin s t = Term.func JmtSym.join ![s, t] :=
  rfl

/-- Characteristic equation `f_q(x₀) ≈ 0` encoding `q ∈ D`. -/
@[expose] def mulZeroEq (q : RatUnit) : JmtLang.FinEquation :=
  ⟨1, jmtMul q (Term.var 0), jmtZero⟩

theorem mulZeroEq_def (q : RatUnit) :
    mulZeroEq q = ⟨1, jmtMul q (Term.var 0), jmtZero⟩ :=
  rfl

/-- The top rational `1 : RatUnit`. -/
@[expose] def ratUnitOne : RatUnit :=
  ⟨1, zero_le_one, le_rfl⟩

theorem ratUnitOne_def : ratUnitOne = ⟨1, zero_le_one, le_rfl⟩ :=
  rfl

/-- Truncated Łukasiewicz composition parameter `p + q - 1` in `RatUnit` when `1 ≤ p + q`. -/
@[expose] def lukSubOne {p q : RatUnit} (hpq : 1 ≤ p.1 + q.1) : RatUnit :=
  ⟨p.1 + q.1 - 1, sub_nonneg.mpr hpq, by linarith [p.2.2, q.2.2]⟩

theorem lukSubOne_def {p q : RatUnit} (hpq : 1 ≤ p.1 + q.1) :
    lukSubOne hpq = ⟨p.1 + q.1 - 1, sub_nonneg.mpr hpq, by linarith [p.2.2, q.2.2]⟩ :=
  rfl

/-- Generating equational axioms for the continuum-chain theory `jmtTheory`. -/
inductive JmtAxiom : JmtLang.FinEquation → Prop
  | join_idem : JmtAxiom ⟨1, jmtJoin (Term.var 0) (Term.var 0), Term.var 0⟩
  | join_comm : JmtAxiom ⟨2, jmtJoin (Term.var 0) (Term.var 1), jmtJoin (Term.var 1) (Term.var 0)⟩
  | join_assoc : JmtAxiom ⟨3, jmtJoin (jmtJoin (Term.var 0) (Term.var 1)) (Term.var 2),
      jmtJoin (Term.var 0) (jmtJoin (Term.var 1) (Term.var 2))⟩
  | join_zero : JmtAxiom ⟨1, jmtJoin (Term.var 0) jmtZero, Term.var 0⟩
  | mul_zero (q : RatUnit) : JmtAxiom ⟨0, jmtMul q jmtZero, jmtZero⟩
  | mul_join (q : RatUnit) : JmtAxiom
      ⟨2, jmtMul q (jmtJoin (Term.var 0) (Term.var 1)),
        jmtJoin (jmtMul q (Term.var 0)) (jmtMul q (Term.var 1))⟩
  | mul_one : JmtAxiom ⟨1, jmtMul ratUnitOne (Term.var 0), Term.var 0⟩
  | mul_comp_ge {p q : RatUnit} (hpq : 1 ≤ p.1 + q.1) :
      JmtAxiom ⟨1, jmtMul p (jmtMul q (Term.var 0)), jmtMul (lukSubOne hpq) (Term.var 0)⟩
  | mul_comp_lt {p q : RatUnit} (hpq : p.1 + q.1 < 1) :
      JmtAxiom ⟨1, jmtMul p (jmtMul q (Term.var 0)), jmtZero⟩
  | mul_mono {p q : RatUnit} (hpq : p ≤ q) :
      JmtAxiom ⟨1, jmtJoin (jmtMul p (Term.var 0)) (jmtMul q (Term.var 0)),
        jmtMul q (Term.var 0)⟩

/-- The countable-language equational theory `jmtTheory` generated by `JmtAxiom`. -/
def jmtTheory : EqTheory JmtLang :=
  EqTheory.closure {e : JmtLang.FinEquation | JmtAxiom e}

theorem jmtTheory_def :
    jmtTheory = EqTheory.closure {e : JmtLang.FinEquation | JmtAxiom e} := by
  rfl

/-- Łukasiewicz multiplication on `WithBot RatUnit`: `⊥` is absorbing and `some p * some q` equals
`some (p + q - 1)` when `1 ≤ p + q`, else `⊥`. -/
@[expose] def lukMul : WithBot RatUnit → WithBot RatUnit → WithBot RatUnit
  | ⊥, _ => ⊥
  | _, ⊥ => ⊥
  | (p : RatUnit), (q : RatUnit) =>
      if hpq : 1 ≤ p.1 + q.1 then (lukSubOne hpq : WithBot RatUnit) else ⊥

theorem lukMul_def :
    lukMul = fun a b ↦ match a, b with
      | ⊥, _ => ⊥
      | _, ⊥ => ⊥
      | (p : RatUnit), (q : RatUnit) =>
          if hpq : 1 ≤ p.1 + q.1 then (lukSubOne hpq : WithBot RatUnit) else ⊥ := by
  funext a b
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;> rfl

@[simp]
theorem lukMul_bot_left (b : WithBot RatUnit) : lukMul ⊥ b = ⊥ := by
  cases b using WithBot.recBotCoe <;> rfl

@[simp]
theorem lukMul_bot_right (a : WithBot RatUnit) : lukMul a ⊥ = ⊥ := by
  cases a using WithBot.recBotCoe <;> rfl

@[simp]
theorem lukMul_coe_coe (p q : RatUnit) :
    lukMul (p : WithBot RatUnit) (q : WithBot RatUnit) =
      if hpq : 1 ≤ p.1 + q.1 then (lukSubOne hpq : WithBot RatUnit) else ⊥ :=
  rfl

@[simp]
theorem lukMul_one_left (a : WithBot RatUnit) : lukMul (ratUnitOne : WithBot RatUnit) a = a := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe q =>
    have h1 : 1 ≤ ratUnitOne.1 + q.1 := by
      rw [ratUnitOne_def]
      linarith [q.2.1]
    rw [lukMul_coe_coe, dite_eq_left h1]
    congr 1
    apply Subtype.ext
    change ratUnitOne.1 + q.1 - 1 = q.1
    rw [ratUnitOne_def]
    ring

@[simp]
theorem lukMul_one_right (a : WithBot RatUnit) : lukMul a (ratUnitOne : WithBot RatUnit) = a := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe p =>
    have h1 : 1 ≤ p.1 + ratUnitOne.1 := by
      rw [ratUnitOne_def]
      linarith [p.2.1]
    rw [lukMul_coe_coe, dite_eq_left h1]
    congr 1
    apply Subtype.ext
    change p.1 + ratUnitOne.1 - 1 = p.1
    rw [ratUnitOne_def]
    ring

theorem lukMul_assoc (a b c : WithBot RatUnit) :
    lukMul (lukMul a b) c = lukMul a (lukMul b c) := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe p =>
    cases b using WithBot.recBotCoe with
    | bot => rfl
    | coe q =>
      cases c using WithBot.recBotCoe with
      | bot => simp
      | coe r =>
        by_cases h2 : 2 ≤ p.1 + q.1 + r.1
        · have hpq : 1 ≤ p.1 + q.1 := by linarith [r.2.2]
          have hqr : 1 ≤ q.1 + r.1 := by linarith [p.2.2]
          have h12 : 1 ≤ (lukSubOne hpq).1 + r.1 := by
            rw [lukSubOne_def]
            linarith
          have h23 : 1 ≤ p.1 + (lukSubOne hqr).1 := by
            rw [lukSubOne_def]
            linarith
          rw [lukMul_coe_coe, dite_eq_left hpq, lukMul_coe_coe, dite_eq_left h12]
          rw [lukMul_coe_coe, dite_eq_left hqr, lukMul_coe_coe, dite_eq_left h23]
          congr 1
          apply Subtype.ext
          change (lukSubOne hpq).1 + r.1 - 1 = p.1 + (lukSubOne hqr).1 - 1
          rw [lukSubOne_def, lukSubOne_def]
          ring
        · have hnot : p.1 + q.1 + r.1 < 2 := lt_of_not_ge h2
          by_cases hpq : 1 ≤ p.1 + q.1
          · have h12 : (lukSubOne hpq).1 + r.1 < 1 := by
              rw [lukSubOne_def]
              linarith
            rw [lukMul_coe_coe, dite_eq_left hpq, lukMul_coe_coe,
              dite_eq_right (not_le_of_gt h12)]
            by_cases hqr : 1 ≤ q.1 + r.1
            · have h23 : p.1 + (lukSubOne hqr).1 < 1 := by
                rw [lukSubOne_def]
                linarith
              rw [lukMul_coe_coe, dite_eq_left hqr, lukMul_coe_coe,
                dite_eq_right (not_le_of_gt h23)]
            · rw [lukMul_coe_coe, dite_eq_right hqr, lukMul_bot_right]
          · rw [lukMul_coe_coe, dite_eq_right hpq, lukMul_bot_left]
            by_cases hqr : 1 ≤ q.1 + r.1
            · have h23 : p.1 + (lukSubOne hqr).1 < 1 := by
                rw [lukSubOne_def]
                linarith
              rw [lukMul_coe_coe, dite_eq_left hqr, lukMul_coe_coe,
                dite_eq_right (not_le_of_gt h23)]
            · rw [lukMul_coe_coe, dite_eq_right hqr, lukMul_bot_right]

theorem lukMul_mono_left {a₁ a₂ : WithBot RatUnit} (ha : a₁ ≤ a₂) (b : WithBot RatUnit) :
    lukMul a₁ b ≤ lukMul a₂ b := by
  cases a₁ using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe p₁ =>
    cases a₂ using WithBot.recBotCoe with
    | bot => exact (not_lt_of_ge ha (WithBot.bot_lt_coe _)).elim
    | coe p₂ =>
      cases b using WithBot.recBotCoe with
      | bot => simp
      | coe q =>
        have hp : p₁ ≤ p₂ := WithBot.coe_le_coe.mp ha
        have hp' : p₁.1 ≤ p₂.1 := hp
        by_cases h1 : 1 ≤ p₁.1 + q.1
        · have h2 : 1 ≤ p₂.1 + q.1 := by linarith
          rw [lukMul_coe_coe, dite_eq_left h1, lukMul_coe_coe, dite_eq_left h2, WithBot.coe_le_coe]
          exact Subtype.mk_le_mk.mpr (by change p₁.1 + q.1 - 1 ≤ p₂.1 + q.1 - 1; linarith)
        · rw [lukMul_coe_coe, dite_eq_right h1]
          exact bot_le

theorem lukMul_mono_right (a : WithBot RatUnit) {b₁ b₂ : WithBot RatUnit} (hb : b₁ ≤ b₂) :
    lukMul a b₁ ≤ lukMul a b₂ := by
  cases b₁ using WithBot.recBotCoe with
  | bot => simp
  | coe q₁ =>
    cases b₂ using WithBot.recBotCoe with
    | bot => exact (not_lt_of_ge hb (WithBot.bot_lt_coe _)).elim
    | coe q₂ =>
      cases a using WithBot.recBotCoe with
      | bot => simp
      | coe p =>
        have hq : q₁ ≤ q₂ := WithBot.coe_le_coe.mp hb
        have hq' : q₁.1 ≤ q₂.1 := hq
        by_cases h1 : 1 ≤ p.1 + q₁.1
        · have h2 : 1 ≤ p.1 + q₂.1 := by linarith
          rw [lukMul_coe_coe, dite_eq_left h1, lukMul_coe_coe, dite_eq_left h2, WithBot.coe_le_coe]
          exact Subtype.mk_le_mk.mpr (by change p.1 + q₁.1 - 1 ≤ p.1 + q₂.1 - 1; linarith)
        · rw [lukMul_coe_coe, dite_eq_right h1]
          exact bot_le

theorem lukMul_le_right (a b : WithBot RatUnit) : lukMul a b ≤ b := by
  simpa using lukMul_mono_left (le_top_of_ratUnit a) b
where
  le_top_of_ratUnit : ∀ x : WithBot RatUnit, x ≤ (ratUnitOne : WithBot RatUnit)
    | ⊥ => bot_le
    | (p : RatUnit) => WithBot.coe_le_coe.mpr (Subtype.mk_le_mk.mpr p.2.2)

theorem lukMul_max_right (a b c : WithBot RatUnit) :
    lukMul a (max b c) = max (lukMul a b) (lukMul a c) :=
  Monotone.map_max (fun _ _ h ↦ lukMul_mono_right a h)

/-- Carrier of the quotient chain algebra associated with a downset `D : LowerSet RatUnit`. -/
abbrev DownChain (D : LowerSet RatUnit) : Type :=
  WithBot {q : RatUnit // q ∉ D}

/-- Quotient projection `WithBot RatUnit → DownChain D` sending `D` to `⊥`. -/
@[expose] noncomputable def projDownChain (D : LowerSet RatUnit) : WithBot RatUnit → DownChain D
  | ⊥ => ⊥
  | (q : RatUnit) => by
      classical
      exact if hq : q ∈ D then ⊥ else (⟨q, hq⟩ : {q : RatUnit // q ∉ D})

theorem projDownChain_bot (D : LowerSet RatUnit) : projDownChain D ⊥ = ⊥ :=
  rfl

theorem projDownChain_coe_mem {D : LowerSet RatUnit} {q : RatUnit} (hq : q ∈ D) :
    projDownChain D (q : WithBot RatUnit) = ⊥ := by
  classical
  exact dite_eq_left hq

theorem projDownChain_coe_notMem {D : LowerSet RatUnit} {q : RatUnit} (hq : q ∉ D) :
    projDownChain D (q : WithBot RatUnit) = (⟨q, hq⟩ : {q : RatUnit // q ∉ D}) := by
  classical
  exact dite_eq_right hq

/-- Embed `DownChain D` into `WithBot RatUnit`. -/
@[expose] def liftDownChain {D : LowerSet RatUnit} : DownChain D → WithBot RatUnit :=
  WithBot.recBotCoe ⊥ fun r ↦ (r.1 : WithBot RatUnit)

theorem liftDownChain_def {D : LowerSet RatUnit} :
    (@liftDownChain D) = WithBot.recBotCoe ⊥ fun r ↦ (r.1 : WithBot RatUnit) :=
  rfl

@[simp]
theorem liftDownChain_bot {D : LowerSet RatUnit} : liftDownChain (⊥ : DownChain D) = ⊥ :=
  rfl

@[simp]
theorem liftDownChain_coe {D : LowerSet RatUnit} (r : {q : RatUnit // q ∉ D}) :
    liftDownChain (r : DownChain D) = (r.1 : WithBot RatUnit) :=
  rfl

@[simp]
theorem projDownChain_liftDownChain {D : LowerSet RatUnit} (x : DownChain D) :
    projDownChain D (liftDownChain x) = x := by
  cases x using WithBot.recBotCoe with
  | bot => rfl
  | coe q => exact projDownChain_coe_notMem q.2

theorem projDownChain_mono (D : LowerSet RatUnit) : Monotone (projDownChain D) := by
  intro a b hab
  cases a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe p =>
    cases b using WithBot.recBotCoe with
    | bot => exact (not_lt_of_ge hab (WithBot.bot_lt_coe _)).elim
    | coe q =>
      by_cases hp : p ∈ D
      · rw [projDownChain_coe_mem hp]; exact bot_le
      · have hpq : p ≤ q := WithBot.coe_le_coe.mp hab
        have hq : q ∉ D := fun hqD ↦ hp (D.lower hpq hqD)
        rw [projDownChain_coe_notMem hp, projDownChain_coe_notMem hq, WithBot.coe_le_coe]
        exact hpq

theorem projDownChain_max (D : LowerSet RatUnit) (a b : WithBot RatUnit) :
    projDownChain D (max a b) = max (projDownChain D a) (projDownChain D b) :=
  (projDownChain_mono D).map_max

/-- Unary operation `f_q` on `DownChain D`. -/
@[expose] noncomputable def downMul (D : LowerSet RatUnit) (q : RatUnit) (x : DownChain D) :
    DownChain D :=
  projDownChain D (lukMul (q : WithBot RatUnit) (liftDownChain x))

theorem downMul_def (D : LowerSet RatUnit) (q : RatUnit) (x : DownChain D) :
    downMul D q x = projDownChain D (lukMul (q : WithBot RatUnit) (liftDownChain x)) :=
  rfl

@[simp]
theorem downMul_bot (D : LowerSet RatUnit) (q : RatUnit) : downMul D q ⊥ = ⊥ :=
  rfl

theorem projDownChain_lukMul (D : LowerSet RatUnit) (q : RatUnit) (a : WithBot RatUnit) :
    projDownChain D (lukMul (q : WithBot RatUnit) a) = downMul D q (projDownChain D a) := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    by_cases hr : r ∈ D
    · rw [projDownChain_coe_mem hr, downMul_bot]
      have hle : lukMul (q : WithBot RatUnit) (r : WithBot RatUnit) ≤ (r : WithBot RatUnit) :=
        lukMul_le_right _ _
      exact le_bot_iff.mp ((projDownChain_mono D hle).trans (le_of_eq (projDownChain_coe_mem hr)))
    · rw [projDownChain_coe_notMem hr]
      rfl

theorem downMul_of_mem {D : LowerSet RatUnit} {q : RatUnit} (hq : q ∈ D) (x : DownChain D) :
    downMul D q x = ⊥ := by
  cases x using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    rw [downMul_def]
    change projDownChain D (lukMul (q : WithBot RatUnit) (r.1 : WithBot RatUnit)) = ⊥
    by_cases hpq : 1 ≤ q.1 + r.1.1
    · rw [lukMul_coe_coe, dite_eq_left hpq]
      refine projDownChain_coe_mem (D.lower ?_ hq)
      exact Subtype.mk_le_mk.mpr (by linarith [r.1.2.2])
    · rw [lukMul_coe_coe, dite_eq_right hpq, projDownChain_bot]

/-- `JmtLang.Structure` on `DownChain D`. -/
@[expose, instance_reducible]
noncomputable def downChainStruct (D : LowerSet RatUnit) : JmtLang.Structure (DownChain D) where
  funMap
    | .zero, _ => ⊥
    | .mul q, xs => downMul D q (xs 0)
    | .join, xs => max (xs 0) (xs 1)
  RelMap r _ := nomatch r

attribute [local instance] downChainStruct

@[simp]
theorem downChainStruct_funMap_zero (D : LowerSet RatUnit) (xs : Fin 0 → DownChain D) :
    (downChainStruct D).funMap JmtSym.zero xs = ⊥ :=
  rfl

@[simp]
theorem downChainStruct_funMap_mul (D : LowerSet RatUnit) (q : RatUnit)
    (xs : Fin 1 → DownChain D) :
    (downChainStruct D).funMap (JmtSym.mul q) xs = downMul D q (xs 0) :=
  rfl

@[simp]
theorem downChainStruct_funMap_join (D : LowerSet RatUnit) (xs : Fin 2 → DownChain D) :
    (downChainStruct D).funMap JmtSym.join xs = max (xs 0) (xs 1) :=
  rfl

theorem realize_jmtZero (D : LowerSet RatUnit) {n : ℕ} (v : Fin n → DownChain D) :
    @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v jmtZero = ⊥ :=
  rfl

theorem realize_jmtMul (D : LowerSet RatUnit) {n : ℕ} (v : Fin n → DownChain D)
    (q : RatUnit) (s : JmtLang.Term (Fin n)) :
    @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v (jmtMul q s) =
      downMul D q (@Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v s) :=
  rfl

theorem realize_jmtJoin (D : LowerSet RatUnit) {n : ℕ} (v : Fin n → DownChain D)
    (s t : JmtLang.Term (Fin n)) :
    @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v (jmtJoin s t) =
      max (@Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v s)
        (@Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v t) :=
  rfl

private lemma downMul_one (D : LowerSet RatUnit) (x : DownChain D) :
    downMul D ratUnitOne x = x := by
  rw [downMul_def, lukMul_one_left, projDownChain_liftDownChain]

private lemma downMul_comp_ge (D : LowerSet RatUnit) {p q : RatUnit} (hpq : 1 ≤ p.1 + q.1)
    (x : DownChain D) :
    downMul D p (downMul D q x) = downMul D (lukSubOne hpq) x := by
  calc downMul D p (downMul D q x)
      = downMul D p (projDownChain D (lukMul (q : WithBot RatUnit) (liftDownChain x))) := rfl
    _ = projDownChain D (lukMul (p : WithBot RatUnit)
          (lukMul (q : WithBot RatUnit) (liftDownChain x))) :=
      (projDownChain_lukMul D p _).symm
    _ = projDownChain D (lukMul (lukMul (p : WithBot RatUnit) (q : WithBot RatUnit))
          (liftDownChain x)) := by
      rw [lukMul_assoc]
    _ = downMul D (lukSubOne hpq) x := by
      rw [lukMul_coe_coe, dite_eq_left hpq]
      rfl

private lemma downMul_comp_lt (D : LowerSet RatUnit) {p q : RatUnit} (hpq : p.1 + q.1 < 1)
    (x : DownChain D) :
    downMul D p (downMul D q x) = ⊥ := by
  calc downMul D p (downMul D q x)
      = downMul D p (projDownChain D (lukMul (q : WithBot RatUnit) (liftDownChain x))) := rfl
    _ = projDownChain D (lukMul (p : WithBot RatUnit)
          (lukMul (q : WithBot RatUnit) (liftDownChain x))) :=
      (projDownChain_lukMul D p _).symm
    _ = projDownChain D (lukMul (lukMul (p : WithBot RatUnit) (q : WithBot RatUnit))
          (liftDownChain x)) := by
      rw [lukMul_assoc]
    _ = ⊥ := by
      rw [lukMul_coe_coe, dite_eq_right (not_le_of_gt hpq), lukMul_bot_left, projDownChain_bot]

private lemma downMul_mono (D : LowerSet RatUnit) {p q : RatUnit} (hpq : p ≤ q)
    (x : DownChain D) :
    downMul D p x ≤ downMul D q x :=
  projDownChain_mono D (lukMul_mono_left (WithBot.coe_le_coe.mpr hpq) (liftDownChain x))

private lemma liftDownChain_mono {D : LowerSet RatUnit} :
    Monotone (@liftDownChain D) := by
  intro a b hab
  cases a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe p =>
    cases b using WithBot.recBotCoe with
    | bot => exact (not_lt_of_ge hab (WithBot.bot_lt_coe _)).elim
    | coe q =>
      have hpq : p ≤ q := WithBot.coe_le_coe.mp hab
      exact WithBot.coe_le_coe.mpr (Subtype.coe_le_coe.mpr hpq)

private lemma downMul_max (D : LowerSet RatUnit) (q : RatUnit) (x y : DownChain D) :
    downMul D q (max x y) = max (downMul D q x) (downMul D q y) :=
  ((projDownChain_mono D).comp
    (Monotone.comp (fun _ _ h ↦ lukMul_mono_right (q : WithBot RatUnit) h)
      liftDownChain_mono)).map_max

/-- `downChainStruct D` satisfies every generating axiom in `JmtAxiom`. -/
theorem downChainStruct_models_axiom (D : LowerSet RatUnit) {e : JmtLang.FinEquation}
    (he : JmtAxiom e) :
    @SatisfiesEquation JmtLang (DownChain D) (downChainStruct D) (Fin e.1) e.2.1 e.2.2 := by
  rw [satisfiesEquation_iff]
  intro v
  cases he <;>
    simp only [Term.realize, Structure.funMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  case join_idem => exact max_self _
  case join_comm => exact max_comm _ _
  case join_assoc => exact max_assoc _ _ _
  case join_zero => exact max_bot_right _
  case mul_zero => exact downMul_bot D _
  case mul_join q => exact downMul_max D q _ _
  case mul_one => exact downMul_one D _
  case mul_comp_ge hpq => exact downMul_comp_ge D hpq _
  case mul_comp_lt hpq => exact downMul_comp_lt D hpq _
  case mul_mono hpq => exact max_eq_right (downMul_mono D hpq _)

/-- Axiom set combining `JmtAxiom` with `{f_q(x₀) ≈ 0 | q ∈ D}`. -/
@[expose] def axiomsWithLower (D : LowerSet RatUnit) : Set JmtLang.FinEquation :=
  {e : JmtLang.FinEquation | JmtAxiom e} ∪ (fun q ↦ mulZeroEq q) '' (D : Set RatUnit)

theorem axiomsWithLower_def (D : LowerSet RatUnit) :
    axiomsWithLower D =
      {e : JmtLang.FinEquation | JmtAxiom e} ∪ (fun q ↦ mulZeroEq q) '' (D : Set RatUnit) :=
  rfl

/-- `downChainStruct D` models `axiomsWithLower D`. -/
theorem downChainStruct_models_axiomsWithLower (D : LowerSet RatUnit) {e : JmtLang.FinEquation}
    (he : e ∈ axiomsWithLower D) :
    @SatisfiesEquation JmtLang (DownChain D) (downChainStruct D) (Fin e.1) e.2.1 e.2.2 := by
  rcases he with hax | ⟨q, hq, rfl⟩
  · exact downChainStruct_models_axiom D hax
  · rw [satisfiesEquation_iff]
    intro v
    simp only [mulZeroEq_def, jmtMul_def, jmtZero_def, Term.realize, Structure.funMap,
      Matrix.cons_val_zero]
    exact downMul_of_mem hq _

end ChainTheory

end Papers.arxiv_2603_27203
