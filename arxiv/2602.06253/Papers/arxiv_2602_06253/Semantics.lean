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
# Relational, Birelational, and Predicate Semantics (`Kt2` and `IKt2`)

Formalizes Sections 3.1–3.4 of `arXiv:2602.06253v1`:
- Birelational structures & Henkin models (`BirelStruct`, `BirelModel`, `prop:brelsoundness`);
- Predicate structures & Henkin models (`PredStruct`, `PredModel`, `birelCollapse`,
  `prop:breltoprel`, `ikt2_sound_pred`);
- Classical relational structures & Henkin models (`RelStruct`, `RelModel`,
  `classical-rel-soundness`);
- Case-1 counterexamples refuting literal statements of `prop:IK-thm` items 5–6
  (`not_kt2_prop_IK_thm_5_literal`, `not_kt2_prop_IK_thm_6_literal`) and `dfn:birel-structures`
  `□` satisfaction (`BirelStruct.satLiteral`, `not_birel_satLiteral_mono_and_sound`).
-/

namespace Papers.arxiv_2602_06253

public section

universe u

/-! ### Shared Environment & Local Syntax Equation Helpers -/

/-- Prepend valuation `V` at de Bruijn index `0` in environment `ρ`. -/
@[expose] def consEnv {α : Type u} (V : α) (ρ : ℕ → α) : ℕ → α
  | 0 => V
  | k + 1 => ρ k

/-- Insert valuation `V` at de Bruijn cutoff `c` in environment `ρ`. -/
@[expose] def insertEnvAt {α : Type u} (c : ℕ) (V : α) (ρ : ℕ → α) (i : ℕ) : α :=
  if i < c then ρ i else if i = c then V else ρ (i - 1)

@[simp] theorem consEnv_zero {α : Type u} (V : α) (ρ : ℕ → α) :
    consEnv V ρ 0 = V := rfl

@[simp] theorem consEnv_succ {α : Type u} (V : α) (ρ : ℕ → α) (k : ℕ) :
    consEnv V ρ (k + 1) = ρ k := rfl

private theorem insertEnvAt_zero {α : Type u} (V : α) (ρ : ℕ → α) :
    insertEnvAt 0 V ρ = consEnv V ρ := by
  funext i
  cases i with
  | zero => simp [insertEnvAt, consEnv]
  | succ k => simp [insertEnvAt, consEnv]

private theorem consEnv_insertEnvAt {α : Type u} (c : ℕ) (V X : α) (ρ : ℕ → α) :
    consEnv X (insertEnvAt c V ρ) = insertEnvAt (c + 1) V (consEnv X ρ) := by
  funext i
  cases i with
  | zero => simp [insertEnvAt, consEnv]
  | succ k =>
    simp only [consEnv, insertEnvAt]
    split_ifs with hlt h1 heq h2 h3
    · cases k <;> rfl
    · omega
    · omega
    · omega
    · rfl
    · omega
    · omega
    · omega
    · have hpos : k ≠ 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rfl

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
private theorem abstractProp_prop (P c Q : ℕ) :
    Formula.abstractProp P c (.prop Q) = if Q = P then .bvar c else .prop Q := rfl
private theorem abstractProp_bvar (P c i : ℕ) :
    Formula.abstractProp P c (.bvar i) = if c ≤ i then .bvar (i + 1) else .bvar i := rfl
private theorem abstractProp_imp (P c : ℕ) (A B : Formula) :
    Formula.abstractProp P c (.imp A B) =
      .imp (Formula.abstractProp P c A) (Formula.abstractProp P c B) := rfl
private theorem abstractProp_box (P c : ℕ) (A : Formula) :
    Formula.abstractProp P c (.box A) = .box (Formula.abstractProp P c A) := rfl
private theorem abstractProp_bbox (P c : ℕ) (A : Formula) :
    Formula.abstractProp P c (.bbox A) = .bbox (Formula.abstractProp P c A) := rfl
private theorem abstractProp_all (P c : ℕ) (A : Formula) :
    Formula.abstractProp P c (.all A) = .all (Formula.abstractProp P (c + 1) A) := rfl

/-! ### Birelational Semantics (`dfn:birel-structures`, Section 3.2) -/

/-- A birelational structure `(W, ≤, R, 𝒲)` with partial order `≤`, modal accessibility `R`,
forward/backward bisimulation (`F1`/`F2`), and upward-closed predicate domain `𝒲`. -/
structure BirelStruct : Type (u + 1) where
  /-- Carrier set of worlds `W`. -/
  World : Type u
  /-- Intuitionistic persistence preorder / partial order `≤`. -/
  le : World → World → Prop
  /-- Reflexivity of `≤`. -/
  le_refl : ∀ v, le v v
  /-- Transitivity of `≤`. -/
  le_trans : ∀ {u v w}, le u v → le v w → le u w
  /-- Antisymmetry of `≤`. -/
  le_antisymm : ∀ {u v}, le u v → le v u → u = v
  /-- Modal accessibility relation `R`. -/
  rel : World → World → Prop
  /-- Forward bisimulation frame condition (`F1`). -/
  bisim_fwd : ∀ {v w w'}, rel v w → le w w' → ∃ v', le v v' ∧ rel v' w'
  /-- Backward bisimulation frame condition (`F2`). -/
  bisim_bwd : ∀ {v v' w}, le v v' → rel v w → ∃ w', le w w' ∧ rel v' w'
  /-- Second-order domain of admissible upward-closed propositions `𝒲`. -/
  predDom : Set (World → Prop)
  /-- Upward closure of every proposition in `predDom`. -/
  predDom_upward : ∀ {V}, V ∈ predDom → ∀ {v v'}, le v v' → V v → V v'

/-- A birelational model equipping a `BirelStruct` with an upward-closed interpretation `I`. -/
structure BirelModel extends BirelStruct.{u} where
  /-- Valuation `I` assigning an admissible upward-closed predicate to each atomic symbol. -/
  interp : ℕ → World → Prop
  /-- Admissibility of `interp P` in `predDom`. -/
  interp_mem : ∀ P, interp P ∈ predDom

/-- Forcing / satisfaction `v ⊨_S^I,ρ A` in a birelational structure `S` under valuation `I`. -/
@[expose] def BirelStruct.sat (S : BirelStruct.{u}) (I : ℕ → S.World → Prop)
    (ρ : ℕ → S.World → Prop) (v : S.World) : Formula → Prop
  | .prop P => I P v
  | .bvar i => ρ i v
  | .imp A C => ∀ v', S.le v v' → S.sat I ρ v' A → S.sat I ρ v' C
  | .box A => ∀ v' w', S.le v v' → S.rel v' w' → S.sat I ρ w' A
  | .bbox A => ∀ u' v', S.le v v' → S.rel u' v' → S.sat I ρ u' A
  | .all A => ∀ v', S.le v v' → ∀ V ∈ S.predDom, S.sat I (consEnv V ρ) v' A

/-- Forcing / satisfaction `v ⊨_B^ρ A` in a birelational model `B`. -/
abbrev BirelModel.sat (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (A : Formula) : Prop :=
  B.toBirelStruct.sat B.interp ρ v A

@[simp] theorem BirelModel.sat_prop (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (P : ℕ) : B.sat ρ v (.prop P) ↔ B.interp P v := Iff.rfl
@[simp] theorem BirelModel.sat_bvar (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (i : ℕ) : B.sat ρ v (.bvar i) ↔ ρ i v := Iff.rfl
@[simp] theorem BirelModel.sat_imp (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (A C : Formula) :
    B.sat ρ v (.imp A C) ↔ ∀ v', B.le v v' → B.sat ρ v' A → B.sat ρ v' C := Iff.rfl
@[simp] theorem BirelModel.sat_box (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (A : Formula) :
    B.sat ρ v (.box A) ↔ ∀ v' w', B.le v v' → B.rel v' w' → B.sat ρ w' A := Iff.rfl
@[simp] theorem BirelModel.sat_bbox (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (A : Formula) :
    B.sat ρ v (.bbox A) ↔ ∀ u' v', B.le v v' → B.rel u' v' → B.sat ρ u' A := Iff.rfl
@[simp] theorem BirelModel.sat_all (B : BirelModel.{u}) (ρ : ℕ → B.World → Prop) (v : B.World)
    (A : Formula) :
    B.sat ρ v (.all A) ↔ ∀ v', B.le v v' → ∀ V ∈ B.predDom, B.sat (consEnv V ρ) v' A :=
  Iff.rfl

/-- Upward monotonicity of forcing in a birelational model (`B.predDom_upward`). -/
theorem BirelModel.sat_mono (B : BirelModel.{u}) {ρ : ℕ → B.World → Prop}
    (hρ : ∀ i, ρ i ∈ B.predDom) {v v' : B.World} (hle : B.le v v') {A : Formula} :
    B.sat ρ v A → B.sat ρ v' A := by
  induction A generalizing v v' with
  | prop P => exact fun h => B.predDom_upward (B.interp_mem P) hle h
  | bvar i => exact fun h => B.predDom_upward (hρ i) hle h
  | imp A C _ _ =>
    intro h w hw hA
    exact h w (B.le_trans hle hw) hA
  | box A _ =>
    intro h w u hw hrel
    exact h w u (B.le_trans hle hw) hrel
  | bbox A _ =>
    intro h u w hw hrel
    exact h u w (B.le_trans hle hw) hrel
  | all A _ =>
    intro h w hw V hV
    exact h w (B.le_trans hle hw) V hV

/-- Satisfaction of formulas with `ClosedAt k` depends only on the first `k` variables. -/
theorem BirelModel.sat_congr_closedAt (B : BirelModel.{u}) {k : ℕ} {ρ₁ ρ₂ : ℕ → B.World → Prop}
    (hρ : ∀ i < k, ρ₁ i = ρ₂ i) {v : B.World} {A : Formula} (hA : A.ClosedAt k) :
    B.sat ρ₁ v A ↔ B.sat ρ₂ v A := by
  induction A generalizing k ρ₁ ρ₂ v with
  | prop _ => rfl
  | bvar i =>
    have := hρ i hA
    simp [this]
  | imp A C ihA ihC =>
    simp only [sat_imp]
    constructor <;> intro h v' hv' hA'
    · exact (ihC hρ hA.2).mp (h v' hv' ((ihA hρ hA.1).mpr hA'))
    · exact (ihC hρ hA.2).mpr (h v' hv' ((ihA hρ hA.1).mp hA'))
  | box A ih =>
    simp only [sat_box]
    constructor <;> intro h v' w' hv' hrel
    · exact (ih hρ hA).mp (h v' w' hv' hrel)
    · exact (ih hρ hA).mpr (h v' w' hv' hrel)
  | bbox A ih =>
    simp only [sat_bbox]
    constructor <;> intro h u' v' hv' hrel
    · exact (ih hρ hA).mp (h u' v' hv' hrel)
    · exact (ih hρ hA).mpr (h u' v' hv' hrel)
  | all A ih =>
    simp only [sat_all]
    have hcons : ∀ V, ∀ i < k + 1, consEnv V ρ₁ i = consEnv V ρ₂ i := by
      intro V i hi
      cases i with
      | zero => rfl
      | succ j => exact hρ j (Nat.succ_lt_succ_iff.mp hi)
    constructor <;> intro h v' hv' V hV
    · exact (ih (hcons V) hA).mp (h v' hv' V hV)
    · exact (ih (hcons V) hA).mpr (h v' hv' V hV)

theorem BirelModel.sat_shift (B : BirelModel.{u}) (c : ℕ) (V : B.World → Prop)
    (ρ : ℕ → B.World → Prop) (v : B.World) (A : Formula) :
    B.sat (insertEnvAt c V ρ) v (A.shift 1 c) ↔ B.sat ρ v A := by
  induction A generalizing c ρ v with
  | prop _ => rw [Formula.shift_prop]; simp [sat_prop]
  | bvar i =>
    rw [shift_bvar]
    by_cases h : c ≤ i
    · have h1 : ¬ i + 1 < c := by omega
      have h2 : i + 1 ≠ c := by omega
      simp [h, insertEnvAt, h1, h2]
    · have h1 : i < c := by omega
      simp [h, insertEnvAt, h1]
  | imp A C ihA ihC =>
    rw [Formula.shift_imp]
    simp only [sat_imp]
    constructor <;> intro h v' hv' hA
    · exact (ihC c ρ v').mp (h v' hv' ((ihA c ρ v').mpr hA))
    · exact (ihC c ρ v').mpr (h v' hv' ((ihA c ρ v').mp hA))
  | box A ih =>
    rw [Formula.shift_box]
    simp only [sat_box]
    constructor <;> intro h v' w' hv' hrel
    · exact (ih c ρ w').mp (h v' w' hv' hrel)
    · exact (ih c ρ w').mpr (h v' w' hv' hrel)
  | bbox A ih =>
    rw [Formula.shift_bbox]
    simp only [sat_bbox]
    constructor <;> intro h u' v' hv' hrel
    · exact (ih c ρ u').mp (h u' v' hv' hrel)
    · exact (ih c ρ u').mpr (h u' v' hv' hrel)
  | all A ih =>
    rw [Formula.shift_all]
    simp only [sat_all]
    constructor <;> intro h v' hv' X hX
    · exact (ih (c + 1) (consEnv X ρ) v').mp
        (by simpa [consEnv_insertEnvAt] using h v' hv' X hX)
    · simpa [consEnv_insertEnvAt] using (ih (c + 1) (consEnv X ρ) v').mpr (h v' hv' X hX)

theorem BirelModel.sat_psubst (B : BirelModel.{u}) (σ : ℕ → Formula)
    (ρ : ℕ → B.World → Prop) (v : B.World) (A : Formula) :
    B.sat ρ v (A.psubst σ) ↔ B.sat (fun i w => B.sat ρ w (σ i)) v A := by
  induction A generalizing σ ρ v with
  | prop _ => rw [Formula.psubst_prop]; simp [sat_prop]
  | bvar _ => rw [Formula.psubst_bvar]; rfl
  | imp A C ihA ihC =>
    rw [Formula.psubst_imp]
    simp only [sat_imp]
    constructor <;> intro h v' hv' hA
    · exact (ihC σ ρ v').mp (h v' hv' ((ihA σ ρ v').mpr hA))
    · exact (ihC σ ρ v').mpr (h v' hv' ((ihA σ ρ v').mp hA))
  | box A ih =>
    rw [Formula.psubst_box]
    simp only [sat_box]
    constructor <;> intro h v' w' hv' hrel
    · exact (ih σ ρ w').mp (h v' w' hv' hrel)
    · exact (ih σ ρ w').mpr (h v' w' hv' hrel)
  | bbox A ih =>
    rw [Formula.psubst_bbox]
    simp only [sat_bbox]
    constructor <;> intro h u' v' hv' hrel
    · exact (ih σ ρ u').mp (h u' v' hv' hrel)
    · exact (ih σ ρ u').mpr (h u' v' hv' hrel)
  | all A ih =>
    rw [Formula.psubst_all]
    simp only [sat_all]
    have henv : ∀ X,
        (fun i w => B.sat (consEnv X ρ) w (Formula.liftSubst σ i)) =
          consEnv X (fun i w => B.sat ρ w (σ i)) := by
      intro X
      funext i w
      cases i with
      | zero => rw [liftSubst_zero]; rfl
      | succ j =>
        rw [liftSubst_succ, ← insertEnvAt_zero]
        exact propext (B.sat_shift 0 X ρ w (σ j))
    constructor <;> intro h v' hv' X hX
    · rw [← henv X]
      exact (ih (Formula.liftSubst σ) (consEnv X ρ) v').mp (h v' hv' X hX)
    · have h' := (ih (Formula.liftSubst σ) (consEnv X ρ) v').mpr
      rw [henv X] at h'
      exact h' (h v' hv' X hX)

theorem BirelModel.sat_subst0 (B : BirelModel.{u}) (C A : Formula)
    (ρ : ℕ → B.World → Prop) (v : B.World) :
    B.sat ρ v (A.subst0 C) ↔ B.sat (consEnv (fun w => B.sat ρ w C) ρ) v A := by
  rw [subst0_eq, B.sat_psubst]
  have hfun : (fun i w => B.sat ρ w (Formula.consSubst C .bvar i)) =
      consEnv (fun w => B.sat ρ w C) ρ := by
    funext i w
    cases i with
    | zero => rw [consSubst_zero]; rfl
    | succ j => rw [consSubst_succ]; rfl
  rw [hfun]

/-- Update the valuation of propositional atom `P` in a birelational model `B`. -/
@[expose] def BirelModel.updateInterp (B : BirelModel.{u}) (P : ℕ) (V : B.World → Prop)
    (hV : V ∈ B.predDom) : BirelModel.{u} where
  toBirelStruct := B.toBirelStruct
  interp Q := if Q = P then V else B.interp Q
  interp_mem Q := by
    split_ifs
    · exact hV
    · exact B.interp_mem Q

private theorem birelStruct_sat_update (S : BirelStruct.{u}) (I : ℕ → S.World → Prop)
    (P : ℕ) (V : S.World → Prop) (c : ℕ) (ρ : ℕ → S.World → Prop) (v : S.World)
    (A : Formula) :
    S.sat (fun Q => if Q = P then V else I Q) ρ v A ↔
      S.sat I (insertEnvAt c V ρ) v (A.abstractProp P c) := by
  induction A generalizing c ρ v with
  | prop Q =>
    rw [abstractProp_prop]
    by_cases h : Q = P
    · subst h
      simp [BirelStruct.sat, insertEnvAt]
    · simp [BirelStruct.sat, h]
  | bvar i =>
    rw [abstractProp_bvar]
    by_cases h : c ≤ i
    · have h1 : ¬ i + 1 < c := by omega
      have h2 : i + 1 ≠ c := by omega
      simp [BirelStruct.sat, h, insertEnvAt, h1, h2]
    · have h1 : i < c := by omega
      simp [BirelStruct.sat, h, insertEnvAt, h1]
  | imp A C ihA ihC =>
    rw [abstractProp_imp]
    simp only [BirelStruct.sat]
    constructor <;> intro h v' hv' hA
    · exact (ihC c ρ v').mp (h v' hv' ((ihA c ρ v').mpr hA))
    · exact (ihC c ρ v').mpr (h v' hv' ((ihA c ρ v').mp hA))
  | box A ih =>
    rw [abstractProp_box]
    simp only [BirelStruct.sat]
    constructor <;> intro h v' w' hv' hrel
    · exact (ih c ρ w').mp (h v' w' hv' hrel)
    · exact (ih c ρ w').mpr (h v' w' hv' hrel)
  | bbox A ih =>
    rw [abstractProp_bbox]
    simp only [BirelStruct.sat]
    constructor <;> intro h u' v' hv' hrel
    · exact (ih c ρ u').mp (h u' v' hv' hrel)
    · exact (ih c ρ u').mpr (h u' v' hv' hrel)
  | all A ih =>
    rw [abstractProp_all]
    simp only [BirelStruct.sat]
    constructor <;> intro h v' hv' X hX
    · rw [consEnv_insertEnvAt]
      exact (ih (c + 1) (consEnv X ρ) v').mp (h v' hv' X hX)
    · have h' := h v' hv' X hX
      rw [consEnv_insertEnvAt] at h'
      exact (ih (c + 1) (consEnv X ρ) v').mpr h'

theorem BirelModel.sat_updateInterp (B : BirelModel.{u}) (P : ℕ) (V : B.World → Prop)
    (hV : V ∈ B.predDom) (c : ℕ) (ρ : ℕ → B.World → Prop) (v : B.World) (A : Formula) :
    (B.updateInterp P V hV).sat ρ v A ↔ B.sat (insertEnvAt c V ρ) v (A.abstractProp P c) :=
  birelStruct_sat_update B.toBirelStruct B.interp P V c ρ v A

/-- Comprehension condition for a birelational model (`semantics.tex` L45). -/
def BirelModel.IsComprehensive (B : BirelModel.{u}) : Prop :=
  ∀ (C : Formula) (ρ : ℕ → B.World → Prop),
    (∀ i, ρ i ∈ B.predDom) → (fun w => B.sat ρ w C) ∈ B.predDom

theorem BirelModel.updateInterp_isComprehensive {B : BirelModel.{u}}
    (hcomp : B.IsComprehensive) (P : ℕ) (V : B.World → Prop) (hV : V ∈ B.predDom) :
    (B.updateInterp P V hV).IsComprehensive := by
  intro C ρ hρ
  let ρ₀ : ℕ → B.World → Prop := ρ
  have hρ' : ∀ i, consEnv V ρ₀ i ∈ B.predDom := by
    intro i
    cases i with
    | zero => exact hV
    | succ j => exact hρ j
  have heq : (fun w => (B.updateInterp P V hV).sat ρ₀ w C) =
      (fun w => B.sat (consEnv V ρ₀) w (C.abstractProp P 0)) := by
    funext w
    have hsat := B.sat_updateInterp P V hV 0 ρ₀ w C
    rw [insertEnvAt_zero] at hsat
    exact propext hsat
  change (fun w => (B.updateInterp P V hV).sat ρ₀ w C) ∈ B.predDom
  rw [heq]
  exact hcomp (C.abstractProp P 0) (consEnv V ρ₀) hρ'

/-- Global validity of a formula in a birelational model `B`. -/
def BirelModel.Valid (B : BirelModel.{u}) (A : Formula) : Prop :=
  ∀ v : B.World, B.sat (fun _ => B.interp 0) v A

private theorem birel_gen_step (B : BirelModel.{u}) {A₀ : Formula} {P : ℕ}
    (hA : Formula.ClosedAt 1 A₀) (hPA : P ∉ A₀.propSyms)
    (V : B.World → Prop) (hV : V ∈ B.predDom) (v' : B.World)
    (hB' : (B.updateInterp P V hV).sat (fun _ => (B.updateInterp P V hV).interp 0) v'
      (A₀.subst0 (.prop P))) :
    B.sat (consEnv V (fun _ => B.interp 0)) v' A₀ := by
  have hcongr1 : (B.updateInterp P V hV).sat (fun _ => V) v' (A₀.subst0 (.prop P)) ↔
      (B.updateInterp P V hV).sat (fun _ => (B.updateInterp P V hV).interp 0) v'
        (A₀.subst0 (.prop P)) :=
    (B.updateInterp P V hV).sat_congr_closedAt (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (Formula.isClosed_subst0 hA trivial)
  have hsub := ((B.updateInterp P V hV).sat_subst0 (.prop P) A₀ (fun _ => V) v').mp
    (hcongr1.mpr hB')
  have hVeq : (fun w => (B.updateInterp P V hV).sat (fun _ => V) w (.prop P)) = V := by
    funext w
    apply propext
    change (if P = P then V else B.interp P) w ↔ V w
    simp
  have hsub' : (B.updateInterp P V hV).sat (consEnv V (fun _ => V)) v' A₀ := by
    rwa [hVeq] at hsub
  have h1 := ((B.sat_updateInterp P V hV 0 (consEnv V (fun _ => V)) v' A₀).mp hsub')
  rw [Formula.abstractProp_not_mem hPA] at h1
  have h2 := (B.sat_shift 0 V (consEnv V (fun _ => V)) v' A₀).mp h1
  exact (B.sat_congr_closedAt (k := 1) (fun i hi => by
    cases i with
    | zero => rfl
    | succ j => exact absurd hi (by omega)) hA).mpr h2

/-- Proposition `prop:brelsoundness` (Section 3.2): soundness of `IKt2` for comprehensive
birelational models. -/
theorem ikt2_sound_birel {A : Formula} (h : IKt2Provable A) :
    ∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A := by
  have hcore : IKt2CoreProvable A := ikt2Core_iff_ikt2.mpr h
  clear h
  induction hcore with
  | axK hA hB =>
    intro B _ v v' _ hAv' v'' hv'' _
    exact B.sat_mono (fun _ => B.interp_mem 0) hv'' hAv'
  | axS hA hB hC =>
    intro B _ v v₁ _ h1 v₂ hv₂ h2 v₃ hv₃ hA3
    exact h1 v₃ (B.le_trans hv₂ hv₃) hA3 v₃ (B.le_refl v₃) (h2 v₃ hv₃ hA3)
  | axFunAll hA hB =>
    intro B _ v v₁ _ h1 v₂ hv₂ h2 v₃ hv₃ V hV
    exact h1 v₃ (B.le_trans hv₂ hv₃) V hV v₃ (B.le_refl v₃) (h2 v₃ hv₃ V hV)
  | @axVac A₀ hA =>
    intro B _ v v₁ _ hA₁ v₂ hv₂ V _
    exact (B.sat_congr_closedAt (k := 0) (fun _ hi => absurd hi (Nat.not_lt_zero _)) hA).mpr
      (B.sat_mono (fun _ => B.interp_mem 0) hv₂ hA₁)
  | @axCA A₀ C₀ hA hC =>
    intro B hcomp v v₁ _ hall
    have hCmem : (fun w => B.sat (fun _ => B.interp 0) w C₀) ∈ B.predDom :=
      hcomp C₀ (fun _ => B.interp 0) (fun _ => B.interp_mem 0)
    exact (B.sat_subst0 C₀ A₀ (fun _ => B.interp 0) v₁).mpr (hall v₁ (B.le_refl v₁) _ hCmem)
  | mp h1 _ ih1 ih2 =>
    intro B hcomp v
    exact ih1 B hcomp v v (B.le_refl v) (ih2 B hcomp v)
  | @gen A₀ P hA hPA _ ih =>
    intro B hcomp v v' _ V hV
    have hB' := ih (B.updateInterp P V hV) (B.updateInterp_isComprehensive hcomp P V hV) v'
    exact birel_gen_step B hA hPA V hV v' hB'
  | axDBox hA hB =>
    intro B _ v v₁ _ h1 v₂ hv₂ h2 v₃ w₃ hv₃ hrel
    exact h1 v₃ w₃ (B.le_trans hv₂ hv₃) hrel w₃ (B.le_refl w₃) (h2 v₃ w₃ hv₃ hrel)
  | axDBBox hA hB =>
    intro B _ v v₁ _ h1 v₂ hv₂ h2 u₃ v₃ hv₃ hrel
    exact h1 u₃ v₃ (B.le_trans hv₂ hv₃) hrel u₃ (B.le_refl u₃) (h2 u₃ v₃ hv₃ hrel)
  | necBox _ ih =>
    intro B hcomp v _ w _ _
    exact ih B hcomp w
  | necBBox _ ih =>
    intro B hcomp v u _ _ _
    exact ih B hcomp u
  | @axAdjBoxBdia A₀ _ =>
    intro B _ v v₁ _ hA₁ v₂ w₂ hv₂ hrel w₃ hw₃ V _ w₄ hw₄ hw₄imp
    have ⟨v₄, hv₂₄, hrel₄⟩ := B.bisim_fwd hrel (B.le_trans hw₃ hw₄)
    have hAv₄ : B.sat (consEnv V (fun _ => B.interp 0)) v₄ (A₀.shift 1 0) := by
      rw [← insertEnvAt_zero]
      exact (B.sat_shift 0 V (fun _ => B.interp 0) v₄ A₀).mpr
        (B.sat_mono (fun _ => B.interp_mem 0) (B.le_trans hv₂ hv₂₄) hA₁)
    have himp := (B.sat_bbox (consEnv V (fun _ => B.interp 0)) w₄
      (.imp (A₀.shift 1 0) (.box (.bvar 0)))).mp hw₄imp v₄ w₄ (B.le_refl w₄) hrel₄
    have hbox := himp v₄ (B.le_refl v₄) hAv₄
    exact (B.sat_box (consEnv V (fun _ => B.interp 0)) v₄ (.bvar 0)).mp
      hbox v₄ w₄ (B.le_refl v₄) hrel₄
  | @axAdjBBoxDia A₀ _ =>
    intro B _ v v₁ _ hA₁ u₂ v₂ hv₂ hrel u₃ hu₃ V _ u₄ hu₄ hu₄imp
    have ⟨v₄, hv₂₄, hrel₄⟩ := B.bisim_bwd (B.le_trans hu₃ hu₄) hrel
    have hAv₄ : B.sat (consEnv V (fun _ => B.interp 0)) v₄ (A₀.shift 1 0) := by
      rw [← insertEnvAt_zero]
      exact (B.sat_shift 0 V (fun _ => B.interp 0) v₄ A₀).mpr
        (B.sat_mono (fun _ => B.interp_mem 0) (B.le_trans hv₂ hv₂₄) hA₁)
    have himp := (B.sat_box (consEnv V (fun _ => B.interp 0)) u₄
      (.imp (A₀.shift 1 0) (.bbox (.bvar 0)))).mp hu₄imp u₄ v₄ (B.le_refl u₄) hrel₄
    have hbbox := himp v₄ (B.le_refl v₄) hAv₄
    exact (B.sat_bbox (consEnv V (fun _ => B.interp 0)) v₄ (.bvar 0)).mp
      hbbox u₄ v₄ (B.le_refl v₄) hrel₄

/-! ### Predicate Semantics (`dfn:pred-structures`, Section 3.3) -/

/-- A two-sorted predicate structure `(S, ≤, W, R^-, 𝒲)`
(`semantics.tex`, `dfn:pred-structures`). -/
structure PredStruct : Type (u + 1) where
  /-- Carrier set of intuitionistic states `S`. -/
  State : Type u
  /-- State persistence partial order `≤`. -/
  le : State → State → Prop
  /-- Reflexivity of `≤`. -/
  le_refl : ∀ a, le a a
  /-- Transitivity of `≤`. -/
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  /-- Antisymmetry of `≤`. -/
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  /-- Constant domain of modal worlds `W`. -/
  World : Type u
  /-- State-indexed modal accessibility relation `R^a`. -/
  rel : State → World → World → Prop
  /-- Monotonicity of modal accessibility along `≤`. -/
  rel_mono : ∀ {a b v w}, le a b → rel a v w → rel b v w
  /-- Second-order domain of admissible state-monotone predicates `𝒲`. -/
  predDom : Set (State → World → Prop)
  /-- Monotonicity of every predicate in `predDom`. -/
  predDom_mono : ∀ {V}, V ∈ predDom → ∀ {a b v}, le a b → V a v → V b v

/-- A predicate model equipping a `PredStruct` with a monotone valuation `I` in `predDom`. -/
structure PredModel extends PredStruct.{u} where
  /-- Valuation `I` assigning an admissible state-monotone predicate to each symbol. -/
  interp : ℕ → State → World → Prop
  /-- Admissibility of `interp P` in `predDom`. -/
  interp_mem : ∀ P, interp P ∈ predDom

/-- Forcing / satisfaction `a, v ⊨_S^I,ρ A` in a predicate structure `S`. -/
@[expose] def PredStruct.sat (S : PredStruct.{u}) (I : ℕ → S.State → S.World → Prop)
    (ρ : ℕ → S.State → S.World → Prop) (a : S.State) (v : S.World) : Formula → Prop
  | .prop P => I P a v
  | .bvar i => ρ i a v
  | .imp A C => ∀ b, S.le a b → S.sat I ρ b v A → S.sat I ρ b v C
  | .box A => ∀ b w, S.le a b → S.rel b v w → S.sat I ρ b w A
  | .bbox A => ∀ b u, S.le a b → S.rel b u v → S.sat I ρ b u A
  | .all A => ∀ b, S.le a b → ∀ V ∈ S.predDom, S.sat I (consEnv V ρ) b v A

/-- Forcing / satisfaction `a, v ⊨_M^ρ A` in a predicate model `M`. -/
abbrev PredModel.sat (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (A : Formula) : Prop :=
  M.toPredStruct.sat M.interp ρ a v A

@[simp] theorem PredModel.sat_prop (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (P : ℕ) : M.sat ρ a v (.prop P) ↔ M.interp P a v := Iff.rfl
@[simp] theorem PredModel.sat_bvar (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (i : ℕ) : M.sat ρ a v (.bvar i) ↔ ρ i a v := Iff.rfl
@[simp] theorem PredModel.sat_imp (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (A C : Formula) :
    M.sat ρ a v (.imp A C) ↔ ∀ b, M.le a b → M.sat ρ b v A → M.sat ρ b v C := Iff.rfl
@[simp] theorem PredModel.sat_box (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (A : Formula) :
    M.sat ρ a v (.box A) ↔ ∀ b w, M.le a b → M.rel b v w → M.sat ρ b w A := Iff.rfl
@[simp] theorem PredModel.sat_bbox (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (A : Formula) :
    M.sat ρ a v (.bbox A) ↔ ∀ b u, M.le a b → M.rel b u v → M.sat ρ b u A := Iff.rfl
@[simp] theorem PredModel.sat_all (M : PredModel.{u}) (ρ : ℕ → M.State → M.World → Prop)
    (a : M.State) (v : M.World) (A : Formula) :
    M.sat ρ a v (.all A) ↔ ∀ b, M.le a b → ∀ V ∈ M.predDom, M.sat (consEnv V ρ) b v A :=
  Iff.rfl

/-- Comprehension condition for a predicate model (`semantics.tex` L209). -/
def PredModel.IsComprehensive (M : PredModel.{u}) : Prop :=
  ∀ (C : Formula) (ρ : ℕ → M.State → M.World → Prop),
    (∀ i, ρ i ∈ M.predDom) → (fun a w => M.sat ρ a w C) ∈ M.predDom

/-- Global validity of a formula in a predicate model `M`. -/
def PredModel.Valid (M : PredModel.{u}) (A : Formula) : Prop :=
  ∀ a : M.State, ∀ v : M.World, M.sat (fun _ => M.interp 0) a v A

/-- Birelational collapse `brcol(S)` of a predicate structure `S` (`semantics.tex` L219). -/
abbrev PredStruct.birelCollapse (S : PredStruct.{u}) : BirelStruct.{u} where
  World := S.State × S.World
  le p q := S.le p.1 q.1 ∧ p.2 = q.2
  le_refl p := ⟨S.le_refl p.1, rfl⟩
  le_trans h1 h2 := ⟨S.le_trans h1.1 h2.1, h1.2.trans h2.2⟩
  le_antisymm h1 h2 := Prod.ext (S.le_antisymm h1.1 h2.1) h1.2
  rel p q := p.1 = q.1 ∧ S.rel p.1 p.2 q.2
  bisim_fwd := by
    rintro ⟨a, v⟩ ⟨a', w⟩ ⟨b, w'⟩ ⟨rfl, hr⟩ ⟨hab, rfl⟩
    exact ⟨(b, v), ⟨hab, rfl⟩, rfl, S.rel_mono hab hr⟩
  bisim_bwd := by
    rintro ⟨a, v⟩ ⟨b, v'⟩ ⟨a', w⟩ ⟨hab, rfl⟩ ⟨rfl, hr⟩
    exact ⟨(b, w), ⟨hab, rfl⟩, rfl, S.rel_mono hab hr⟩
  predDom := (fun V p => V p.1 p.2) '' S.predDom
  predDom_upward := by
    rintro _ ⟨V, hV, rfl⟩ ⟨a, v⟩ ⟨b, v'⟩ ⟨hab, rfl⟩ hVa
    exact S.predDom_mono hV hab hVa

/-- Birelational collapse `brcol(M)` of a predicate model `M`. -/
abbrev PredModel.birelCollapse (M : PredModel.{u}) : BirelModel.{u} where
  toBirelStruct := M.toPredStruct.birelCollapse
  interp P p := M.interp P p.1 p.2
  interp_mem P := ⟨M.interp P, M.interp_mem P, rfl⟩

/-- Proposition `pred-str-equiv-brcol` (`semantics.tex` L266): equivalence of satisfaction in a
predicate model `M` and its birelational collapse `brcol(M)`. -/
theorem PredModel.sat_birelCollapse_iff (M : PredModel.{u})
    (ρ : ℕ → M.State → M.World → Prop) (a : M.State) (v : M.World) (A : Formula) :
    M.birelCollapse.sat (fun i p => ρ i p.1 p.2) (a, v) A ↔ M.sat ρ a v A := by
  induction A generalizing ρ a v with
  | prop P => rfl
  | bvar i => rfl
  | imp A C ihA ihC =>
    simp only [BirelModel.sat_imp, PredModel.sat_imp]
    constructor
    · intro h b hab hAb
      exact (ihC ρ b v).mp (h (b, v) ⟨hab, rfl⟩ ((ihA ρ b v).mpr hAb))
    · rintro h ⟨b, v'⟩ ⟨hab, rfl⟩ hAb
      exact (ihC ρ b v).mpr (h b hab ((ihA ρ b v).mp hAb))
  | box A ih =>
    simp only [BirelModel.sat_box, PredModel.sat_box]
    constructor
    · intro h b w hab hrel
      exact (ih ρ b w).mp (h (b, v) (b, w) ⟨hab, rfl⟩ ⟨rfl, hrel⟩)
    · rintro h ⟨b, v'⟩ ⟨b', w⟩ ⟨hab, rfl⟩ ⟨rfl, hrel⟩
      exact (ih ρ b w).mpr (h b w hab hrel)
  | bbox A ih =>
    simp only [BirelModel.sat_bbox, PredModel.sat_bbox]
    constructor
    · intro h b u hab hrel
      exact (ih ρ b u).mp (h (b, u) (b, v) ⟨hab, rfl⟩ ⟨rfl, hrel⟩)
    · rintro h ⟨b, u⟩ ⟨b', v'⟩ ⟨hab, rfl⟩ ⟨rfl, hrel⟩
      exact (ih ρ b u).mpr (h b u hab hrel)
  | all A ih =>
    simp only [BirelModel.sat_all, PredModel.sat_all]
    constructor
    · intro h b hab V hV
      have hVmem : (fun p : M.State × M.World => V p.1 p.2) ∈ M.birelCollapse.predDom :=
        ⟨V, hV, rfl⟩
      have h1 := h (b, v) ⟨hab, rfl⟩ _ hVmem
      have hcons : consEnv (fun p : M.State × M.World => V p.1 p.2) (fun i p => ρ i p.1 p.2) =
          (fun i p => consEnv V ρ i p.1 p.2) := by
        funext i p; cases i <;> rfl
      rw [hcons] at h1
      exact (ih (consEnv V ρ) b v).mp h1
    · rintro h ⟨b, v'⟩ ⟨hab, rfl⟩ V' hV'
      rcases hV' with ⟨V, hV, rfl⟩
      have hcons : consEnv (fun p : M.State × M.World => V p.1 p.2) (fun i p => ρ i p.1 p.2) =
          (fun i p => consEnv V ρ i p.1 p.2) := by
        funext i p; cases i <;> rfl
      rw [hcons]
      exact (ih (consEnv V ρ) b v).mpr (h b hab V hV)

/-- Corollary `brcol-is-comp` (`semantics.tex` L304): comprehensivity is preserved by
birelational collapse. -/
theorem PredModel.birelCollapse_isComprehensive {M : PredModel.{u}}
    (hcomp : M.IsComprehensive) : M.birelCollapse.IsComprehensive := by
  intro C ρ' hρ'
  let ρ : ℕ → M.State → M.World → Prop := fun i a w => ρ' i (a, w)
  have hρmem : ∀ i, ρ i ∈ M.predDom := by
    intro i
    rcases hρ' i with ⟨V, hV, hVeq⟩
    have heq : ρ i = V := by
      funext a w
      have := congrArg (fun f => f (a, w)) hVeq
      exact this.symm
    exact heq ▸ hV
  have hmem : (fun a w => M.sat ρ a w C) ∈ M.predDom := hcomp C ρ hρmem
  refine ⟨fun a w => M.sat ρ a w C, hmem, ?_⟩
  funext ⟨a, w⟩
  have h1 : M.birelCollapse.sat (fun i p => ρ i p.1 p.2) (a, w) C ↔ M.sat ρ a w C :=
    M.sat_birelCollapse_iff ρ a w C
  have hρeq : (fun i p => ρ i p.1 p.2) = ρ' := by
    funext i ⟨x, y⟩; rfl
  rw [hρeq] at h1
  exact propext h1.symm

/-- Proposition `prop:breltoprel` (`semantics.tex` L321): validity across all comprehensive
birelational models implies validity across all comprehensive predicate models. -/
theorem birel_valid_to_pred_valid {A : Formula}
    (h : ∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A) :
    ∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A := by
  intro M hcomp a v
  have hB := h M.birelCollapse (M.birelCollapse_isComprehensive hcomp) (a, v)
  exact (M.sat_birelCollapse_iff (fun _ => M.interp 0) a v A).mp hB

/-- Soundness of `IKt2` for comprehensive predicate models. -/
theorem ikt2_sound_pred {A : Formula} (h : IKt2Provable A) :
    ∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A :=
  birel_valid_to_pred_valid (ikt2_sound_birel h)

/-- Monotonicity of forcing in a predicate model (`semantics.tex` L328). -/
theorem PredModel.sat_mono (M : PredModel.{u}) {ρ : ℕ → M.State → M.World → Prop}
    (hρ : ∀ i, ρ i ∈ M.predDom) {a b : M.State} (hab : M.le a b) (v : M.World)
    {A : Formula} : M.sat ρ a v A → M.sat ρ b v A := by
  intro h
  have hρ' : ∀ i, (fun p : M.State × M.World => ρ i p.1 p.2) ∈ M.birelCollapse.predDom :=
    fun i => ⟨ρ i, hρ i, rfl⟩
  have h1 := (M.sat_birelCollapse_iff ρ a v A).mpr h
  have h2 := M.birelCollapse.sat_mono hρ' (v := (a, v)) (v' := (b, v)) ⟨hab, rfl⟩ h1
  exact (M.sat_birelCollapse_iff ρ b v A).mp h2

/-! ### Classical Relational Semantics (`semantics.tex`, Section 3.4) -/

/-- A two-sorted (uni)relational structure `(W, R, 𝒲)` (`semantics.tex`, Section 3.4). -/
structure RelStruct : Type (u + 1) where
  /-- Carrier set of modal worlds `W`. -/
  World : Type u
  /-- Modal accessibility relation `R`. -/
  rel : World → World → Prop
  /-- Second-order domain of admissible propositions `𝒲`. -/
  predDom : Set (World → Prop)

/-- A classical relational model equipping a `RelStruct` with a valuation `I` in `predDom`. -/
structure RelModel extends RelStruct.{u} where
  /-- Valuation `I` assigning an admissible predicate to each propositional symbol. -/
  interp : ℕ → World → Prop
  /-- Admissibility of `interp P` in `predDom`. -/
  interp_mem : ∀ P, interp P ∈ predDom

/-- Satisfaction `v ⊨_S^I,ρ A` in a classical relational structure `S`. -/
@[expose] def RelStruct.sat (S : RelStruct.{u}) (I : ℕ → S.World → Prop)
    (ρ : ℕ → S.World → Prop) (v : S.World) : Formula → Prop
  | .prop P => I P v
  | .bvar i => ρ i v
  | .imp A C => S.sat I ρ v A → S.sat I ρ v C
  | .box A => ∀ w, S.rel v w → S.sat I ρ w A
  | .bbox A => ∀ u, S.rel u v → S.sat I ρ u A
  | .all A => ∀ V ∈ S.predDom, S.sat I (consEnv V ρ) v A

/-- Satisfaction `v ⊨_R^ρ A` in a classical relational model `R`. -/
abbrev RelModel.sat (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (A : Formula) : Prop :=
  R.toRelStruct.sat R.interp ρ v A

@[simp] theorem RelModel.sat_prop (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (P : ℕ) : R.sat ρ v (.prop P) ↔ R.interp P v := Iff.rfl
@[simp] theorem RelModel.sat_bvar (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (i : ℕ) : R.sat ρ v (.bvar i) ↔ ρ i v := Iff.rfl
@[simp] theorem RelModel.sat_imp (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (A C : Formula) : R.sat ρ v (.imp A C) ↔ (R.sat ρ v A → R.sat ρ v C) := Iff.rfl
@[simp] theorem RelModel.sat_box (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (A : Formula) : R.sat ρ v (.box A) ↔ ∀ w, R.rel v w → R.sat ρ w A := Iff.rfl
@[simp] theorem RelModel.sat_bbox (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (A : Formula) : R.sat ρ v (.bbox A) ↔ ∀ u, R.rel u v → R.sat ρ u A := Iff.rfl
@[simp] theorem RelModel.sat_all (R : RelModel.{u}) (ρ : ℕ → R.World → Prop) (v : R.World)
    (A : Formula) : R.sat ρ v (.all A) ↔ ∀ V ∈ R.predDom, R.sat (consEnv V ρ) v A := Iff.rfl

/-- Comprehension condition for a classical relational model (`semantics.tex` L377). -/
def RelModel.IsComprehensive (R : RelModel.{u}) : Prop :=
  ∀ (C : Formula) (ρ : ℕ → R.World → Prop),
    (∀ i, ρ i ∈ R.predDom) → (fun w => R.sat ρ w C) ∈ R.predDom

/-- Global validity of a formula in a classical relational model `R`. -/
def RelModel.Valid (R : RelModel.{u}) (A : Formula) : Prop :=
  ∀ v : R.World, R.sat (fun _ => R.interp 0) v A

/-- Expand a classical relational structure into a birelational structure with `le := Eq`. -/
abbrev RelStruct.toBirelStruct (S : RelStruct.{u}) : BirelStruct.{u} where
  World := S.World
  le := Eq
  le_refl _ := rfl
  le_trans := Eq.trans
  le_antisymm h _ := h
  rel := S.rel
  bisim_fwd := by rintro v w w' hr rfl; exact ⟨v, rfl, hr⟩
  bisim_bwd := by rintro v v' w rfl hr; exact ⟨w, rfl, hr⟩
  predDom := S.predDom
  predDom_upward := by rintro V _ v v' rfl hV; exact hV

/-- Expand a classical relational model into a birelational model with `le := Eq`. -/
abbrev RelModel.toBirelModel (R : RelModel.{u}) : BirelModel.{u} where
  toBirelStruct := R.toRelStruct.toBirelStruct
  interp := R.interp
  interp_mem := R.interp_mem

/-- Satisfaction in `R` agrees with satisfaction in `R.toBirelModel`. -/
theorem RelModel.sat_toBirelModel_iff (R : RelModel.{u}) (ρ : ℕ → R.World → Prop)
    (v : R.World) (A : Formula) : R.toBirelModel.sat ρ v A ↔ R.sat ρ v A := by
  induction A generalizing ρ v with
  | prop _ | bvar _ => rfl
  | imp A C ihA ihC =>
    simp only [BirelModel.sat_imp, RelModel.sat_imp]
    constructor
    · intro h hA
      exact (ihC ρ v).mp (h v rfl ((ihA ρ v).mpr hA))
    · rintro h v' rfl hA
      exact (ihC ρ v).mpr (h ((ihA ρ v).mp hA))
  | box A ih =>
    simp only [BirelModel.sat_box, RelModel.sat_box]
    constructor
    · intro h w hr
      exact (ih ρ w).mp (h v w rfl hr)
    · rintro h v' w rfl hr
      exact (ih ρ w).mpr (h w hr)
  | bbox A ih =>
    simp only [BirelModel.sat_bbox, RelModel.sat_bbox]
    constructor
    · intro h u hr
      exact (ih ρ u).mp (h u v rfl hr)
    · rintro h u v' rfl hr
      exact (ih ρ u).mpr (h u hr)
  | all A ih =>
    simp only [BirelModel.sat_all, RelModel.sat_all]
    constructor
    · intro h V hV
      exact (ih (consEnv V ρ) v).mp (h v rfl V hV)
    · rintro h v' rfl V hV
      exact (ih (consEnv V ρ) v).mpr (h V hV)

theorem RelModel.toBirelModel_isComprehensive {R : RelModel.{u}} (hcomp : R.IsComprehensive) :
    R.toBirelModel.IsComprehensive := by
  intro C ρ hρ
  have heq : (fun w => R.toBirelModel.sat ρ w C) = (fun w => R.sat ρ w C) := by
    funext w; exact propext (R.sat_toBirelModel_iff ρ w C)
  change (fun w => R.toBirelModel.sat ρ w C) ∈ R.predDom
  rw [heq]
  exact hcomp C ρ hρ

private theorem neg_eq (A : Formula) : A.neg = A.imp Formula.bot := rfl
private theorem bot_eq : Formula.bot = Formula.all (.bvar 0) := rfl
private theorem dia_eq (A : Formula) :
    A.dia = Formula.all (Formula.imp (Formula.box (Formula.imp (A.shift 1 0)
      (Formula.bbox (Formula.bvar 0)))) (Formula.bvar 0)) := rfl
private theorem bdia_eq (A : Formula) :
    A.bdia = Formula.all (Formula.imp (Formula.bbox (Formula.imp (A.shift 1 0)
      (Formula.box (Formula.bvar 0)))) (Formula.bvar 0)) := rfl

/-- Update the valuation of propositional atom `P` in a classical relational model `R`. -/
@[expose] def RelModel.updateInterp (R : RelModel.{u}) (P : ℕ) (V : R.World → Prop)
    (hV : V ∈ R.predDom) : RelModel.{u} where
  toRelStruct := R.toRelStruct
  interp Q := if Q = P then V else R.interp Q
  interp_mem Q := by split_ifs; exacts [hV, R.interp_mem Q]

private theorem rel_sat_dne (R : RelModel.{u}) (hcomp : R.IsComprehensive)
    (ρ : ℕ → R.World → Prop) (hρ : ∀ i, ρ i ∈ R.predDom) (v : R.World) (A : Formula) :
    R.sat ρ v A.neg.neg → R.sat ρ v A := by
  rw [neg_eq, neg_eq, bot_eq]
  simp only [RelModel.sat_imp, RelModel.sat_all, RelModel.sat_bvar, consEnv_zero]
  intro hnn
  by_contra hnot
  have hbot : ∀ V ∈ R.predDom, V v := hnn (fun hA => absurd hA hnot)
  exact hnot (hbot (fun w => R.sat ρ w A) (hcomp A ρ hρ))

/-- Theorem `classical-rel-soundness` (`semantics.tex` L400): soundness of `Kt2` for
comprehensive classical relational models. -/
theorem kt2_sound_rel {A : Formula} (h : Kt2Provable A) :
    ∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A := by
  induction h with
  | ofIKt2 h =>
    intro R hcomp v
    exact (R.sat_toBirelModel_iff _ v _).mp
      (ikt2_sound_birel h R.toBirelModel (R.toBirelModel_isComprehensive hcomp) v)
  | @axDNE A₀ _ =>
    intro R hcomp v hnn
    exact rel_sat_dne R hcomp (fun _ => R.interp 0) (fun _ => R.interp_mem 0) v A₀ hnn
  | mp _ _ ih1 ih2 =>
    intro R hcomp v
    exact ih1 R hcomp v (ih2 R hcomp v)
  | @gen A₀ P hA hPA _ ih =>
    intro R hcomp v V hV
    let R' := R.updateInterp P V hV
    have hR'comp : R'.IsComprehensive := by
      have hBcomp := R.toBirelModel.updateInterp_isComprehensive
        (R.toBirelModel_isComprehensive hcomp) P V hV
      intro C ρ hρ
      have h1 := hBcomp C ρ hρ
      have heq : (fun w => (R.toBirelModel.updateInterp P V hV).sat ρ w C) =
          (fun w => R'.sat ρ w C) := by
        funext w; exact propext (R'.sat_toBirelModel_iff ρ w C)
      change (fun w => R'.sat ρ w C) ∈ R.predDom
      rw [← heq]
      exact h1
    have hv' := (R'.sat_toBirelModel_iff _ v _).mpr (ih R' hR'comp v)
    exact (R.sat_toBirelModel_iff (consEnv V (fun _ => R.interp 0)) v A₀).mp
      (birel_gen_step R.toBirelModel hA hPA V hV v hv')
  | necBox _ ih =>
    intro R hcomp v w _
    exact ih R hcomp w
  | necBBox _ ih =>
    intro R hcomp v u _
    exact ih R hcomp u

/-! ### Case-1 Counterexamples for `prop:IK-thm` Items 5 and 6 Literal Statements -/

/-- Witnessed diamond satisfaction `R.rel v w ∧ R.sat ρ w A → R.sat ρ v ◇A`. -/
theorem RelModel.sat_dia_of_exists {R : RelModel.{u}} {ρ : ℕ → R.World → Prop}
    {v w : R.World} {A : Formula} (hrel : R.rel v w) (hw : R.sat ρ w A) :
    R.sat ρ v A.dia := by
  rw [dia_eq]
  intro V _ hbox
  have hshift : R.sat (consEnv V ρ) w (A.shift 1 0) := by
    rw [← R.sat_toBirelModel_iff, ← insertEnvAt_zero]
    exact (R.toBirelModel.sat_shift 0 V ρ w A).mpr ((R.sat_toBirelModel_iff ρ w A).mpr hw)
  have hbbox := hbox w hrel hshift
  exact hbbox v hrel

/-- Witnessed backward diamond satisfaction `R.rel u v ∧ R.sat ρ u A → R.sat ρ v ◆A`. -/
theorem RelModel.sat_bdia_of_exists {R : RelModel.{u}} {ρ : ℕ → R.World → Prop}
    {u v : R.World} {A : Formula} (hrel : R.rel u v) (hu : R.sat ρ u A) :
    R.sat ρ v A.bdia := by
  rw [bdia_eq]
  intro V _ hbbox
  have hshift : R.sat (consEnv V ρ) u (A.shift 1 0) := by
    rw [← R.sat_toBirelModel_iff, ← insertEnvAt_zero]
    exact (R.toBirelModel.sat_shift 0 V ρ u A).mpr ((R.sat_toBirelModel_iff ρ u A).mpr hu)
  have hbox := hbbox u hrel hshift
  exact hbox v hrel

private def counterPropIK5Model : RelModel.{0} where
  World := Bool
  rel a _ := a = false
  predDom := Set.univ
  interp P b := P = 0 ∧ b = true
  interp_mem _ := trivial

private def counterPropIK6Model : RelModel.{0} where
  World := Bool
  rel _ b := b = false
  predDom := Set.univ
  interp P b := P = 0 ∧ b = true
  interp_mem _ := trivial

/-- Counterexample refuting the literal statement of `prop:IK-thm` item 5 (`SOIKt.tex:383`):
`◇(P₀ → P₁) → (◇P₀ → □P₁)` is unprovable even in `Kt2`. -/
theorem not_kt2_prop_IK_thm_5_literal :
    ¬ Kt2Provable (((Formula.prop 0).imp (.prop 1)).dia.imp
      ((Formula.prop 0).dia.imp (Formula.prop 1).box)) := by
  intro hprov
  have hval := kt2_sound_rel hprov counterPropIK5Model (fun _ _ _ => trivial) false
  have hdiaImp : counterPropIK5Model.sat (fun _ => counterPropIK5Model.interp 0) false
      ((Formula.prop 0).imp (.prop 1)).dia :=
    RelModel.sat_dia_of_exists (R := counterPropIK5Model) (w := false) rfl
      (fun h0 => Bool.noConfusion h0.2)
  have hdia0 : counterPropIK5Model.sat (fun _ => counterPropIK5Model.interp 0) false
      (Formula.prop 0).dia :=
    RelModel.sat_dia_of_exists (R := counterPropIK5Model) (w := true) rfl ⟨rfl, rfl⟩
  have hbox1 := (hval hdiaImp hdia0) false rfl
  exact Nat.one_ne_zero hbox1.1

/-- Counterexample refuting the literal statement of `prop:IK-thm` item 5 in `IKt2`. -/
theorem not_ikt2_prop_IK_thm_5_literal :
    ¬ IKt2Provable (((Formula.prop 0).imp (.prop 1)).dia.imp
      ((Formula.prop 0).dia.imp (Formula.prop 1).box)) :=
  fun h => not_kt2_prop_IK_thm_5_literal (ikt2_to_kt2 h)

/-- Counterexample refuting the literal statement of `prop:IK-thm` item 6 (`SOIKt.tex:384`):
`◆(P₀ → P₁) → (◆P₀ → ■P₁)` is unprovable even in `Kt2`. -/
theorem not_kt2_prop_IK_thm_6_literal :
    ¬ Kt2Provable (((Formula.prop 0).imp (.prop 1)).bdia.imp
      ((Formula.prop 0).bdia.imp (Formula.prop 1).bbox)) := by
  intro hprov
  have hval := kt2_sound_rel hprov counterPropIK6Model (fun _ _ _ => trivial) false
  have hbdiaImp : counterPropIK6Model.sat (fun _ => counterPropIK6Model.interp 0) false
      ((Formula.prop 0).imp (.prop 1)).bdia :=
    RelModel.sat_bdia_of_exists (R := counterPropIK6Model) (u := false) rfl
      (fun h0 => Bool.noConfusion h0.2)
  have hbdia0 : counterPropIK6Model.sat (fun _ => counterPropIK6Model.interp 0) false
      (Formula.prop 0).bdia :=
    RelModel.sat_bdia_of_exists (R := counterPropIK6Model) (u := true) rfl ⟨rfl, rfl⟩
  have hbbox1 := (hval hbdiaImp hbdia0) false rfl
  exact Nat.one_ne_zero hbbox1.1

/-- Counterexample refuting the literal statement of `prop:IK-thm` item 6 in `IKt2`. -/
theorem not_ikt2_prop_IK_thm_6_literal :
    ¬ IKt2Provable (((Formula.prop 0).imp (.prop 1)).bdia.imp
      ((Formula.prop 0).bdia.imp (Formula.prop 1).bbox)) :=
  fun h => not_kt2_prop_IK_thm_6_literal (ikt2_to_kt2 h)

/-! ### Case-1 Counterexample for `dfn:birel-structures` `□` Clause (`semantics.tex:39`) -/

/-- Literal birelational forcing using `S.rel v w'` instead of `S.rel v' w'` in the `□` clause
(`semantics.tex:39`, `dfn:birel-structures`). -/
@[expose] def BirelStruct.satLiteral (S : BirelStruct.{u}) (I : ℕ → S.World → Prop)
    (ρ : ℕ → S.World → Prop) (v : S.World) : Formula → Prop
  | .prop P => I P v
  | .bvar i => ρ i v
  | .imp A C => ∀ v', S.le v v' → S.satLiteral I ρ v' A → S.satLiteral I ρ v' C
  | .box A => ∀ v' w', S.le v v' → S.rel v w' → S.satLiteral I ρ w' A
  | .bbox A => ∀ u' v', S.le v v' → S.rel u' v' → S.satLiteral I ρ u' A
  | .all A => ∀ v', S.le v v' → ∀ V ∈ S.predDom, S.satLiteral I (consEnv V ρ) v' A

private abbrev counterBirelBoxModel : BirelModel.{0} where
  World := Fin 3
  le a b := a = b ∨ (a = 0 ∧ b = 1)
  le_refl _ := Or.inl rfl
  le_trans h1 h2 := by
    rcases h1 with rfl | ⟨rfl, rfl⟩
    · exact h2
    · rcases h2 with rfl | ⟨h0, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h0
  le_antisymm h1 h2 := by
    rcases h1 with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases h2 with h | ⟨h1, _⟩
      · exact h.symm
      · cases h1
  rel a b := a = 1 ∧ b = 2
  bisim_fwd {v w w'} hr hle := by
    rcases hr with ⟨rfl, rfl⟩
    rcases hle with rfl | ⟨h2, _⟩
    · exact ⟨1, Or.inl rfl, rfl, rfl⟩
    · cases h2
  bisim_bwd {v v' w} hle hr := by
    rcases hr with ⟨rfl, rfl⟩
    rcases hle with rfl | ⟨h1, _⟩
    · exact ⟨2, Or.inl rfl, rfl, rfl⟩
    · cases h1
  predDom := {V : Fin 3 → Prop | ∀ v v', (v = v' ∨ (v = 0 ∧ v' = 1)) → V v → V v'}
  predDom_upward {_} hV {_ _} hle hv := hV _ _ hle hv
  interp P w := P = 1 ∧ w = 1
  interp_mem _ {v v'} hle h := by
    rcases h with ⟨rfl, rfl⟩
    rcases hle with rfl | ⟨h1, _⟩
    · exact ⟨rfl, rfl⟩
    · cases h1

private theorem counterBirelBoxModel_isComprehensive : counterBirelBoxModel.IsComprehensive :=
  fun _ _ hρ _ _ hle hsat => counterBirelBoxModel.sat_mono hρ hle hsat

/-- Counterexample refuting the literal `v R_B w'` clause in `dfn:birel-structures`
(`semantics.tex:39`): on the comprehensive birelational model `counterBirelBoxModel`,
`BirelStruct.satLiteral` violates both persistence (`monotonicity`, `semantics.tex:86-90`) and
`IKt2` soundness (`prop:brelsoundness`, `semantics.tex:109-113`) for `□P₀ → (P₁ → □P₀)`. -/
theorem not_birel_satLiteral_mono_and_sound :
    ∃ (B : BirelModel.{0}) (v v' : B.World) (A K : Formula),
      B.IsComprehensive ∧ B.le v v' ∧
      B.toBirelStruct.satLiteral B.interp (fun _ => B.interp 0) v A ∧
      ¬ B.toBirelStruct.satLiteral B.interp (fun _ => B.interp 0) v' A ∧
      IKt2Provable K ∧
      ¬ ∀ w : B.World, B.toBirelStruct.satLiteral B.interp (fun _ => B.interp 0) w K := by
  refine ⟨counterBirelBoxModel, (0 : Fin 3), (1 : Fin 3), (Formula.prop 0).box,
    (Formula.prop 0).box.imp ((Formula.prop 1).imp (.box (.prop 0))),
    counterBirelBoxModel_isComprehensive, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ hr
    cases hr.1
  · intro h
    have h2 := h 1 2 (Or.inl rfl) ⟨rfl, rfl⟩
    cases h2.1
  · exact .axK (Formula.isClosed_box trivial) trivial
  · intro hval
    have h0 : counterBirelBoxModel.toBirelStruct.satLiteral counterBirelBoxModel.interp
        (fun _ => counterBirelBoxModel.interp 0) 0 (.box (.prop 0)) := fun _ _ _ hr => by
      cases hr.1
    have h1 := hval 0 0 (Or.inl rfl) h0 1 (Or.inr ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    have h2 := h1 1 2 (Or.inl rfl) ⟨rfl, rfl⟩
    cases h2.1

end

end Papers.arxiv_2602_06253
