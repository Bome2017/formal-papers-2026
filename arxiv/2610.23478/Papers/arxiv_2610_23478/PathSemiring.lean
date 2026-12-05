module

public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import Papers.arxiv_2610_23478.MirrorWord

import Papers.arxiv_2610_23478.LocalQuotients
import Papers.arxiv_2610_23478.SyntacticQuotients

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Directed-Path Semirings `T_k`, `T_∞`, Cycle Semirings `C_m`, and Nonfinite Basability

Formalizes Sections 6.1–6.2 of `arXiv:2610.23478`:
1. Graph semirings (`T(G)`, `T_k`, `T_∞`, `C_m`) and `lem:path-flat` (`U = ⋁_{k ≥ 2} V(T_k)`).
2. Embedding `T(G) ∈ W_2` (`lem:path-embedding`) for finite loopless functional digraphs.
3. Nonfinite basability of `U` (`lem:path-NFB`) via `cycleId m` and cycle-cutting into `T_∞`.
4. Separation `¬ (varietyU ⊆ V_n)` (`prop:path-separation`) via `pathSepEq`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Directed-Graph Semirings `T(G)`, `T_k`, `T_∞`, and `C_m` -/

section DirGraphSemiringDef

/-- Underlying element tags of a directed-graph semiring `T(G)` indexed by vertex type `ι`. -/
inductive DirGraphEl (ι : Type*) : Type _
  | infty : DirGraphEl ι
  | omega : DirGraphEl ι
  | e : DirGraphEl ι
  | u (i : ι) : DirGraphEl ι
  | p (i : ι) : DirGraphEl ι
  | q (i : ι) : DirGraphEl ι
  deriving DecidableEq

/-- Explicit equivalence between `DirGraphEl ι` and a six-fold disjoint sum. -/
def DirGraphEl.equivSum (ι : Type*) : DirGraphEl ι ≃ Unit ⊕ Unit ⊕ Unit ⊕ ι ⊕ ι ⊕ ι where
  toFun
    | .infty => .inl () | .omega => .inr (.inl ()) | .e => .inr (.inr (.inl ()))
    | .u i => .inr (.inr (.inr (.inl i))) | .p i => .inr (.inr (.inr (.inr (.inl i))))
    | .q i => .inr (.inr (.inr (.inr (.inr i))))
  invFun
    | .inl () => .infty | .inr (.inl ()) => .omega | .inr (.inr (.inl ())) => .e
    | .inr (.inr (.inr (.inl i))) => .u i | .inr (.inr (.inr (.inr (.inl i)))) => .p i
    | .inr (.inr (.inr (.inr (.inr i)))) => .q i
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | _ | _ | i | i | i <;> rfl

instance instFintypeDirGraphEl (ι : Type*) [Fintype ι] : Fintype (DirGraphEl ι) :=
  Fintype.ofEquiv _ (DirGraphEl.equivSum ι).symm

/-- Directed-graph semiring `T(G)` over vertex type `ι` with edge predicate `edge`. -/
@[ext]
structure DirGraphSemiring {ι : Type*} (edge : ι → ι → Prop) : Type _ where
  /-- Underlying tagged element in `DirGraphEl ι`. -/
  val : DirGraphEl ι
  deriving DecidableEq

namespace DirGraphSemiring

/-- Equivalence between `DirGraphSemiring edge` and `DirGraphEl ι`. -/
def equivEl {ι : Type*} (edge : ι → ι → Prop) : DirGraphSemiring edge ≃ DirGraphEl ι :=
  ⟨DirGraphSemiring.val, DirGraphSemiring.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype {ι : Type*} [Fintype ι] (edge : ι → ι → Prop) :
    Fintype (DirGraphSemiring edge) := Fintype.ofEquiv _ (equivEl edge).symm

theorem card_eq {ι : Type*} [Fintype ι] (edge : ι → ι → Prop) :
    Fintype.card (DirGraphSemiring edge) = 3 * Fintype.card ι + 3 := by
  rw [Fintype.card_congr (equivEl edge), Fintype.card_congr (DirGraphEl.equivSum ι)]
  simp only [Fintype.card_sum, Fintype.card_unit]; omega

section
variable {ι : Type*} {edge : ι → ι → Prop}

/-- Absorbing element `∞` in `DirGraphSemiring edge`. -/
def infty : DirGraphSemiring edge := ⟨.infty⟩
/-- Triple-product element `ω` in `DirGraphSemiring edge`. -/
def omega : DirGraphSemiring edge := ⟨.omega⟩
/-- Central element `e` in `DirGraphSemiring edge`. -/
def e : DirGraphSemiring edge := ⟨.e⟩
/-- Vertex element `u_i` in `DirGraphSemiring edge`. -/
def u (i : ι) : DirGraphSemiring edge := ⟨.u i⟩
/-- Left product `p_i = u_i * e` in `DirGraphSemiring edge`. -/
def p (i : ι) : DirGraphSemiring edge := ⟨.p i⟩
/-- Right product `q_i = e * u_i` in `DirGraphSemiring edge`. -/
def q (i : ι) : DirGraphSemiring edge := ⟨.q i⟩

@[simp] theorem val_infty : (infty : DirGraphSemiring edge).val = .infty := rfl
@[simp] theorem val_omega : (omega : DirGraphSemiring edge).val = .omega := rfl
@[simp] theorem val_e : (e : DirGraphSemiring edge).val = .e := rfl
@[simp] theorem val_u (i : ι) : (u i : DirGraphSemiring edge).val = .u i := rfl
@[simp] theorem val_p (i : ι) : (p i : DirGraphSemiring edge).val = .p i := rfl
@[simp] theorem val_q (i : ι) : (q i : DirGraphSemiring edge).val = .q i := rfl

@[simp] theorem u_inj {i j : ι} : (u i : DirGraphSemiring edge) = u j ↔ i = j :=
  ⟨fun h ↦ by cases h; rfl, congrArg u⟩
@[simp] theorem p_inj {i j : ι} : (p i : DirGraphSemiring edge) = p j ↔ i = j :=
  ⟨fun h ↦ by cases h; rfl, congrArg p⟩
@[simp] theorem q_inj {i j : ι} : (q i : DirGraphSemiring edge) = q j ↔ i = j :=
  ⟨fun h ↦ by cases h; rfl, congrArg q⟩

end

instance instNontrivial {ι : Type*} (edge : ι → ι → Prop) :
    Nontrivial (DirGraphSemiring edge) := ⟨⟨infty, omega, fun h ↦ by cases h⟩⟩

/-- Multiplication table on `DirGraphEl ι` induced by `edge`. -/
noncomputable def mulEl {ι : Type*} (edge : ι → ι → Prop) :
    DirGraphEl ι → DirGraphEl ι → DirGraphEl ι
  | .u i, .e => .p i | .e, .u i => .q i
  | .p i, .u j => by classical exact if edge i j then .omega else .infty
  | .u i, .q j => by classical exact if edge i j then .omega else .infty
  | _, _ => .infty

/-- Triple product table on `DirGraphEl ι` induced by `edge`. -/
noncomputable def mulThreeEl {ι : Type*} (edge : ι → ι → Prop) :
    DirGraphEl ι → DirGraphEl ι → DirGraphEl ι → DirGraphEl ι
  | .u i, .e, .u j => by classical exact if edge i j then .omega else .infty
  | _, _, _ => .infty

theorem mulEl_infty_left {ι : Type*} (edge : ι → ι → Prop) (z : DirGraphEl ι) :
    mulEl edge .infty z = .infty := by cases z <;> rfl

theorem mulEl_infty_right {ι : Type*} (edge : ι → ι → Prop) (x : DirGraphEl ι) :
    mulEl edge x .infty = .infty := by cases x <;> rfl

theorem mulEl_mulEl_left_eq {ι : Type*} (edge : ι → ι → Prop) (x y z : DirGraphEl ι) :
    mulEl edge (mulEl edge x y) z = mulThreeEl edge x y z := by
  classical
  cases x <;> cases y <;> dsimp only [mulEl, mulThreeEl]
  all_goals first | (cases z <;> rfl) | (split_ifs <;> cases z <;> rfl)

theorem mulEl_mulEl_right_eq {ι : Type*} (edge : ι → ι → Prop) (x y z : DirGraphEl ι) :
    mulEl edge x (mulEl edge y z) = mulThreeEl edge x y z := by
  classical
  cases y <;> cases z <;> dsimp only [mulEl, mulThreeEl]
  all_goals first | (cases x <;> rfl) | (split_ifs <;> cases x <;> rfl)

instance instZero {ι : Type*} (edge : ι → ι → Prop) : Zero (DirGraphSemiring edge) := ⟨infty⟩

@[simp] theorem zero_eq {ι : Type*} (edge : ι → ι → Prop) :
    (0 : DirGraphSemiring edge) = infty := rfl

noncomputable instance instSemigroupWithZero {ι : Type*} (edge : ι → ι → Prop) :
    SemigroupWithZero (DirGraphSemiring edge) where
  zero := infty
  mul x y := ⟨mulEl edge x.val y.val⟩
  zero_mul x := congrArg DirGraphSemiring.mk (mulEl_infty_left edge x.val)
  mul_zero x := congrArg DirGraphSemiring.mk (mulEl_infty_right edge x.val)
  mul_assoc x y z := congrArg DirGraphSemiring.mk
    ((mulEl_mulEl_left_eq edge x.val y.val z.val).trans
      (mulEl_mulEl_right_eq edge x.val y.val z.val).symm)

section
variable {ι : Type*} {edge : ι → ι → Prop}

@[simp] theorem infty_mul (x : DirGraphSemiring edge) :
    (infty : DirGraphSemiring edge) * x = infty := by rcases x with ⟨x⟩; cases x <;> rfl
@[simp] theorem mul_infty (x : DirGraphSemiring edge) :
    x * (infty : DirGraphSemiring edge) = infty := by rcases x with ⟨x⟩; cases x <;> rfl
@[simp] theorem omega_mul (x : DirGraphSemiring edge) :
    (omega : DirGraphSemiring edge) * x = infty := by rcases x with ⟨x⟩; cases x <;> rfl
@[simp] theorem mul_omega (x : DirGraphSemiring edge) :
    x * (omega : DirGraphSemiring edge) = infty := by rcases x with ⟨x⟩; cases x <;> rfl
@[simp] theorem e_mul_e : (e : DirGraphSemiring edge) * e = infty := rfl
@[simp] theorem e_mul_p (i : ι) : (e : DirGraphSemiring edge) * p i = infty := rfl
@[simp] theorem e_mul_q (i : ι) : (e : DirGraphSemiring edge) * q i = infty := rfl
@[simp] theorem p_mul_e (i : ι) : (p i : DirGraphSemiring edge) * e = infty := rfl
@[simp] theorem p_mul_p (i j : ι) : (p i : DirGraphSemiring edge) * p j = infty := rfl
@[simp] theorem p_mul_q (i j : ι) : (p i : DirGraphSemiring edge) * q j = infty := rfl
@[simp] theorem q_mul_e (i : ι) : (q i : DirGraphSemiring edge) * e = infty := rfl
@[simp] theorem q_mul_u (i j : ι) : (q i : DirGraphSemiring edge) * u j = infty := rfl
@[simp] theorem q_mul_p (i j : ι) : (q i : DirGraphSemiring edge) * p j = infty := rfl
@[simp] theorem q_mul_q (i j : ι) : (q i : DirGraphSemiring edge) * q j = infty := rfl
@[simp] theorem u_mul_u (i j : ι) : (u i : DirGraphSemiring edge) * u j = infty := rfl
@[simp] theorem u_mul_p (i j : ι) : (u i : DirGraphSemiring edge) * p j = infty := rfl
@[simp] theorem u_mul_e (i : ι) : (u i : DirGraphSemiring edge) * e = p i := rfl
@[simp] theorem e_mul_u (i : ι) : (e : DirGraphSemiring edge) * u i = q i := rfl

theorem q_mul (i : ι) (x : DirGraphSemiring edge) :
    (q i : DirGraphSemiring edge) * x = infty := by rcases x with ⟨x⟩; cases x <;> rfl
theorem mul_p (x : DirGraphSemiring edge) (i : ι) :
    x * (p i : DirGraphSemiring edge) = infty := by rcases x with ⟨x⟩; cases x <;> rfl

theorem p_mul_u (i j : ι) : (p i : DirGraphSemiring edge) * u j =
    @ite _ (edge i j) (Classical.propDecidable _) omega infty := by
  classical
  change (⟨if edge i j then .omega else .infty⟩ : DirGraphSemiring edge) = _; split_ifs <;> rfl

theorem u_mul_q (i j : ι) : (u i : DirGraphSemiring edge) * q j =
    @ite _ (edge i j) (Classical.propDecidable _) omega infty := by
  classical
  change (⟨if edge i j then .omega else .infty⟩ : DirGraphSemiring edge) = _; split_ifs <;> rfl

theorem casesVal (x : DirGraphSemiring edge) :
    x = infty ∨ x = omega ∨ x = e ∨ (∃ i, x = u i) ∨ (∃ i, x = p i) ∨ (∃ i, x = q i) := by
  rcases x with ⟨_ | _ | _ | i | i | i⟩ <;> simp [infty, omega, e, u, p, q]

theorem e_mul_ne_omega (x : DirGraphSemiring edge) : (e : DirGraphSemiring edge) * x ≠ omega := by
  rcases x with ⟨x⟩; cases x <;> intro h <;> cases h

theorem mul_e_ne_omega (x : DirGraphSemiring edge) : x * (e : DirGraphSemiring edge) ≠ omega := by
  rcases x with ⟨x⟩; cases x <;> intro h <;> cases h

theorem mul_eq_omega_iff {x y : DirGraphSemiring edge} : x * y = omega ↔
    (∃ i j, edge i j ∧ x = p i ∧ y = u j) ∨ (∃ i j, edge i j ∧ x = u i ∧ y = q j) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩; cases x <;> cases y <;> try exact (by cases h)
    · rename_i i j; change u i * q j = omega at h; rw [u_mul_q] at h
      split_ifs at h with hed; exacts [Or.inr ⟨i, j, hed, rfl, rfl⟩, by cases h]
    · rename_i i j; change p i * u j = omega at h; rw [p_mul_u] at h
      split_ifs at h with hed; exacts [Or.inl ⟨i, j, hed, rfl, rfl⟩, by cases h]
  · rintro (⟨i, j, hed, rfl, rfl⟩ | ⟨i, j, hed, rfl, rfl⟩) <;>
      simp only [p_mul_u, u_mul_q, hed, ↓reduceIte]

theorem mul_ne_infty_iff {x y : DirGraphSemiring edge} : x * y ≠ infty ↔
    (∃ i, x = u i ∧ y = e) ∨ (∃ i, x = e ∧ y = u i) ∨
      (∃ i j, edge i j ∧ x = p i ∧ y = u j) ∨ (∃ i j, edge i j ∧ x = u i ∧ y = q j) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩; cases x <;> cases y <;> try exact (h rfl).elim
    · exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
    · exact Or.inl ⟨_, rfl, rfl⟩
    · rename_i i j; change u i * q j ≠ infty at h; rw [u_mul_q] at h
      split_ifs at h with hed
      exacts [Or.inr (Or.inr (Or.inr ⟨i, j, hed, rfl, rfl⟩)), (h rfl).elim]
    · rename_i i j; change p i * u j ≠ infty at h; rw [p_mul_u] at h
      split_ifs at h with hed
      exacts [Or.inr (Or.inr (Or.inl ⟨i, j, hed, rfl, rfl⟩)), (h rfl).elim]
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, hed, rfl, rfl⟩ | ⟨_, _, hed, rfl, rfl⟩) <;>
      intro h
    · rw [u_mul_e] at h; cases h
    · rw [e_mul_u] at h; cases h
    · rw [p_mul_u] at h; simp only [hed, ↓reduceIte] at h; cases h
    · rw [u_mul_q] at h; simp only [hed, ↓reduceIte] at h; cases h

theorem mul_three_eq (x y z : DirGraphSemiring edge) :
    x * y * z = @ite _ (∃ i j, x = u i ∧ y = e ∧ z = u j ∧ edge i j)
      (Classical.propDecidable _) omega infty := by
  classical
  have hL : x * y * z = ⟨mulThreeEl edge x.val y.val z.val⟩ :=
    congrArg DirGraphSemiring.mk (mulEl_mulEl_left_eq edge x.val y.val z.val)
  rw [hL]; split_ifs with h
  · rcases h with ⟨i, j, rfl, rfl, rfl, hij⟩
    dsimp only [u, e, mulThreeEl]; simp only [hij, ↓reduceIte]; rfl
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    cases x <;> cases y <;> cases z <;> dsimp only [mulThreeEl] <;> try rfl
    split_ifs with hij
    · exact absurd ⟨_, _, rfl, rfl, rfl, hij⟩ h
    · rfl

theorem mul_three_ne_infty_iff {x y z : DirGraphSemiring edge} :
    x * y * z ≠ infty ↔ ∃ i j, x = u i ∧ y = e ∧ z = u j ∧ edge i j := by
  classical
  rw [mul_three_eq]; split_ifs with h
  · exact iff_of_true (fun heq ↦ by cases heq) h
  · exact iff_of_false (fun heq ↦ heq rfl) h

theorem mul_three_eq_omega_of_edge {i j : ι} (hij : edge i j) :
    (u i : DirGraphSemiring edge) * e * u j = omega := by
  classical
  rw [mul_three_eq]
  exact ite_eq_left_iff.mpr fun h ↦ (h ⟨i, j, rfl, rfl, rfl, hij⟩).elim

theorem mul_self_eq_infty (x : DirGraphSemiring edge) : x * x = infty := by
  rcases x with ⟨x⟩; cases x <;> rfl

theorem mul_four_eq_infty (a b c d : DirGraphSemiring edge) : a * b * c * d = infty := by
  classical
  rw [mul_three_eq a b c]
  split_ifs <;> exact congrArg DirGraphSemiring.mk (by cases d.val <;> rfl)

end

theorem mul_left_cancel_of_ne_zero {ι : Type*} {edge : ι → ι → Prop}
    (hout : ∀ i j₁ j₂ : ι, edge i j₁ → edge i j₂ → j₁ = j₂)
    {a b c : DirGraphSemiring edge} (heq : a * b = a * c) (hne : a * b ≠ 0) : b = c := by
  classical
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  have heq' : mulEl edge a b = mulEl edge a c := congrArg val heq
  have hne' : mulEl edge a b ≠ .infty := fun h ↦ hne (congrArg DirGraphSemiring.mk h)
  cases a <;> cases b <;> dsimp only [mulEl] at hne'
  all_goals first
    | exact (hne' rfl).elim
    | (cases c <;> dsimp only [mulEl] at heq' <;> first
        | rfl | (solve | cases heq')
        | exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.u) (DirGraphEl.q.inj heq')
        | (solve | split_ifs at heq'))
    | (split_ifs at hne' with h1
       · cases c <;> dsimp only [mulEl] at heq' <;> simp only [h1, ↓reduceIte] at heq' <;>
           first
             | (solve | cases heq')
             | (split_ifs at heq' with h2; first
                  | exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.q) (hout _ _ _ h1 h2)
                  | exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.u) (hout _ _ _ h1 h2))
       · exact (hne' rfl).elim)

theorem mul_right_cancel_of_ne_zero {ι : Type*} {edge : ι → ι → Prop}
    (hin : ∀ i₁ i₂ j : ι, edge i₁ j → edge i₂ j → i₁ = i₂)
    {a b c : DirGraphSemiring edge} (heq : a * b = c * b) (hne : a * b ≠ 0) : a = c := by
  classical
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  have heq' : mulEl edge a b = mulEl edge c b := congrArg val heq
  have hne' : mulEl edge a b ≠ .infty := fun h ↦ hne (congrArg DirGraphSemiring.mk h)
  cases b <;> cases a <;> dsimp only [mulEl] at hne'
  all_goals first
    | exact (hne' rfl).elim
    | (cases c <;> dsimp only [mulEl] at heq' <;> first
        | rfl | (solve | cases heq')
        | exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.u) (DirGraphEl.p.inj heq')
        | (solve | split_ifs at heq'))
    | (split_ifs at hne' with h1
       · cases c <;> dsimp only [mulEl] at heq' <;> simp only [h1, ↓reduceIte] at heq' <;>
           first
             | (solve | cases heq')
             | (split_ifs at heq' with h2; first
                  | exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.p) (hin _ _ _ h1 h2)
                  | exact congrArg (DirGraphSemiring.mk ∘ DirGraphEl.u) (hin _ _ _ h1 h2))
       · exact (hne' rfl).elim)

/-- Functional out- and in-degree `≤ 1` edges equip `DirGraphSemiring edge` with an
`AddIdempSemiring` instance under flat addition. -/
@[instance_reducible]
noncomputable def addIdempSemiring {ι : Type*} [DecidableEq ι] {edge : ι → ι → Prop}
    (hout : ∀ i j₁ j₂ : ι, edge i j₁ → edge i j₂ → j₁ = j₂)
    (hin : ∀ i₁ i₂ j : ι, edge i₁ j → edge i₂ j → i₁ = i₂) :
    AddIdempSemiring (DirGraphSemiring edge) :=
  AddIdempSemiring.ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero hout) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero hin)

/-- Functional out- and in-degree `≤ 1` edges make `DirGraphSemiring edge` a flat ai-semiring. -/
theorem isFlatSemiring {ι : Type*} [DecidableEq ι] {edge : ι → ι → Prop}
    (hout : ∀ i j₁ j₂ : ι, edge i j₁ → edge i j₂ → j₁ = j₂)
    (hin : ∀ i₁ i₂ j : ι, edge i₁ j → edge i₂ j → i₁ = i₂) :
    @IsFlatSemiring (DirGraphSemiring edge) (addIdempSemiring hout hin) :=
  AddIdempSemiring.isFlatSemiring_ofZeroCancellative
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero hout) (fun _ _ _ ↦ mul_right_cancel_of_ne_zero hin)

theorem flatZero_eq {ι : Type*} [DecidableEq ι] {edge : ι → ι → Prop}
    (hout : ∀ i j₁ j₂ : ι, edge i j₁ → edge i j₂ → j₁ = j₂)
    (hin : ∀ i₁ i₂ j : ι, edge i₁ j → edge i₂ j → i₁ = i₂) :
    @AddIdempSemiring.flatZero (DirGraphSemiring edge) (addIdempSemiring hout hin)
      (isFlatSemiring hout hin) = infty :=
  AddIdempSemiring.flatZero_ofZeroCancellative _ _

/-- Functorial action on `DirGraphEl` along a vertex map. -/
def mapVertexEl {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) : DirGraphEl ι₁ → DirGraphEl ι₂
  | .infty => .infty | .omega => .omega | .e => .e
  | .u i => .u (f i) | .p i => .p (f i) | .q i => .q (f i)

theorem mapVertexEl_injective {ι₁ ι₂ : Type*} {f : ι₁ → ι₂}
    (hf : Function.Injective f) : Function.Injective (mapVertexEl f) := by
  intro x y hxy; cases x <;> cases y <;> dsimp only [mapVertexEl] at hxy
  all_goals first
    | rfl | cases hxy
    | exact congrArg DirGraphEl.u (hf (DirGraphEl.u.inj hxy))
    | exact congrArg DirGraphEl.p (hf (DirGraphEl.p.inj hxy))
    | exact congrArg DirGraphEl.q (hf (DirGraphEl.q.inj hxy))

/-- Functorial `addIdempSemiring`-embedding induced by an injective map preserving and reflecting
edges. -/
noncomputable def mapEmbedding {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {edge₁ : ι₁ → ι₁ → Prop} {edge₂ : ι₂ → ι₂ → Prop}
    (hout₁ : ∀ i j₁ j₂, edge₁ i j₁ → edge₁ i j₂ → j₁ = j₂)
    (hin₁ : ∀ i₁ i₂ j, edge₁ i₁ j → edge₁ i₂ j → i₁ = i₂)
    (hout₂ : ∀ i j₁ j₂, edge₂ i j₁ → edge₂ i j₂ → j₁ = j₂)
    (hin₂ : ∀ i₁ i₂ j, edge₂ i₁ j → edge₂ i₂ j → i₁ = i₂)
    (f : ι₁ → ι₂) (hf_inj : Function.Injective f)
    (hf_edge : ∀ i j, edge₁ i j ↔ edge₂ (f i) (f j)) :
    let _ := addIdempSemiring hout₁ hin₁
    let _ := addIdempSemiring hout₂ hin₂
    DirGraphSemiring edge₁ ↪[FirstOrder.Language.addIdempSemiring] DirGraphSemiring edge₂ := by
  let _ := addIdempSemiring hout₁ hin₁; let _ := addIdempSemiring hout₂ hin₂
  let _ := isFlatSemiring hout₁ hin₁; let _ := isFlatSemiring hout₂ hin₂
  let g : DirGraphSemiring edge₁ → DirGraphSemiring edge₂ := fun x ↦ ⟨mapVertexEl f x.val⟩
  have hginj : Function.Injective g := fun ⟨a⟩ ⟨b⟩ hab ↦
    congrArg DirGraphSemiring.mk (mapVertexEl_injective hf_inj (congrArg val hab))
  have hadd : ∀ a b : DirGraphSemiring edge₁, g (a + b) = g a + g b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [add_self, add_self]
    · rw [add_eq_flatZero_of_ne hab, flatZero_eq hout₁ hin₁,
        add_eq_flatZero_of_ne (hginj.ne hab), flatZero_eq hout₂ hin₂]
      dsimp only [g, val_infty, mapVertexEl]; rfl
  have hmul : ∀ a b : DirGraphSemiring edge₁, g (a * b) = g a * g b := fun ⟨a⟩ ⟨b⟩ ↦ by
    have h_ite : ∀ i j : ι₁,
        mapVertexEl f (@ite _ (edge₁ i j) (Classical.propDecidable _) .omega .infty) =
        @ite _ (edge₂ (f i) (f j)) (Classical.propDecidable _) .omega .infty := fun i j ↦ by
      by_cases h1 : edge₁ i j
      · have h2 := (hf_edge i j).mp h1; simp only [h1, h2, ↓reduceIte]; rfl
      · have h2 := mt (hf_edge i j).mpr h1; simp only [h1, h2, ↓reduceIte]; rfl
    dsimp only [g]; apply congrArg DirGraphSemiring.mk
    cases a with
    | infty | omega | e | q _ => cases b <;> rfl
    | p i => cases b with | u j => exact h_ite i j | _ => rfl
    | u i => cases b with | e => rfl | q j => exact h_ite i j | _ => rfl
  exact ⟨⟨g, hginj⟩, fun fn xs ↦ by
    cases fn <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
    · exact hadd (xs 0) (xs 1)
    · exact hmul (xs 0) (xs 1), fun r _ ↦ r.elim⟩

end DirGraphSemiring

/-- Directed path edge relation on `Fin k`: `i + 1 = j`. -/
def pathEdgeFin (k : ℕ) (i j : Fin k) : Prop := i.1 + 1 = j.1
theorem pathEdgeFin_def (k : ℕ) (i j : Fin k) : pathEdgeFin k i j = (i.1 + 1 = j.1) := rfl
/-- Directed path edge relation on `ℕ`: `i + 1 = j`. -/
def pathEdgeInf (i j : ℕ) : Prop := i + 1 = j
/-- Directed cycle edge relation on `Fin m`: `(i + 1) % m = j`. -/
def cycleEdge (m : ℕ) (i j : Fin m) : Prop := (i.1 + 1) % m = j.1

theorem pathEdgeFin_out (k : ℕ) : ∀ i j₁ j₂ : Fin k, pathEdgeFin k i j₁ → pathEdgeFin k i j₂ →
    j₁ = j₂ := fun _ _ _ h₁ h₂ ↦ Fin.ext (h₁.symm.trans h₂)
theorem pathEdgeFin_in (k : ℕ) : ∀ i₁ i₂ j : Fin k, pathEdgeFin k i₁ j → pathEdgeFin k i₂ j →
    i₁ = i₂ := fun _ _ _ h₁ h₂ ↦ Fin.ext (by dsimp [pathEdgeFin] at h₁ h₂; omega)
theorem pathEdgeInf_out : ∀ i j₁ j₂ : ℕ, pathEdgeInf i j₁ → pathEdgeInf i j₂ → j₁ = j₂ :=
  fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂
theorem pathEdgeInf_in : ∀ i₁ i₂ j : ℕ, pathEdgeInf i₁ j → pathEdgeInf i₂ j → i₁ = i₂ :=
  fun _ _ _ h₁ h₂ ↦ by dsimp [pathEdgeInf] at h₁ h₂; omega
theorem cycleEdge_out (m : ℕ) : ∀ i j₁ j₂ : Fin m, cycleEdge m i j₁ → cycleEdge m i j₂ →
    j₁ = j₂ := fun _ _ _ h₁ h₂ ↦ Fin.ext (h₁.symm.trans h₂)
theorem cycleEdge_in (m : ℕ) : ∀ i₁ i₂ j : Fin m, cycleEdge m i₁ j → cycleEdge m i₂ j →
    i₁ = i₂ := fun i₁ i₂ j h₁ h₂ ↦ by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hadd : ((i₁.1 + 1) + (m - 1)) % m = ((i₂.1 + 1) + (m - 1)) % m := by
    rw [← Nat.mod_add_mod _ m (m - 1), h₁, ← h₂, Nat.mod_add_mod]
  rw [Nat.add_assoc, Nat.add_sub_cancel' hm, Nat.add_mod_right, Nat.add_assoc,
    Nat.add_sub_cancel' hm, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt,
    Nat.mod_eq_of_lt i₂.isLt] at hadd; exact Fin.ext hadd

/-- Finite directed-path semiring `T_k`. -/
abbrev PathSemiringFin (k : ℕ) : Type := DirGraphSemiring (pathEdgeFin k)
/-- Infinite directed-path semiring `T_∞`. -/
abbrev PathSemiringInf : Type := DirGraphSemiring pathEdgeInf
/-- Finite directed-cycle semiring `C_m`. -/
abbrev CycleSemiring (m : ℕ) : Type := DirGraphSemiring (cycleEdge m)

noncomputable instance instAddIdempSemiringPathSemiringFin (k : ℕ) :
    AddIdempSemiring (PathSemiringFin k) :=
  DirGraphSemiring.addIdempSemiring (pathEdgeFin_out k) (pathEdgeFin_in k)
noncomputable instance instIsFlatSemiringPathSemiringFin (k : ℕ) :
    IsFlatSemiring (PathSemiringFin k) :=
  DirGraphSemiring.isFlatSemiring (pathEdgeFin_out k) (pathEdgeFin_in k)
noncomputable instance instAddIdempSemiringPathSemiringInf : AddIdempSemiring PathSemiringInf :=
  DirGraphSemiring.addIdempSemiring pathEdgeInf_out pathEdgeInf_in
noncomputable instance instIsFlatSemiringPathSemiringInf : IsFlatSemiring PathSemiringInf :=
  DirGraphSemiring.isFlatSemiring pathEdgeInf_out pathEdgeInf_in
noncomputable instance instAddIdempSemiringCycleSemiring (m : ℕ) :
    AddIdempSemiring (CycleSemiring m) :=
  DirGraphSemiring.addIdempSemiring (cycleEdge_out m) (cycleEdge_in m)
noncomputable instance instIsFlatSemiringCycleSemiring (m : ℕ) :
    IsFlatSemiring (CycleSemiring m) :=
  DirGraphSemiring.isFlatSemiring (cycleEdge_out m) (cycleEdge_in m)

@[simp] theorem pathSemiringFin_flatZero_eq (k : ℕ) :
    flatZero (PathSemiringFin k) = DirGraphSemiring.infty :=
  DirGraphSemiring.flatZero_eq (pathEdgeFin_out k) (pathEdgeFin_in k)
@[simp] theorem pathSemiringInf_flatZero_eq :
    flatZero PathSemiringInf = DirGraphSemiring.infty :=
  DirGraphSemiring.flatZero_eq pathEdgeInf_out pathEdgeInf_in
@[simp] theorem cycleSemiring_flatZero_eq (m : ℕ) :
    flatZero (CycleSemiring m) = DirGraphSemiring.infty :=
  DirGraphSemiring.flatZero_eq (cycleEdge_out m) (cycleEdge_in m)

/-- The variety `U = V(T_∞)` generated by `PathSemiringInf`. -/
noncomputable def varietyU : Set (Bundled.{0} addIdempSemiring.Structure) :=
  AddIdempSemiring.variety PathSemiringInf
theorem varietyU_def : varietyU = AddIdempSemiring.variety PathSemiringInf := rfl
theorem isEquationalVariety_varietyU : IsEquationalVariety varietyU := isEquationalVariety_variety _

end DirGraphSemiringDef

/-! ### Lemma `lem:path-flat`: Flatness, Nilpotence, and `U = ⋁_{k ≥ 2} V(T_k)` -/

section PathFlat

theorem powSucc_one_dirGraphSemiring {ι : Type*} {edge : ι → ι → Prop}
    (x : DirGraphSemiring edge) : powSucc x 1 = DirGraphSemiring.infty :=
  DirGraphSemiring.mul_self_eq_infty x

theorem powSucc_two_dirGraphSemiring {ι : Type*} {edge : ι → ι → Prop}
    (x : DirGraphSemiring edge) : powSucc x 2 = DirGraphSemiring.infty := by
  change x * x * x = DirGraphSemiring.infty
  rw [DirGraphSemiring.mul_self_eq_infty, ← DirGraphSemiring.zero_eq, zero_mul]

/-- Left-hand side `x^2` of `x^2 ≈ x^3`. -/
def sqCubeLHS : addIdempSemiring.Term (Fin 1) := powSuccTerm (.var 0) 1
/-- Right-hand side `x^3` of `x^2 ≈ x^3`. -/
def sqCubeRHS : addIdempSemiring.Term (Fin 1) := powSuccTerm (.var 0) 2
/-- The identity `x^2 ≈ x^3` in `addIdempSemiring`. -/
def sqCubeEq : addIdempSemiring.FinEquation := ⟨1, sqCubeLHS, sqCubeRHS⟩

theorem pathSemiringFin_satisfies_sqCube (k : ℕ) :
    SatisfiesEquation (PathSemiringFin k) sqCubeEq.2.1 sqCubeEq.2.2 := by
  change SatisfiesEquation (PathSemiringFin k) sqCubeLHS sqCubeRHS; intro _
  simp only [sqCubeLHS, sqCubeRHS, realize_powSuccTerm, Term.realize_var,
    powSucc_one_dirGraphSemiring, powSucc_two_dirGraphSemiring]

theorem pathSemiringInf_satisfies_sqCube :
    SatisfiesEquation PathSemiringInf sqCubeEq.2.1 sqCubeEq.2.2 := by
  change SatisfiesEquation PathSemiringInf sqCubeLHS sqCubeRHS; intro _
  simp only [sqCubeLHS, sqCubeRHS, realize_powSuccTerm, Term.realize_var,
    powSucc_one_dirGraphSemiring, powSucc_two_dirGraphSemiring]

theorem dirGraphSemiring_isNilpotentOf_four {ι : Type*} [DecidableEq ι] {edge : ι → ι → Prop}
    (hout : ∀ i j₁ j₂, edge i j₁ → edge i j₂ → j₁ = j₂)
    (hin : ∀ i₁ i₂ j, edge i₁ j → edge i₂ j → i₁ = i₂) :
    @IsNilpotentOf (DirGraphSemiring edge) (DirGraphSemiring.addIdempSemiring hout hin)
      (DirGraphSemiring.isFlatSemiring hout hin) 4 := by
  let _ := DirGraphSemiring.addIdempSemiring hout hin
  let _ := DirGraphSemiring.isFlatSemiring hout hin
  refine ⟨by decide, fun l _ hlen ↦ ?_⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l₄⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> first | omega |
      (have hnil : l₄ = [] := List.length_eq_zero_iff.mp (by omega)
       subst hnil; change a * (b * (c * d)) = flatZero (DirGraphSemiring edge)
       rw [← mul_assoc, ← mul_assoc, DirGraphSemiring.mul_four_eq_infty,
         DirGraphSemiring.flatZero_eq hout hin])

theorem pathSemiringFin_isNilpotentOf_four (k : ℕ) : IsNilpotentOf (PathSemiringFin k) 4 :=
  dirGraphSemiring_isNilpotentOf_four (pathEdgeFin_out k) (pathEdgeFin_in k)
theorem pathSemiringInf_isNilpotentOf_four : IsNilpotentOf PathSemiringInf 4 :=
  dirGraphSemiring_isNilpotentOf_four pathEdgeInf_out pathEdgeInf_in

/-- Canonical embedding `T_k ↪ T_{k+1}`. -/
noncomputable def pathSemiringFinEmbeddingSucc (k : ℕ) :
    PathSemiringFin k ↪[addIdempSemiring] PathSemiringFin (k + 1) :=
  DirGraphSemiring.mapEmbedding (pathEdgeFin_out k) (pathEdgeFin_in k) (pathEdgeFin_out (k + 1))
    (pathEdgeFin_in (k + 1)) Fin.castSucc (Fin.castSucc_injective k) (fun _ _ ↦ Iff.rfl)

/-- Canonical embedding `T_k ↪ T_∞`. -/
noncomputable def pathSemiringFinEmbedding (k : ℕ) :
    PathSemiringFin k ↪[addIdempSemiring] PathSemiringInf :=
  DirGraphSemiring.mapEmbedding (pathEdgeFin_out k) (pathEdgeFin_in k)
    pathEdgeInf_out pathEdgeInf_in Fin.val Fin.val_injective (fun _ _ ↦ Iff.rfl)

theorem pathSemiringFin_mem_varietyU (k : ℕ) : bundled (PathSemiringFin k) ∈ varietyU :=
  (isEquationalVariety_iff_closed.mp isEquationalVariety_varietyU).2.1
    ⟨bundled PathSemiringInf, bundled_mem_variety PathSemiringInf, ⟨pathSemiringFinEmbedding k⟩⟩

theorem pathSemiringFin_variety_subset_varietyU (k : ℕ) :
    AddIdempSemiring.variety (PathSemiringFin k) ⊆ varietyU :=
  variety_subset_of_mem isEquationalVariety_varietyU (pathSemiringFin_mem_varietyU k)

private def dirGraphInfIndex : DirGraphEl ℕ → ℕ | .u i | .p i | .q i => i | _ => 0

/-- **Lemma `lem:path-flat`**: `U = ⋁_{k ≥ 2} V(T_k)`. -/
theorem varietyU_eq_iSup_pathSemiringFin :
    varietyU = varietyiSup (fun k : ℕ ↦ AddIdempSemiring.variety (PathSemiringFin (k + 2))) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine variety_subset_of_mem (isEquationalVariety_varietyiSup _) ?_
    rw [mem_varietyiSup_iff]; rintro ⟨n, t₁, t₂⟩ hsat; rw [satisfiesEquation_bundled_iff]; intro v
    let idxOf : Fin n → ℕ := fun i ↦ dirGraphInfIndex (v i).val
    let k : ℕ := Finset.univ.sup idxOf + 2
    have hlt : ∀ i : Fin n, idxOf i < k := fun i ↦
      Nat.lt_of_le_of_lt (Finset.le_sup (f := idxOf) (Finset.mem_univ i)) (by omega)
    let liftEl : (x : DirGraphEl ℕ) → dirGraphInfIndex x < k → DirGraphEl (Fin k)
      | .infty, _ => .infty | .omega, _ => .omega | .e, _ => .e
      | .u idx, h => .u ⟨idx, h⟩ | .p idx, h => .p ⟨idx, h⟩ | .q idx, h => .q ⟨idx, h⟩
    let v' : Fin n → PathSemiringFin k := fun i ↦ ⟨liftEl (v i).val (hlt i)⟩
    have hlift : ∀ (x : DirGraphEl ℕ) (h : dirGraphInfIndex x < k),
        (pathSemiringFinEmbedding k ⟨liftEl x h⟩).val = x := fun x _ ↦ by cases x <;> rfl
    have hv : pathSemiringFinEmbedding k ∘ v' = v := funext fun i ↦ DirGraphSemiring.ext (hlift _ _)
    have heq_k : t₁.realize v' = t₂.realize v' := satisfiesEquation_bundled_iff.mp
      (hsat (Finset.univ.sup idxOf) (bundled (PathSemiringFin k)) (bundled_mem_variety _)) v'
    rw [← hv, HomClass.realize_term, HomClass.realize_term, heq_k]
  · rw [varietyiSup_subset_iff isEquationalVariety_varietyU]
    exact fun k ↦ pathSemiringFin_variety_subset_varietyU (k + 2)

end PathFlat

/-! ### Proposition `lem:path-embedding`: `T(G) ∈ W_2` and `U ⊆ W_n` (`n ≥ 2`) -/

section PathEmbedding

private lemma hatWord2_abb_def : hatWord2 [0, 1, 1] (by simp) (by decide) = word2a * word2bb := by
  change _ = hatWord2 [0] (by simp) (by decide) * hatWord2 [1, 1] (by simp) (by decide)
  rw [hatWord2_mul_eq]; simp only [List.cons_append, List.nil_append,
    show ([0, 1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]

private lemma hatWord2_bba_def : hatWord2 [1, 1, 0] (by simp) (by decide) = word2bb * word2a := by
  change _ = hatWord2 [1, 1] (by simp) (by decide) * hatWord2 [0] (by simp) (by decide)
  rw [hatWord2_mul_eq]; simp only [List.cons_append, List.nil_append,
    show ([1, 1, 0] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]

private lemma hatWord2_a_b_b :
    word2a * word2b * word2b = hatWord2 [0, 1, 1] (by simp) (by decide) := by
  change hatWord2 [0] (by simp) (by decide) * hatWord2 [1] (by simp) (by decide) *
    hatWord2 [1] (by simp) (by decide) = _
  rw [hatWord2_mul_eq]; simp only [List.cons_append, List.nil_append,
    show ([0, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte, hatWord2_mul_eq,
    show ([0, 1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide]

private lemma hatWord2_b_b_a :
    word2b * word2b * word2a = hatWord2 [1, 1, 0] (by simp) (by decide) := by
  change hatWord2 [1] (by simp) (by decide) * hatWord2 [1] (by simp) (by decide) *
    hatWord2 [0] (by simp) (by decide) = _
  rw [hatWord2_mul_eq]; simp only [List.cons_append, List.nil_append,
    show ([1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte, hatWord2_mul_eq,
    show ([1, 1, 0] : List ℕ) <:+: [0, 1, 1, 0] by decide]

private lemma realize_pi_apply {α I S : Type*} [AddIdempSemiring S]
    (v : α → I → S) (t : addIdempSemiring.Term α) (c : I) :
    t.realize v c = t.realize (fun x ↦ v x c) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ => simp only [realize_addTerm, Pi.add_apply, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [realize_mulTerm, Pi.mul_apply, ih₁, ih₂]

private lemma hatMirrorWord2_summand_eq_of_finsetSum_eq {α : Type*}
    {s : Finset α} (hs : s.Nonempty) (f : α → HatMirrorWordSemiring 2)
    {l : List ℕ} {hne : l ≠ []} {hsub : l <:+: [0, 1, 1, 0]}
    (hsum : finsetSum s hs f = hatWord2 l hne hsub)
    (hne_f : ∀ x ∈ s, f x ≠ ZeroAdjunction.zero) :
    ∀ x ∈ s, f x = hatWord2 l hne hsub := fun x hx ↦ by
  have hle : natLE (f x) (hatWord2 l hne hsub) := by rw [← hsum]; exact natLE_finsetSum hs f hx
  exact (hatMirrorWord_natLE_hatWord_iff.mp hle).resolve_left (hne_f x hx)

private def commonWordMap {ι : Type*} : Option ι → List ℕ | none => [1, 1] | some _ => [0]

private lemma length_le_flatMap_commonWordMap {ι : Type*} (xs : List (Option ι)) :
    xs.length ≤ (xs.flatMap commonWordMap).length := by
  induction xs with
  | nil => simp
  | cons a t ih => cases a <;> simp [commonWordMap] at ih ⊢ <;> omega

private lemma length_add_one_le_of_none_mem {ι : Type*} {xs : List (Option ι)}
    (h : none ∈ xs) : xs.length + 1 ≤ (xs.flatMap commonWordMap).length := by
  induction xs with
  | nil => cases h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · have := length_le_flatMap_commonWordMap t; simp [commonWordMap] at this ⊢; omega
    · have := ih ht; cases a <;> simp [commonWordMap] at this ⊢ <;> omega

private lemma one_notMem_flatMap_of_none_notMem {ι : Type*} {xs : List (Option ι)}
    (h : none ∉ xs) : 1 ∉ xs.flatMap commonWordMap := fun h1 ↦ by
  rcases List.mem_flatMap.mp h1 with ⟨x, hx, h1x⟩
  cases x with | none => exact h hx | some _ => simp [commonWordMap] at h1x

private lemma commonWordMap_le_three {ι : Type*} {w : FreeSemigroup (Option ι)}
    {target : List ℕ} (ht : target.length ≤ 3 ∨ (target.length = 4 ∧ 1 ∈ target))
    (heq : w.toList.flatMap commonWordMap = target) : w.toList.length ≤ 3 := by
  rcases ht with h | ⟨_, h2⟩
  · exact (length_le_flatMap_commonWordMap _).trans (by rw [heq]; exact h)
  · have hnone : none ∈ w.toList := by
      by_contra hno; exact one_notMem_flatMap_of_none_notMem hno (heq.symm ▸ h2)
    have := length_add_one_le_of_none_mem hnone; rw [heq] at this; omega

private lemma commonWordMap_eq_inv {ι : Type*} {w : FreeSemigroup (Option ι)}
    {t : List ℕ} (ht : t.length ≤ 3 ∨ t = [0, 1, 1, 0])
    (h : w.toList.flatMap commonWordMap = t) :
    (t = [0] → ∃ i, w.toList = [some i]) ∧ (t = [1, 1] → w.toList = [none]) ∧
    (t = [0, 1, 1] → ∃ i, w.toList = [some i, none]) ∧
    (t = [1, 1, 0] → ∃ i, w.toList = [none, some i]) ∧
    (t = [0, 1, 1, 0] → ∃ i j, w.toList = [some i, none, some j]) := by
  have hw3 : w.toList.length ≤ 3 :=
    commonWordMap_le_three (ht.imp id fun h4 ↦ ⟨by simp [h4], by simp [h4]⟩) h
  rcases hl : w.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, l₃⟩⟩⟩
  · exact (w.toList_ne_nil hl).elim
  · cases a <;> (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> simp [hl, commonWordMap, h0] at h ⊢)
  · cases a <;> cases b <;>
      (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> simp [hl, commonWordMap, h0] at h ⊢)
  · have hnil : l₃ = [] := List.length_eq_zero_iff.mp
      (by rw [hl] at hw3; simp only [List.length_cons] at hw3; omega)
    subst hnil; cases a <;> cases b <;> cases c <;>
      (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> simp [hl, commonWordMap, h0] at h ⊢)

private noncomputable def targetOfList {ι : Type*} (edge : ι → ι → Prop) :
    List (Option ι) → DirGraphSemiring edge
  | [some i] => .u i | [none] => .e | [some i, none] => .p i | [none, some i] => .q i
  | [some i, none, some j] => @ite _ (edge i j) (Classical.propDecidable _) .omega .infty
  | _ => .infty

private lemma lift_target_eq_targetOfList {ι : Type*} {edge : ι → ι → Prop}
    (w : FreeSemigroup (Option ι)) :
    let target : Option ι → DirGraphSemiring edge | none => .e | some i => .u i
    FreeSemigroup.lift target w = targetOfList edge w.toList := by
  intro target
  classical
  rcases hl : w.toList with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, t⟩⟩⟩⟩
  · exact (w.toList_ne_nil hl).elim
  · rw [show w = FreeSemigroup.of x₁ from FreeSemigroup.toList_injective (by simp [hl]),
      FreeSemigroup.lift_of]; cases x₁ <;> rfl
  · rw [show w = FreeSemigroup.of x₁ * FreeSemigroup.of x₂ from
        FreeSemigroup.toList_injective (by simp [hl]),
      map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; cases x₁ <;> cases x₂ <;> rfl
  · rw [show w = FreeSemigroup.of x₁ * FreeSemigroup.of x₂ * FreeSemigroup.of x₃ from
        FreeSemigroup.toList_injective (by simp [hl]),
      map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    cases x₁ <;> cases x₂ <;> cases x₃ <;> dsimp only [target, targetOfList] <;>
      first | rw [DirGraphSemiring.u_mul_e, DirGraphSemiring.p_mul_u] | simp
  · rw [show w = FreeSemigroup.of x₁ * FreeSemigroup.of x₂ * FreeSemigroup.of x₃ *
        FreeSemigroup.ofList (x₄ :: t) (by simp) from
        FreeSemigroup.toList_injective (by simp [hl]),
      map_mul, map_mul, map_mul, DirGraphSemiring.mul_four_eq_infty]
    cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl

private lemma targetOfList_ne_infty {ι : Type*} {edge : ι → ι → Prop}
    {l : List (Option ι)} (hl : targetOfList edge l ≠ .infty) :
    (∃ i, l = [some i]) ∨ l = [none] ∨ (∃ i, l = [some i, none]) ∨
      (∃ i, l = [none, some i]) ∨ (∃ i j, l = [some i, none, some j] ∧ edge i j) := by
  classical
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact (hl rfl).elim
  · cases a with | none => exact Or.inr (Or.inl rfl) | some i => exact Or.inl ⟨i, rfl⟩
  · cases a <;> cases b <;> first | exact (hl rfl).elim |
      exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)) | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  · cases a <;> cases b <;> cases c <;> first | exact (hl rfl).elim |
      (rename_i i j; dsimp only [targetOfList] at hl; split_ifs at hl with hij
       exacts [Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, hij⟩))), (hl rfl).elim])
  · cases a <;> cases b <;> cases c <;> exact (hl rfl).elim

private lemma targetOfList_eq_cases {ι : Type*} {edge : ι → ι → Prop}
    {l : List (Option ι)} (hl : targetOfList edge l ≠ .infty) :
    (∀ i, targetOfList edge l = .u i → l = [some i]) ∧ (targetOfList edge l = .e → l = [none]) ∧
    (∀ i, targetOfList edge l = .p i → l = [some i, none]) ∧
    (∀ i, targetOfList edge l = .q i → l = [none, some i]) ∧
    (targetOfList edge l = .omega → ∃ i j, l = [some i, none, some j] ∧ edge i j) := by
  rcases targetOfList_ne_infty hl with
    ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨a, b, rfl, hed⟩ <;>
  refine ⟨fun _ h ↦ ?_, fun h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_, fun h ↦ ?_⟩
  all_goals dsimp only [targetOfList] at h
  all_goals first | (cases h; done) | (cases h; rfl) |
    (simp only [hed, ↓reduceIte] at h; first | (cases h; done) | (cases h; exact ⟨a, b, rfl, hed⟩))

/-- **Proposition `lem:path-embedding` (general finite loopless functional digraph)**:
if `edge` on a finite type `ι` has no loops, out-degree `≤ 1`, in-degree `≤ 1`, and at least
one edge, then `DirGraphSemiring edge ∈ W_2`. -/
theorem dirGraphSemiring_mem_varietyW_two {ι : Type} [Finite ι] [DecidableEq ι]
    (edge : ι → ι → Prop) (hirrefl : ∀ i, ¬ edge i i)
    (hout : ∀ i j₁ j₂, edge i j₁ → edge i j₂ → j₁ = j₂)
    (hin : ∀ i₁ i₂ j, edge i₁ j → edge i₂ j → i₁ = i₂) (hedge : ∃ i j, edge i j) :
    @AddIdempSemiring.bundled (DirGraphSemiring edge)
      (DirGraphSemiring.addIdempSemiring hout hin) ∈ varietyW 2 := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : AddIdempSemiring (DirGraphSemiring edge) := DirGraphSemiring.addIdempSemiring hout hin
  let _ : IsFlatSemiring (DirGraphSemiring edge) := DirGraphSemiring.isFlatSemiring hout hin
  let eι := Fintype.equivFin ι
  let PairIdx := { p : ι × ι // (eι p.1).1 < (eι p.2).1 }
  let Idx := Unit ⊕ ι ⊕ PairIdx
  let val : Option ι → (Idx → HatMirrorWordSemiring 2)
    | none, .inl () => word2bb
    | some _, .inl () => word2a
    | none, .inr (.inl _) => word2bb
    | some i, .inr (.inl s) => if i = s then word2a else ZeroAdjunction.zero
    | none, .inr (.inr ⟨(s, t), _⟩) => if edge s t ∨ edge t s then word2b else word2bb
    | some i, .inr (.inr ⟨(s, t), _⟩) =>
        if edge s t then (if i = s then word2a else if i = t then word2b else ZeroAdjunction.zero)
        else if edge t s then
          (if i = t then word2a else if i = s then word2b else ZeroAdjunction.zero)
        else (if i = s ∨ i = t then word2a else ZeroAdjunction.zero)
  let target : Option ι → DirGraphSemiring edge | none => .e | some i => .u i
  have htarget : ∀ w : FreeSemigroup (Option ι),
      FreeSemigroup.lift target w = targetOfList edge w.toList := lift_target_eq_targetOfList
  have hu₀_ne : ∀ x : Option ι, commonWordMap x ≠ [] := fun x ↦ by cases x <;> simp [commonWordMap]
  have hu₀_sub : ∀ x : Option ι, commonWordMap x <:+: [0, 1, 1, 0] := fun x ↦ by
    cases x <;> [exact ⟨[0], [0], rfl⟩; exact ⟨[], [1, 1, 0], rfl⟩]
  have hc0_lift : ∀ w : FreeSemigroup (Option ι),
      FreeSemigroup.lift (fun x ↦ val x (.inl ())) w =
        if h : w.toList.flatMap commonWordMap <:+: [0, 1, 1, 0] then
          hatWord2 (w.toList.flatMap commonWordMap)
            (flatMap_ne_nil_of_ne_nil commonWordMap hu₀_ne w) h
        else hatTop 2 := fun w ↦ by
    have hfun : (fun x ↦ val x (.inl ())) =
        fun x ↦ hatWord2 (commonWordMap x) (hu₀_ne x) (hu₀_sub x) :=
      funext fun x ↦ by cases x <;> rfl
    rw [hfun]; exact lift_hatWord2_eq commonWordMap hu₀_ne hu₀_sub w
  have hc0_ne_zero : ∀ w : FreeSemigroup (Option ι),
      FreeSemigroup.lift (fun x ↦ val x (.inl ())) w ≠ ZeroAdjunction.zero := fun w ↦ by
    rw [hc0_lift w]; split_ifs; exacts [hatWord2_ne_zero, hatTop_ne_zero 2]
  have hc0_eq_hatWord2 : ∀ {w : FreeSemigroup (Option ι)} {l : List ℕ} {hne : l ≠ []}
      {hsub : l <:+: [0, 1, 1, 0]},
      FreeSemigroup.lift (fun x ↦ val x (.inl ())) w = hatWord2 l hne hsub →
      w.toList.flatMap commonWordMap = l := fun h ↦ by
    rw [hc0_lift] at h; split_ifs at h
    exacts [hatWord2_inj.mp h, absurd h hatWord2_ne_hatTop.symm]
  have hw_of_3 : ∀ {i j : ι} {w : FreeSemigroup (Option ι)}, w.toList = [some i, none, some j] →
      w = FreeSemigroup.of (some i) * FreeSemigroup.of none * FreeSemigroup.of (some j) :=
    fun h ↦ FreeSemigroup.toList_injective (by simp [h])
  have hsingle_1u : ∀ s i : ι, FreeSemigroup.lift (fun x ↦ val x (.inr (.inl s)))
      (FreeSemigroup.of (some i)) = if i = s then word2a else ZeroAdjunction.zero :=
    fun _ _ ↦ FreeSemigroup.lift_of _ _
  have hsingle_2p : ∀ s i : ι, FreeSemigroup.lift (fun x ↦ val x (.inr (.inl s)))
      (FreeSemigroup.of (some i) * FreeSemigroup.of none) =
      if i = s then hatWord2 [0, 1, 1] (by simp) (by decide) else ZeroAdjunction.zero :=
    fun s i ↦ by
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; dsimp only [val]
      split_ifs <;> [exact hatWord2_abb_def.symm; exact ZeroAdjunction.zero_mul _]
  have hsingle_2q : ∀ s i : ι, FreeSemigroup.lift (fun x ↦ val x (.inr (.inl s)))
      (FreeSemigroup.of none * FreeSemigroup.of (some i)) =
      if i = s then hatWord2 [1, 1, 0] (by simp) (by decide) else ZeroAdjunction.zero :=
    fun s i ↦ by
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; dsimp only [val]
      split_ifs <;> [exact hatWord2_bba_def.symm; exact ZeroAdjunction.mul_zero _]
  have hsingle_3 : ∀ s i j : ι, FreeSemigroup.lift (fun x ↦ val x (.inr (.inl s)))
      (FreeSemigroup.of (some i) * FreeSemigroup.of none * FreeSemigroup.of (some j)) =
      if i = s ∧ j = s then word2abba else ZeroAdjunction.zero := fun s i j ↦ by
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    dsimp only [val]
    by_cases his : i = s <;> by_cases hjs : j = s <;> simp [his, hjs, word2_abb_a_mul]
  have hker_step : ∀ t₁ t₂ : addIdempSemiring.Term (Option ι),
      t₁.realize val = t₂.realize val → t₁.realize target ≠ .infty →
      t₁.realize target = t₂.realize target := by
    intro t₁ t₂ hval hne
    have hval_at : ∀ c : Idx,
        t₁.realize (fun x ↦ val x c) = t₂.realize (fun x ↦ val x c) := fun c ↦ by
      rw [← realize_pi_apply val t₁ c, ← realize_pi_apply val t₂ c, hval]
    have hflat1 : t₁.realize target ≠ flatZero (DirGraphSemiring edge) := by
      rwa [DirGraphSemiring.flatZero_eq hout hin]
    have hw1_all : ∀ w ∈ t₁.wordSupport, FreeSemigroup.lift target w = t₁.realize target :=
      fun w hw ↦ eq_of_add_ne_flatZero (by
        rw [natLE_iff.mp (by rw [realize_eq_finsetSum_wordSupport]
                             exact natLE_finsetSum t₁.wordSupport_nonempty _ hw)]; exact hflat1)
    obtain ⟨w₀, hw₀⟩ := t₁.wordSupport_nonempty
    have hw₀_eq : FreeSemigroup.lift target w₀ = t₁.realize target := hw1_all w₀ hw₀
    have hw₀_ne : targetOfList edge w₀.toList ≠ .infty := by rw [← htarget w₀, hw₀_eq]; exact hne
    have hc0_eq := hval_at (.inl ())
    have hcase_shape : ∀ (i : ι) (t_of : ι → DirGraphSemiring edge)
        (shape : ι → FreeSemigroup (Option ι))
        {l : List ℕ} {hne_l : l ≠ []} {hsub_l : l <:+: [0, 1, 1, 0]}
        (ht_val : ∀ k, FreeSemigroup.lift target (shape k) = t_of k)
        (hc0_shape : ∀ k, FreeSemigroup.lift (fun x ↦ val x (.inl ())) (shape k) =
          hatWord2 l hne_l hsub_l)
        (hc0_rev : ∀ w, FreeSemigroup.lift (fun x ↦ val x (.inl ())) w =
          hatWord2 l hne_l hsub_l → ∃ j, w = shape j)
        (h_single : ∀ s k, FreeSemigroup.lift (fun x ↦ val x (.inr (.inl s))) (shape k) =
          if k = s then hatWord2 l hne_l hsub_l else ZeroAdjunction.zero),
        t₁.realize target = t_of i → (∀ w ∈ t₁.wordSupport, w = shape i) →
        t₁.realize target = t₂.realize target := by
      intro i t_of shape l hne_l hsub_l ht_val hc0_shape hc0_rev h_single ht1 hw1
      have hc0_t2 : finsetSum t₂.wordSupport t₂.wordSupport_nonempty
          (FreeSemigroup.lift (fun x ↦ val x (.inl ()))) = hatWord2 l hne_l hsub_l := by
        rw [← realize_eq_finsetSum_wordSupport, ← hc0_eq, realize_eq_finsetSum_wordSupport]
        exact finsetSum_const_of_mem t₁.wordSupport_nonempty _ _ fun w hw ↦ by
          rw [hw1 w hw, hc0_shape i]
      have hw2_c0 := hatMirrorWord2_summand_eq_of_finsetSum_eq t₂.wordSupport_nonempty _ hc0_t2
        (fun w _ ↦ hc0_ne_zero w)
      rw [ht1, realize_eq_finsetSum_wordSupport]; symm
      refine finsetSum_const_of_mem t₂.wordSupport_nonempty _ _ fun w hw ↦ ?_
      obtain ⟨j, hj⟩ := hc0_rev w (hw2_c0 w hw)
      by_cases hji : j = i
      · rw [hj, hji, ht_val i]
      · exfalso
        have hs1 : t₁.realize (fun x ↦ val x (.inr (.inl j))) = ZeroAdjunction.zero := by
          rw [realize_eq_finsetSum_wordSupport]
          exact finsetSum_const_of_mem t₁.wordSupport_nonempty _ _ fun w₁ hw₁ ↦ by
            rw [hw1 w₁ hw₁, h_single]; simp [Ne.symm hji]
        have hs2 : natLE (hatWord2 l hne_l hsub_l)
            (t₂.realize (fun x ↦ val x (.inr (.inl j)))) := by
          rw [realize_eq_finsetSum_wordSupport]
          have hle := natLE_finsetSum t₂.wordSupport_nonempty
            (FreeSemigroup.lift (fun x ↦ val x (.inr (.inl j)))) hw
          rw [hj, h_single] at hle; split_ifs at hle with hj'; exacts [hle, (hj' rfl).elim]
        rw [← hval_at (.inr (.inl j)), hs1] at hs2; exact zeroAdjunction_natLE_of_zero_iff _ hs2
    have hw1_cases : ∀ {w}, w ∈ t₁.wordSupport →
        targetOfList edge w.toList ≠ .infty ∧ targetOfList edge w.toList = t₁.realize target :=
      fun hw ↦ ⟨fun h0 ↦ hne (by rw [← hw1_all _ hw, htarget, h0]), by rw [← htarget, hw1_all _ hw]⟩
    rcases targetOfList_ne_infty hw₀_ne with ⟨i, hi⟩ | he | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hed⟩
    · have ht1 : t₁.realize target = .u i := hw₀_eq.symm.trans (by rw [htarget, hi]; rfl)
      refine hcase_shape i DirGraphSemiring.u (fun k ↦ FreeSemigroup.of (some k))
        (fun k ↦ FreeSemigroup.lift_of _ _) (fun k ↦ FreeSemigroup.lift_of _ _)
        (fun _ hw ↦ let ⟨j, hj⟩ := (commonWordMap_eq_inv (Or.inl (by simp))
          (hc0_eq_hatWord2 hw)).1 rfl; ⟨j, FreeSemigroup.toList_injective (by simp [hj])⟩)
        hsingle_1u ht1 fun w hw ↦ FreeSemigroup.toList_injective (by
          simp [(targetOfList_eq_cases (hw1_cases hw).1).1 i ((hw1_cases hw).2.trans ht1)])
    · have ht1 : t₁.realize target = .e := hw₀_eq.symm.trans (by rw [htarget, he]; rfl)
      have hw1_list : ∀ w ∈ t₁.wordSupport, w = FreeSemigroup.of none := fun w hw ↦
        FreeSemigroup.toList_injective (by
          simp [(targetOfList_eq_cases (hw1_cases hw).1).2.1 ((hw1_cases hw).2.trans ht1)])
      have hc0_t2 : finsetSum t₂.wordSupport t₂.wordSupport_nonempty
          (FreeSemigroup.lift (fun x ↦ val x (.inl ()))) = word2bb := by
        rw [← realize_eq_finsetSum_wordSupport, ← hc0_eq, realize_eq_finsetSum_wordSupport]
        exact finsetSum_const_of_mem t₁.wordSupport_nonempty _ _ fun w hw ↦ by
          rw [hw1_list w hw, FreeSemigroup.lift_of]
      have hw2_c0 := hatMirrorWord2_summand_eq_of_finsetSum_eq t₂.wordSupport_nonempty _ hc0_t2
        (fun w _ ↦ hc0_ne_zero w)
      rw [ht1, realize_eq_finsetSum_wordSupport]; symm
      refine finsetSum_const_of_mem t₂.wordSupport_nonempty _ _ fun w hw ↦ ?_
      rw [show w = FreeSemigroup.of none from FreeSemigroup.toList_injective (by
          simp [(commonWordMap_eq_inv (Or.inl (by simp))
            (hc0_eq_hatWord2 (hw2_c0 w hw))).2.1 rfl]), FreeSemigroup.lift_of]
    · have ht1 : t₁.realize target = .p i := hw₀_eq.symm.trans (by rw [htarget, hi]; rfl)
      refine hcase_shape i DirGraphSemiring.p
        (fun k ↦ FreeSemigroup.of (some k) * FreeSemigroup.of none)
        (fun k ↦ by rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; rfl)
        (fun k ↦ by rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
                    exact hatWord2_abb_def.symm)
        (fun _ hw ↦ let ⟨j, hj⟩ := (commonWordMap_eq_inv (Or.inl (by simp))
          (hc0_eq_hatWord2 hw)).2.2.1 rfl; ⟨j, FreeSemigroup.toList_injective (by simp [hj])⟩)
        hsingle_2p ht1 fun w hw ↦ FreeSemigroup.toList_injective (by
          simp [(targetOfList_eq_cases (hw1_cases hw).1).2.2.1 i ((hw1_cases hw).2.trans ht1)])
    · have ht1 : t₁.realize target = .q i := hw₀_eq.symm.trans (by rw [htarget, hi]; rfl)
      refine hcase_shape i DirGraphSemiring.q
        (fun k ↦ FreeSemigroup.of none * FreeSemigroup.of (some k))
        (fun k ↦ by rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; rfl)
        (fun k ↦ by rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
                    exact hatWord2_bba_def.symm)
        (fun _ hw ↦ let ⟨j, hj⟩ := (commonWordMap_eq_inv (Or.inl (by simp))
          (hc0_eq_hatWord2 hw)).2.2.2.1 rfl; ⟨j, FreeSemigroup.toList_injective (by simp [hj])⟩)
        hsingle_2q ht1 fun w hw ↦ FreeSemigroup.toList_injective (by
          simp [(targetOfList_eq_cases (hw1_cases hw).1).2.2.2.1 i ((hw1_cases hw).2.trans ht1)])
    · have ht1 : t₁.realize target = .omega := by
        rw [← hw₀_eq, htarget, hij]; dsimp [targetOfList]; simp only [hed, ↓reduceIte]
      have hw1_list : ∀ w ∈ t₁.wordSupport,
          ∃ a b : ι, w.toList = [some a, none, some b] ∧ edge a b := fun w hw ↦
        (targetOfList_eq_cases (hw1_cases hw).1).2.2.2.2 ((hw1_cases hw).2.trans ht1)
      have hc0_t2 : finsetSum t₂.wordSupport t₂.wordSupport_nonempty
          (FreeSemigroup.lift (fun x ↦ val x (.inl ()))) = word2abba := by
        rw [← realize_eq_finsetSum_wordSupport, ← hc0_eq, realize_eq_finsetSum_wordSupport]
        exact finsetSum_const_of_mem t₁.wordSupport_nonempty _ _ fun w hw ↦ by
          obtain ⟨a, b, hab, _⟩ := hw1_list w hw
          rw [hw_of_3 hab, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
            FreeSemigroup.lift_of]; exact word2_abb_a_mul
      have hw2_c0 := hatMirrorWord2_summand_eq_of_finsetSum_eq t₂.wordSupport_nonempty _ hc0_t2
        (fun w _ ↦ hc0_ne_zero w)
      rw [ht1, realize_eq_finsetSum_wordSupport]; symm
      refine finsetSum_const_of_mem t₂.wordSupport_nonempty _ _ fun w hw ↦ ?_
      obtain ⟨a, b, hab⟩ :=
        (commonWordMap_eq_inv (Or.inr rfl) (hc0_eq_hatWord2 (hw2_c0 w hw))).2.2.2.2 rfl
      have hed_ab : edge a b := by
        by_contra hno
        by_cases hab_eq : a = b
        · subst hab_eq
          have hs1 : t₁.realize (fun x ↦ val x (.inr (.inl a))) = ZeroAdjunction.zero := by
            rw [realize_eq_finsetSum_wordSupport]
            refine finsetSum_const_of_mem t₁.wordSupport_nonempty _ _ fun w₁ hw₁ ↦ ?_
            obtain ⟨a', b', hab', hed'⟩ := hw1_list w₁ hw₁; rw [hw_of_3 hab', hsingle_3]
            exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact (hirrefl _ hed').elim
          have hs2 : natLE word2abba (t₂.realize (fun x ↦ val x (.inr (.inl a)))) := by
            rw [realize_eq_finsetSum_wordSupport]
            have hle := natLE_finsetSum t₂.wordSupport_nonempty
              (FreeSemigroup.lift (fun x ↦ val x (.inr (.inl a)))) hw
            rw [hw_of_3 hab, hsingle_3] at hle; split_ifs at hle with h'
            exacts [hle, (h' ⟨rfl, rfl⟩).elim]
          rw [← hval_at (.inr (.inl a)), hs1] at hs2; exact zeroAdjunction_natLE_of_zero_iff _ hs2
        · have hpc_ex : ∃ pc : PairIdx, pc.1 = (a, b) ∨ pc.1 = (b, a) := by
            by_cases hlt : (eι a).1 < (eι b).1
            · exact ⟨⟨(a, b), hlt⟩, Or.inl rfl⟩
            · exact ⟨⟨(b, a), lt_of_le_of_ne (Nat.not_lt.mp hlt)
                (fun heq ↦ hab_eq (eι.injective (Fin.ext heq.symm)))⟩, Or.inr rfl⟩
          obtain ⟨⟨⟨s, t⟩, hst⟩, hpc⟩ := hpc_ex
          let vp : Option ι → HatMirrorWordSemiring 2 := fun x ↦ val x (.inr (.inr ⟨(s, t), hst⟩))
          by_cases hrev : edge b a
          · have hvp : vp none = word2b ∧ vp (some b) = word2a ∧ vp (some a) = word2b ∧
                ∀ z, z ≠ a → z ≠ b → vp (some z) = ZeroAdjunction.zero := by
              rcases hpc with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
                exact ⟨by simp [vp, val, hno, hrev], by simp [vp, val, hno, hrev],
                  by simp [vp, val, hno, hrev, hab_eq],
                  fun z hza hzb ↦ by simp [vp, val, hno, hrev, hza, hzb]⟩
            have hs_t2 : FreeSemigroup.lift vp w = hatWord2 [1, 1, 0] (by simp) (by decide) := by
              rw [hw_of_3 hab, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
                FreeSemigroup.lift_of, hvp.2.2.1, hvp.1, hvp.2.1, hatWord2_b_b_a]
            have hs_t1 : natLE (t₁.realize vp) (hatWord2 [0, 1, 1] (by simp) (by decide)) := by
              rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
              intro w₁ hw₁; obtain ⟨a', b', hab', hed'⟩ := hw1_list w₁ hw₁
              rw [hw_of_3 hab', map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
                FreeSemigroup.lift_of]
              by_cases ha' : a' = b ∧ b' = a
              · obtain ⟨rfl, rfl⟩ := ha'; rw [hvp.2.1, hvp.1, hvp.2.2.1, hatWord2_a_b_b]
              · by_cases ha_ab : a' = a ∨ a' = b
                · by_cases hb_ab : b' = a ∨ b' = b
                  · rcases ha_ab with rfl | rfl <;> rcases hb_ab with rfl | rfl
                    exacts [(hirrefl _ hed').elim, (hno hed').elim,
                      (ha' ⟨rfl, rfl⟩).elim, (hirrefl _ hed').elim]
                  · push Not at hb_ab; rw [hvp.2.2.2 _ hb_ab.1 hb_ab.2, ZeroAdjunction.mul_zero]
                    exact zeroAdjunction_natLE_zero _
                · push Not at ha_ab
                  rw [hvp.2.2.2 _ ha_ab.1 ha_ab.2, ZeroAdjunction.zero_mul, ZeroAdjunction.zero_mul]
                  exact zeroAdjunction_natLE_zero _
            have hle2 : natLE (hatWord2 [1, 1, 0] (by simp) (by decide)) (t₂.realize vp) := by
              rw [realize_eq_finsetSum_wordSupport, ← hs_t2]
              exact natLE_finsetSum t₂.wordSupport_nonempty _ hw
            rw [← hval_at (.inr (.inr ⟨(s, t), hst⟩))] at hle2
            rcases hatMirrorWord_natLE_hatWord_iff.mp (natLE_trans hle2 hs_t1) with h0 | hbad
            · exact hatWord2_ne_zero h0
            · have hbad' : hatWord2 [1, 1, 0] (by simp) (by decide) =
                  hatWord2 [0, 1, 1] (by simp) (by decide) := hbad
              exact absurd (hatWord2_inj.mp hbad') (by decide)
          · have hvp : vp none = word2bb ∧ ∀ z : ι, vp (some z) =
                if z = a ∨ z = b then word2a else ZeroAdjunction.zero := by
              rcases hpc with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
                exact ⟨by simp [vp, val, hno, hrev], fun z ↦ by simp [vp, val, hno, hrev, or_comm]⟩
            have hs1 : t₁.realize vp = ZeroAdjunction.zero := by
              rw [realize_eq_finsetSum_wordSupport]
              refine finsetSum_const_of_mem t₁.wordSupport_nonempty _ _ fun w₁ hw₁ ↦ ?_
              obtain ⟨a', b', hab', hed'⟩ := hw1_list w₁ hw₁
              rw [hw_of_3 hab', map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
                FreeSemigroup.lift_of]
              by_cases ha_ab : a' = a ∨ a' = b
              · by_cases hb_ab : b' = a ∨ b' = b
                · rcases ha_ab with rfl | rfl <;> rcases hb_ab with rfl | rfl
                  exacts [(hirrefl _ hed').elim, (hno hed').elim,
                    (hrev hed').elim, (hirrefl _ hed').elim]
                · rw [hvp.2 b']; simp only [hb_ab, ↓reduceIte, ZeroAdjunction.mul_zero]
              · rw [hvp.2 a']; simp only [ha_ab, ↓reduceIte, ZeroAdjunction.zero_mul]
            have hs2 : natLE word2abba (t₂.realize vp) := by
              rw [realize_eq_finsetSum_wordSupport]
              have hle := natLE_finsetSum t₂.wordSupport_nonempty (FreeSemigroup.lift vp) hw
              have hval_w : FreeSemigroup.lift vp w = word2abba := by
                rw [hw_of_3 hab, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
                  FreeSemigroup.lift_of, hvp.2 a, hvp.2 b, hvp.1]; simp [word2_abb_a_mul]
              rwa [hval_w] at hle
            rw [← hval_at (.inr (.inr ⟨(s, t), hst⟩)), hs1] at hs2
            exact zeroAdjunction_natLE_of_zero_iff _ hs2
      rw [htarget, hab]; dsimp [targetOfList]; simp only [hed_ab, ↓reduceIte]
  have hker : ∀ t₁ t₂ : addIdempSemiring.Term (Option ι),
      t₁.realize val = t₂.realize val → t₁.realize target = t₂.realize target := fun t₁ t₂ h ↦ by
    by_cases h1 : t₁.realize target = .infty
    · by_cases h2 : t₂.realize target = .infty
      exacts [h1.trans h2.symm, (hker_step t₂ t₁ h.symm h2).symm]
    · exact hker_step t₁ t₂ h h1
  let H : addIdempSemiring.Substructure (Idx → HatMirrorWordSemiring 2) :=
    Substructure.closure addIdempSemiring (Set.range val)
  have hH_add : ∀ x y : H, x.1 + y.1 ∈ H := fun x y ↦
    H.fun_mem addIdempAddFunc ![x.1, y.1] (fun i ↦ by fin_cases i <;> [exact x.2; exact y.2])
  have hH_mul : ∀ x y : H, x.1 * y.1 ∈ H := fun x y ↦
    H.fun_mem addIdempMulFunc ![x.1, y.1] (fun i ↦ by fin_cases i <;> [exact x.2; exact y.2])
  let _ : AddIdempSemiring H :=
    { add := fun x y ↦ ⟨x.1 + y.1, hH_add x y⟩, mul := fun x y ↦ ⟨x.1 * y.1, hH_mul x y⟩
      add_assoc := fun x y z ↦ Subtype.ext (add_assoc x.1 y.1 z.1)
      add_comm := fun x y ↦ Subtype.ext (add_comm x.1 y.1)
      add_self := fun x ↦ Subtype.ext (add_self x.1)
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
      left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1) }
  have hφ_ex : ∀ x : H, ∃ t : addIdempSemiring.Term (Option ι), t.realize val = x.1 := fun x ↦
    (Substructure.mem_closure_range_iff_exists_term_realize val).mp x.2
  let tOf : H → addIdempSemiring.Term (Option ι) := fun x ↦ (hφ_ex x).choose
  have htOf : ∀ x : H, (tOf x).realize val = x.1 := fun x ↦ (hφ_ex x).choose_spec
  have hφ_add : ∀ x y : H,
      (tOf (x + y)).realize target = (tOf x).realize target + (tOf y).realize target := fun x y ↦
    (hker _ (addTerm _ _) (by rw [htOf, realize_addTerm, htOf, htOf]; rfl)).trans
      (realize_addTerm _ _ _)
  have hφ_mul : ∀ x y : H,
      (tOf (x * y)).realize target = (tOf x).realize target * (tOf y).realize target := fun x y ↦
    (hker _ (mulTerm _ _) (by rw [htOf, realize_mulTerm, htOf, htOf]; rfl)).trans
      (realize_mulTerm _ _ _)
  let φ := mkHom (S := H) (T := DirGraphSemiring edge)
    (fun x ↦ (tOf x).realize target) hφ_add hφ_mul
  have hφ_gen : ∀ a : Option ι,
      (tOf ⟨val a, Substructure.subset_closure ⟨a, rfl⟩⟩).realize target = target a :=
    fun a ↦ hker _ (Term.var a) (htOf _)
  have hφ_surj : Function.Surjective φ := by
    let xe : H := ⟨val none, Substructure.subset_closure ⟨none, rfl⟩⟩
    let xu : ι → H := fun i ↦ ⟨val (some i), Substructure.subset_closure ⟨some i, rfl⟩⟩
    have hφ_mk : ∀ x : H, φ x = (tOf x).realize target := fun _ ↦ rfl
    rintro ⟨y⟩; cases y with
    | infty => exact ⟨xe * xe, by
        rw [hφ_mk, hφ_mul, hφ_gen]; exact DirGraphSemiring.mul_self_eq_infty _⟩
    | omega => obtain ⟨i₀, j₀, hed₀⟩ := hedge; exact ⟨xu i₀ * xe * xu j₀, by
        rw [hφ_mk, hφ_mul, hφ_mul, hφ_gen (some i₀), hφ_gen none, hφ_gen (some j₀)]
        exact DirGraphSemiring.mul_three_eq_omega_of_edge hed₀⟩
    | e => exact ⟨xe, hφ_gen none⟩
    | u i => exact ⟨xu i, hφ_gen (some i)⟩
    | p i => exact ⟨xu i * xe, by rw [hφ_mk, hφ_mul, hφ_gen (some i), hφ_gen none]; rfl⟩
    | q i => exact ⟨xe * xu i, by rw [hφ_mk, hφ_mul, hφ_gen none, hφ_gen (some i)]; rfl⟩
  have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW 2)
  let SAll := Bundled.of (c := addIdempSemiring.Structure)
    (∀ _ : Idx, bundled (HatMirrorWordSemiring 2))
  have hPI : SAll ∈ varietyW 2 :=
    hcl.2.2 (pi_mem_classP fun _ ↦ subset_classHSP _ (Set.mem_singleton _))
  have hH_var : bundled H ∈ varietyW 2 := hcl.2.1 ⟨SAll, hPI, ⟨{
    toFun := Subtype.val, inj' := Subtype.val_injective
    map_fun' := fun {_} f xs ↦ by cases f <;> rfl
    map_rel' := fun {_} r _ ↦ Empty.elim r }⟩⟩
  exact hcl.1 ⟨bundled H, hH_var, φ, hφ_surj⟩

/-- **Proposition `lem:path-embedding` (paths)**: `T_k ∈ W_2` for all `k ≥ 2`. -/
theorem pathSemiringFin_mem_varietyW_two {k : ℕ} (hk : 2 ≤ k) :
    bundled (PathSemiringFin k) ∈ varietyW 2 :=
  dirGraphSemiring_mem_varietyW_two (pathEdgeFin k)
    (fun i h ↦ by dsimp [pathEdgeFin] at h; omega)
    (pathEdgeFin_out k) (pathEdgeFin_in k) ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl⟩

/-- **Proposition `lem:path-embedding` (cycles)**: `C_m ∈ W_2` for all `m ≥ 4`. -/
theorem cycleSemiring_mem_varietyW_two {m : ℕ} (hm : 4 ≤ m) :
    bundled (CycleSemiring m) ∈ varietyW 2 :=
  dirGraphSemiring_mem_varietyW_two (cycleEdge m) (fun i h ↦ by
    dsimp [cycleEdge] at h
    rcases lt_or_eq_of_le (show i.1 + 1 ≤ m from i.isLt) with hl | he <;>
      [rw [Nat.mod_eq_of_lt hl] at h; rw [he, Nat.mod_self] at h] <;> omega)
    (cycleEdge_out m) (cycleEdge_in m)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by dsimp [cycleEdge]; exact Nat.mod_eq_of_lt (by omega)⟩

/-- **Proposition `lem:path-embedding` (global inclusion)**: `U ⊆ W_n` for all `n ≥ 2`. -/
theorem varietyU_subset_varietyW {n : ℕ} (hn : 2 ≤ n) : varietyU ⊆ varietyW n := by
  rw [varietyU_eq_iSup_pathSemiringFin, varietyiSup_subset_iff (isEquationalVariety_varietyW n)]
  exact fun _ ↦ variety_subset_of_mem (isEquationalVariety_varietyW n)
    (varietyW_subset_of_le (by omega : 1 ≤ 2) hn (pathSemiringFin_mem_varietyW_two (by omega)))

end PathEmbedding

/-! ### Lemma `lem:path-NFB`: Nonfinite Basability of `U` -/

section PathNonfiniteBasis

private lemma listSum_const_of_forall {S : Type*} [AddIdempSemiring S] {l : List S}
    (hl : l ≠ []) (c : S) (hc : ∀ x ∈ l, x = c) : listSum l hl = c := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih => cases t with
    | nil => exact hc a List.mem_cons_self
    | cons b t' =>
      rw [listSum_cons_cons, hc a List.mem_cons_self,
        ih (List.cons_ne_nil b t') fun x hx ↦ hc x (List.mem_cons_of_mem a hx), add_self]

/-- Summand term `x_i y x_{i+1}` (indices mod `m`) in the cycle identity `χ_m`. -/
def cycleSummandTerm (m : ℕ) (hm : 1 ≤ m) (i : Fin m) : addIdempSemiring.Term (Fin (m + 2)) :=
  mulTerm (mulTerm (.var ⟨i.1, by omega⟩) (.var ⟨m, by omega⟩))
    (.var ⟨(i.1 + 1) % m, Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)⟩)

theorem map_cycleSummandTerm_ne_nil (m : ℕ) (hm : 1 ≤ m) :
    (List.finRange m).map (cycleSummandTerm m hm) ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, List.length_map, List.length_finRange]; exact hm

/-- Left-hand side `∑_{i=0}^{m-1} x_i y x_{i+1}` of the cycle identity `χ_m`. -/
def cycleIdLHS (m : ℕ) (hm : 1 ≤ m) : addIdempSemiring.Term (Fin (m + 2)) :=
  termListSum ((List.finRange m).map (cycleSummandTerm m hm)) (map_cycleSummandTerm_ne_nil m hm)

/-- Right-hand side `z^3` of the cycle identity `χ_m`. -/
def cycleIdRHS (m : ℕ) : addIdempSemiring.Term (Fin (m + 2)) :=
  powSuccTerm (.var ⟨m + 1, by omega⟩) 2
theorem cycleIdRHS_def (m : ℕ) : cycleIdRHS m = powSuccTerm (.var ⟨m + 1, by omega⟩) 2 := rfl

/-- Cycle identity `χ_m : ∑_{i=0}^{m-1} x_i y x_{i+1} ≈ z^3`. -/
def cycleId (m : ℕ) (hm : 1 ≤ m) : addIdempSemiring.FinEquation :=
  ⟨m + 2, cycleIdLHS m hm, cycleIdRHS m⟩

theorem realize_cycleIdLHS {S : Type*} [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 2) → S) :
    (cycleIdLHS m hm).realize v =
      listSum ((List.finRange m).map fun i : Fin m ↦ v ⟨i.1, by omega⟩ * v ⟨m, by omega⟩ *
          v ⟨(i.1 + 1) % m, Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)⟩)
        (by rw [← List.length_pos_iff_ne_nil, List.length_map, List.length_finRange]
            exact hm) := by
  rw [cycleIdLHS, realize_termListSum]; refine listSum_eq_of_eq ?_ _ _
  rw [List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, cycleSummandTerm, realize_mulTerm, Term.realize_var]

theorem pathSemiringInf_satisfies_cycleId {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesEquation PathSemiringInf (cycleId m hm).2.1 (cycleId m hm).2.2 := by
  change SatisfiesEquation PathSemiringInf (cycleIdLHS m hm) (cycleIdRHS m)
  intro v
  have hRHS : (cycleIdRHS m).realize v = DirGraphSemiring.infty := by
    rw [cycleIdRHS, realize_powSuccTerm, Term.realize_var]; exact powSucc_two_dirGraphSemiring _
  rw [hRHS]; by_contra hne
  have hflat : (cycleIdLHS m hm).realize v ≠ flatZero PathSemiringInf := by
    rwa [pathSemiringInf_flatZero_eq]
  rw [realize_cycleIdLHS] at hflat hne
  have hall : ∀ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨m, by omega⟩ *
      v ⟨(i.1 + 1) % m, Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)⟩ ≠
      DirGraphSemiring.infty := fun i h0 ↦ hne (h0 ▸ eq_of_mem_listSum_ne_flatZero _ hflat
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).symm
  have hstep_ex : ∀ i : Fin m, ∃ idx : ℕ, v ⟨i.1, by omega⟩ = DirGraphSemiring.u idx := fun i ↦ by
    obtain ⟨a, _, ha, _⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp (hall i); exact ⟨a, ha⟩
  choose idx hidx using hstep_ex
  have hinc : ∀ i : Fin m, idx ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ = idx i + 1 := fun i ↦ by
    obtain ⟨a, b, ha, _, hb, hed⟩ := DirGraphSemiring.mul_three_ne_infty_iff.mp (hall i)
    rw [← DirGraphSemiring.u_inj.mp (hb.symm.trans (hidx ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)),
      ← DirGraphSemiring.u_inj.mp (ha.symm.trans (hidx i))]
    exact hed.symm
  have hwalk : ∀ k : ℕ, idx ⟨k % m, Nat.mod_lt k hm⟩ = idx ⟨0, hm⟩ + k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : (⟨(k + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨((k % m) + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext (by simp [Nat.add_mod])
      rw [hsub, hinc ⟨k % m, Nat.mod_lt k hm⟩, ih, Nat.add_assoc]
  have hfin := hwalk m
  rw [show (⟨m % m, Nat.mod_lt m hm⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext (Nat.mod_self m)] at hfin
  omega

theorem cycleSemiring_not_satisfies_cycleId {m : ℕ} (hm : 1 ≤ m) :
    ¬ SatisfiesEquation (CycleSemiring m) (cycleId m hm).2.1 (cycleId m hm).2.2 := by
  change ¬ SatisfiesEquation (CycleSemiring m) (cycleIdLHS m hm) (cycleIdRHS m)
  intro hsat
  let v : Fin (m + 2) → CycleSemiring m := fun i ↦
    if hi : i.1 < m then DirGraphSemiring.u ⟨i.1, hi⟩ else DirGraphSemiring.e
  have hv := hsat v
  have hLHS : (cycleIdLHS m hm).realize v = DirGraphSemiring.omega := by
    rw [realize_cycleIdLHS]; refine listSum_const_of_forall _ _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    simp only [v, i.isLt, ↓reduceDIte, lt_self_iff_false, Nat.mod_lt _ hm]
    exact DirGraphSemiring.mul_three_eq_omega_of_edge rfl
  have hRHS : (cycleIdRHS m).realize v = DirGraphSemiring.infty := by
    rw [cycleIdRHS, realize_powSuccTerm, Term.realize_var]; exact powSucc_two_dirGraphSemiring _
  rw [hLHS, hRHS] at hv; cases hv

theorem cycleSemiring_notMem_varietyU {m : ℕ} (hm : 1 ≤ m) :
    bundled (CycleSemiring m) ∉ varietyU := fun hmem ↦
  cycleSemiring_not_satisfies_cycleId hm (satisfiesEquation_bundled_iff.mp
    ((mem_variety_iff.mp hmem) (cycleId m hm)
      (satisfiesEquation_bundled_iff.mpr (pathSemiringInf_satisfies_cycleId hm))))

private def dirGraphVertexOpt {ι : Type*} : DirGraphEl ι → Option ι
  | .u i | .p i | .q i => some i | _ => none

private def cutCycleIdx {m : ℕ} (c i : Fin m) : ℕ := (i.1 + m - c.1) % m

private lemma cutCycleIdx_inj {m : ℕ} (c : Fin m) : Function.Injective (cutCycleIdx c) := by
  intro i j hij; dsimp only [cutCycleIdx] at hij; have hc := c.isLt
  have hadd : ((i.1 + m - c.1) + c.1) % m = ((j.1 + m - c.1) + c.1) % m := by
    rw [← Nat.mod_add_mod _ m c.1, hij, Nat.mod_add_mod]
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), Nat.add_mod_right,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hadd
  exact Fin.ext hadd

private lemma cutCycleIdx_self {m : ℕ} (c : Fin m) : cutCycleIdx c c = 0 := by
  dsimp only [cutCycleIdx]; rw [show c.1 + m - c.1 = m by omega, Nat.mod_self]

private lemma cutCycleIdx_eq_zero_iff {m : ℕ} (c i : Fin m) : cutCycleIdx c i = 0 ↔ i = c :=
  ⟨fun h ↦ cutCycleIdx_inj c (h.trans (cutCycleIdx_self c).symm), fun h ↦ h ▸ cutCycleIdx_self c⟩

private lemma cutCycleIdx_edge_iff {m : ℕ} (c : Fin m) {i j : Fin m} (hj : j ≠ c) :
    pathEdgeInf (cutCycleIdx c i) (cutCycleIdx c j) ↔ cycleEdge m i j := by
  have hc_lt := c.isLt; have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hc_lt
  have hj_pos : 0 < cutCycleIdx c j :=
    Nat.pos_of_ne_zero fun h ↦ hj ((cutCycleIdx_eq_zero_iff c j).mp h)
  have hmod_step : (cutCycleIdx c i + 1) % m = ((i.1 + 1) % m + (m - c.1)) % m := by
    dsimp only [cutCycleIdx]
    rw [show i.1 + m - c.1 = i.1 + (m - c.1) by omega, Nat.mod_add_mod,
      Nat.add_assoc i.1 (m - c.1) 1, Nat.add_comm (m - c.1) 1, ← Nat.add_assoc,
      ← Nat.mod_add_mod (i.1 + 1) m (m - c.1)]
  have hj_mod : cutCycleIdx c j = (j.1 + (m - c.1)) % m := by
    dsimp only [cutCycleIdx]; rw [show j.1 + m - c.1 = j.1 + (m - c.1) by omega]
  constructor
  · intro hpath; dsimp only [pathEdgeInf] at hpath
    have hmod_eq : ((i.1 + 1) % m + (m - c.1)) % m = (j.1 + (m - c.1)) % m := by
      rw [← hmod_step, Nat.mod_eq_of_lt (hpath ▸ Nat.mod_lt _ hm), hpath, hj_mod]
    have hmod_add : (((i.1 + 1) % m + (m - c.1)) + c.1) % m = ((j.1 + (m - c.1)) + c.1) % m := by
      rw [← Nat.mod_add_mod _ m c.1, hmod_eq, Nat.mod_add_mod]
    rw [Nat.add_assoc, Nat.add_assoc, show m - c.1 + c.1 = m by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt] at hmod_add
    exact hmod_add
  · intro hcyc; dsimp only [cycleEdge] at hcyc
    have hmod_eq : (cutCycleIdx c i + 1) % m = cutCycleIdx c j := by rw [hmod_step, hcyc, ← hj_mod]
    have hnot : cutCycleIdx c i + 1 ≠ m := fun h ↦ by rw [h, Nat.mod_self] at hmod_eq; omega
    have hlt : cutCycleIdx c i + 1 < m := by
      have : cutCycleIdx c i < m := Nat.mod_lt _ hm; omega
    rwa [Nat.mod_eq_of_lt hlt] at hmod_eq

private lemma cycleSemiring_substructure_mem_varietyU {r m : ℕ} (hrm : r < m)
    (S : addIdempSemiring.Substructure (CycleSemiring m))
    (hS : IsGeneratedByCardLe addIdempSemiring S r) :
    Bundled.of (c := addIdempSemiring.Structure) S ∈ varietyU := by
  classical
  obtain ⟨gens, hcard, htop⟩ := hS
  let used : Finset (Fin m) := gens.biUnion fun x ↦ (dirGraphVertexOpt x.1.val).toFinset
  have hused_card : used.card ≤ r := (Finset.card_biUnion_le.trans (Finset.sum_le_sum
    (g := fun _ ↦ 1) fun x _ ↦ by cases dirGraphVertexOpt x.1.val <;> simp)).trans
    (by simpa [Finset.sum_const] using hcard)
  have hex : ∃ c : Fin m, c ∉ used := by
    by_contra hnone; push Not at hnone
    have hle := Finset.card_le_card (fun c _ ↦ hnone c : Finset.univ ⊆ used)
    rw [Finset.card_fin] at hle; omega
  obtain ⟨c, hc⟩ := hex
  let avoidSub : addIdempSemiring.Substructure (CycleSemiring m) :=
    { carrier := { x : CycleSemiring m | dirGraphVertexOpt x.val ≠ some c }
      fun_mem := fun {_} f xs hx ↦ by
        cases f with
        | add =>
          change dirGraphVertexOpt (xs 0 + xs 1).val ≠ some c
          by_cases h01 : xs 0 = xs 1
          · rw [h01, add_self]; exact hx 1
          · rw [add_eq_flatZero_of_ne h01, cycleSemiring_flatZero_eq]; simp [dirGraphVertexOpt]
        | mul =>
          have ha : dirGraphVertexOpt (xs 0).val ≠ some c := hx 0
          have hb : dirGraphVertexOpt (xs 1).val ≠ some c := hx 1
          change dirGraphVertexOpt (DirGraphSemiring.mulEl (cycleEdge m) (xs 0).val (xs 1).val) ≠
            some c
          cases h0 : (xs 0).val <;> cases h1 : (xs 1).val <;>
            dsimp only [DirGraphSemiring.mulEl, dirGraphVertexOpt]
          all_goals first | (intro h; cases h; done) | (rw [h0] at ha; exact ha) |
            (rw [h1] at hb; exact hb) | (split_ifs <;> intro h <;> cases h) }
  have hS_avoid : ∀ x : S, dirGraphVertexOpt x.1.val ≠ some c := fun x ↦ by
    have hle : Substructure.closure addIdempSemiring (gens : Set S) ≤
        avoidSub.comap S.subtype.toHom := by
      rw [Substructure.closure_le]
      exact fun g hg hgc ↦ hc (Finset.mem_biUnion.mpr ⟨g, hg, Option.mem_toFinset.mpr hgc⟩)
    exact hle (by rw [htop]; trivial)
  let f : S → PathSemiringInf := fun x ↦ ⟨DirGraphSemiring.mapVertexEl (cutCycleIdx c) x.1.val⟩
  have hfinj : Function.Injective f := fun ⟨⟨a⟩, _⟩ ⟨⟨b⟩, _⟩ hab ↦ Subtype.ext
    (congrArg DirGraphSemiring.mk (DirGraphSemiring.mapVertexEl_injective (cutCycleIdx_inj c)
      (congrArg DirGraphSemiring.val hab)))
  have hadd : ∀ a b : S, f (a + b) = f a + f b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [add_self, add_self]
    · have hab_val : (a + b).1 = DirGraphSemiring.infty := by
        rw [coe_substructure_add S a b, add_eq_flatZero_of_ne (fun h ↦ hab (Subtype.ext h)),
          cycleSemiring_flatZero_eq]
      rw [add_eq_flatZero_of_ne (hfinj.ne hab), pathSemiringInf_flatZero_eq]
      exact congrArg (fun z : CycleSemiring m ↦
        (⟨DirGraphSemiring.mapVertexEl (cutCycleIdx c) z.val⟩ : PathSemiringInf)) hab_val
  have hmul : ∀ a b : S, f (a * b) = f a * f b := fun ⟨⟨a⟩, _⟩ ⟨⟨b⟩, hbm⟩ ↦ by
    have hb := hS_avoid ⟨⟨b⟩, hbm⟩
    change (⟨DirGraphSemiring.mapVertexEl (cutCycleIdx c)
        (DirGraphSemiring.mulEl (cycleEdge m) a b)⟩ : PathSemiringInf) =
      ⟨DirGraphSemiring.mulEl pathEdgeInf (DirGraphSemiring.mapVertexEl (cutCycleIdx c) a)
        (DirGraphSemiring.mapVertexEl (cutCycleIdx c) b)⟩
    apply congrArg DirGraphSemiring.mk
    cases a <;> cases b <;> first | rfl |
      (rename_i j; have hjc : j ≠ c := fun h ↦ hb (by simpa [dirGraphVertexOpt] using h)
       dsimp only [DirGraphSemiring.mulEl, DirGraphSemiring.mapVertexEl]
       simp only [cutCycleIdx_edge_iff c hjc]; split_ifs <;> rfl)
  let emb : S ↪[addIdempSemiring] PathSemiringInf :=
    ⟨⟨f, hfinj⟩, fun fn xs ↦ by
      cases fn <;> simp only [CompatibleAddIdempSemiring.funMap_add,
        CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
      exacts [hadd (xs 0) (xs 1), hmul (xs 0) (xs 1)], fun rel _ ↦ rel.elim⟩
  exact (isEquationalVariety_iff_closed.mp isEquationalVariety_varietyU).2.1
    ⟨bundled PathSemiringInf, bundled_mem_variety PathSemiringInf, ⟨emb⟩⟩

/-- **Lemma `lem:path-NFB`**: `U = V(T_∞)` is not finitely based. -/
theorem not_isFinitelyBasedClass_varietyU : ¬ IsFinitelyBasedClass varietyU := by
  refine not_isFinitelyBasedClass_of_forall_generated_mem fun r hr ↦ ?_
  let m := max (r + 1) 4
  exact ⟨bundled (CycleSemiring m), cycleSemiring_notMem_varietyU (by omega),
    fun S hS ↦ cycleSemiring_substructure_mem_varietyU (by omega) S hS⟩

end PathNonfiniteBasis

/-! ### Proposition `prop:path-separation`: `U ⊈ V_n` for all `n ≥ 2` -/

section PathSeparation

/-- Separating identity `x₁ y x₂ + x₂ y x₃ + x₃ y x₄ ≈ x₁ y x₂ + x₂ y x₃ + x₃ y x₄ + x₁ y x₄`
(`prop:path-separation`). -/
def pathSepLHS : addIdempSemiring.Term (Fin 5) :=
  addTerm
    (addTerm (mulTerm (mulTerm (.var 0) (.var 4)) (.var 1))
      (mulTerm (mulTerm (.var 1) (.var 4)) (.var 2)))
    (mulTerm (mulTerm (.var 2) (.var 4)) (.var 3))

/-- Right-hand side of the separating identity `pathSepEq`. -/
def pathSepRHS : addIdempSemiring.Term (Fin 5) :=
  addTerm pathSepLHS (mulTerm (mulTerm (.var 0) (.var 4)) (.var 3))

/-- Separating finitary equation for `prop:path-separation`. -/
def pathSepEq : addIdempSemiring.FinEquation := ⟨5, pathSepLHS, pathSepRHS⟩

private lemma mirrorWordFlat_mul_three_eq_word {n : ℕ}
    {x y z : MirrorWordFlatSemiring n} {f : FreeSemigroup ℕ}
    {hf : f ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
    (heq : x * y * z = FlatWordSemiring.word f hf) :
    ∃ (ux uy uz : FreeSemigroup ℕ)
      (hx : ux ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)))
      (hy : uy ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)))
      (hz : uz ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))),
      x = FlatWordSemiring.word ux hx ∧ y = FlatWordSemiring.word uy hy ∧
      z = FlatWordSemiring.word uz hz ∧ ux.toList ++ uy.toList ++ uz.toList = f.toList := by
  classical
  have hne := (FlatWordSemiring.word_ne_zero f hf).symm
  cases x with
  | zero => rw [FlatWordSemiring.zero_eq, zero_mul, zero_mul] at heq; exact absurd heq hne
  | word ux hx => cases y with
    | zero => rw [FlatWordSemiring.zero_eq, mul_zero, zero_mul] at heq; exact absurd heq hne
    | word uy hy => cases z with
      | zero => rw [FlatWordSemiring.zero_eq, mul_zero] at heq; exact absurd heq hne
      | word uz hz =>
        by_cases hxy : ux * uy ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
        · rw [FlatWordSemiring.mul_word_word_of_mem hx hy hxy] at heq
          by_cases hxyz : (ux * uy) * uz ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
          · rw [FlatWordSemiring.mul_word_word_of_mem hxy hz hxyz, FlatWordSemiring.word_inj]
              at heq
            exact ⟨ux, uy, uz, hx, hy, hz, rfl, rfl, rfl,
              by simpa only [FreeSemigroup.toList_mul] using congrArg FreeSemigroup.toList heq⟩
          · rw [FlatWordSemiring.mul_word_word_of_notMem hxy hz hxyz] at heq; exact absurd heq hne
        · rw [FlatWordSemiring.mul_word_word_of_notMem hx hy hxy, zero_mul] at heq
          exact absurd heq hne

theorem mirrorWordFlat_satisfies_pathSepEq (n : ℕ) :
    SatisfiesEquation (MirrorWordFlatSemiring n) pathSepEq.2.1 pathSepEq.2.2 := by
  classical
  have : IsFlatSemiring (MirrorWordFlatSemiring n) := mirrorWordFlat_isFlatSemiring n
  change SatisfiesEquation (MirrorWordFlatSemiring n) pathSepLHS pathSepRHS
  intro g; dsimp only [pathSepRHS, pathSepLHS]
  simp only [realize_addTerm, realize_mulTerm, Term.realize_var]
  let lhs := g 0 * g 4 * g 1 + g 1 * g 4 * g 2 + g 2 * g 4 * g 3
  change lhs = lhs + g 0 * g 4 * g 3
  have hfz : (FlatWordSemiring.zero : MirrorWordFlatSemiring n) =
      flatZero (MirrorWordFlatSemiring n) := by
    rw [FlatWordSemiring.zero_eq, FlatWordSemiring.flatZero_eq ⟨mirrorWord n, Set.mem_singleton _⟩]
  by_cases h0 : lhs = FlatWordSemiring.zero
  · rw [h0, hfz, flatZero_add]
  · have hflat : lhs ≠ flatZero (MirrorWordFlatSemiring n) := fun h ↦ h0 (h.trans hfz.symm)
    have h1 : g 0 * g 4 * g 1 = lhs := eq_of_add_ne_flatZero (by
      rw [natLE_iff.mp (natLE_trans (natLE_add_left _ _) (natLE_add_left _ _))]; exact hflat)
    have h2 : g 1 * g 4 * g 2 = lhs := eq_of_add_ne_flatZero (by
      rw [natLE_iff.mp (natLE_trans (natLE_add_right _ _) (natLE_add_left _ _))]; exact hflat)
    have h3 : g 2 * g 4 * g 3 = lhs :=
      eq_of_add_ne_flatZero (by rw [natLE_iff.mp (natLE_add_right _ _)]; exact hflat)
    cases hlhs : lhs with
    | zero => exact (h0 hlhs).elim
    | word f hf =>
      rw [hlhs] at h1 h2 h3
      obtain ⟨u₁, v₁, u₂, _, _, _, hx1_eq, hv1_eq, hx2_eq, heq1⟩ :=
        mirrorWordFlat_mul_three_eq_word h1
      obtain ⟨u₂', v₂, u₃, _, _, _, hx2'_eq, hv2_eq, hx3_eq, heq2⟩ :=
        mirrorWordFlat_mul_three_eq_word h2
      obtain ⟨u₃', v₃, u₄, _, _, _, hx3'_eq, hv3_eq, _, heq3⟩ :=
        mirrorWordFlat_mul_three_eq_word h3
      have hu2 := FlatWordSemiring.word_inj.mp (hx2'_eq.symm.trans hx2_eq)
      have hu3 := FlatWordSemiring.word_inj.mp (hx3'_eq.symm.trans hx3_eq)
      have hv2 := FlatWordSemiring.word_inj.mp (hv2_eq.symm.trans hv1_eq)
      have hv3 := FlatWordSemiring.word_inj.mp (hv3_eq.symm.trans hv1_eq)
      rw [congrArg FreeSemigroup.toList hu2, congrArg FreeSemigroup.toList hv2] at heq2
      rw [congrArg FreeSemigroup.toList hu3, congrArg FreeSemigroup.toList hv3] at heq3
      have hlen12 := congrArg List.length (heq1.trans heq2.symm)
      have hlen23 := congrArg List.length (heq2.trans heq3.symm)
      simp only [List.length_append] at hlen12 hlen23
      have happ : u₁.toList ++ (v₁.toList ++ u₂.toList) = u₃.toList ++ (v₁.toList ++ u₄.toList) :=
        by simpa only [List.append_assoc] using heq1.trans heq3.symm
      obtain ⟨hu13, _⟩ := List.append_inj happ (by omega)
      have hg02 : g 0 = g 2 := by
        rw [hx1_eq, hx3_eq, FlatWordSemiring.word_inj]; exact FreeSemigroup.toList_injective hu13
      rw [hg02, h3, add_self]

theorem pathSemiringFin4_not_satisfies_pathSepEq :
    ¬ SatisfiesEquation (PathSemiringFin 4) pathSepEq.2.1 pathSepEq.2.2 := by
  classical
  change ¬ SatisfiesEquation (PathSemiringFin 4) pathSepLHS pathSepRHS
  intro hsat
  let v : Fin 5 → PathSemiringFin 4 := fun
    | ⟨0, _⟩ => DirGraphSemiring.u ⟨0, by decide⟩ | ⟨1, _⟩ => DirGraphSemiring.u ⟨1, by decide⟩
    | ⟨2, _⟩ => DirGraphSemiring.u ⟨2, by decide⟩ | ⟨3, _⟩ => DirGraphSemiring.u ⟨3, by decide⟩
    | ⟨4, _⟩ => DirGraphSemiring.e
  have hv := hsat v; dsimp only [pathSepRHS, pathSepLHS] at hv
  simp only [realize_addTerm, realize_mulTerm, Term.realize_var] at hv
  have h03 : v 0 * v 4 * v 3 = DirGraphSemiring.infty := by
    change (DirGraphSemiring.u 0 : PathSemiringFin 4) * DirGraphSemiring.e *
      DirGraphSemiring.u 3 = DirGraphSemiring.infty
    rw [DirGraphSemiring.u_mul_e, DirGraphSemiring.p_mul_u]
    exact ite_eq_right_iff.mpr fun (h : 0 + 1 = 3) ↦ by omega
  have h01 : v 0 * v 4 * v 1 = DirGraphSemiring.omega :=
    DirGraphSemiring.mul_three_eq_omega_of_edge (rfl : pathEdgeFin 4 0 1)
  have h12 : v 1 * v 4 * v 2 = DirGraphSemiring.omega :=
    DirGraphSemiring.mul_three_eq_omega_of_edge (rfl : pathEdgeFin 4 1 2)
  have h23 : v 2 * v 4 * v 3 = DirGraphSemiring.omega :=
    DirGraphSemiring.mul_three_eq_omega_of_edge (rfl : pathEdgeFin 4 2 3)
  change v 0 * v 4 * v 1 + v 1 * v 4 * v 2 + v 2 * v 4 * v 3 =
    v 0 * v 4 * v 1 + v 1 * v 4 * v 2 + v 2 * v 4 * v 3 + v 0 * v 4 * v 3 at hv
  rw [h01, h12, h23, add_self, add_self, h03, ← pathSemiringFin_flatZero_eq 4, add_flatZero,
    pathSemiringFin_flatZero_eq 4] at hv
  cases hv

/-- **Proposition `prop:path-separation`**: `U ⊈ V_n` for all `n`. -/
theorem not_varietyU_subset_varietyV (n : ℕ) : ¬ (varietyU ⊆ varietyV n) := by
  intro hsub
  have hsat := (mem_variety_iff.mp (hsub (pathSemiringFin_mem_varietyU 4))) pathSepEq
    (satisfiesEquation_bundled_iff.mpr (mirrorWordFlat_satisfies_pathSepEq n))
  exact pathSemiringFin4_not_satisfies_pathSepEq (satisfiesEquation_bundled_iff.mp hsat)

end PathSeparation

end Papers.arxiv_2610_23478
