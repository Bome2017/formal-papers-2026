module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Papers.arxiv_2610_23478.ZeroExtension

import Papers.arxiv_2610_23478.W1EtaGraph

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
# Nonfinite Basability of `V(SR_6)` (§5.3 / Lyu–Ren–Yue Odd-Cycle Models)

Proves unconditionally under standard Lean axioms that `V(SR_6)` has infinite axiomatic rank
(`hasInfiniteAxiomaticRank_variety_sr6`) and is not finitely based
(`not_isFinitelyBasedClass_variety_sr6`) via the odd-cycle semirings `OddCycleEl m` (`O_{2m+1}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_23478
open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Odd-Cycle Semirings `OddCycleEl m` -/

/-- Adjacency relation on the odd cycle `Fin (2 * m + 1)`. -/
def cycleAdj (m : ℕ) (a b : Fin (2 * m + 1)) : Prop :=
  (a.1 + 1) % (2 * m + 1) = b.1 ∨ (b.1 + 1) % (2 * m + 1) = a.1
theorem cycleAdj_def (m : ℕ) (a b : Fin (2 * m + 1)) : cycleAdj m a b =
    ((a.1 + 1) % (2 * m + 1) = b.1 ∨ (b.1 + 1) % (2 * m + 1) = a.1) := rfl
@[simp] theorem cycleAdj_iff (m : ℕ) (a b : Fin (2 * m + 1)) : cycleAdj m a b ↔
    (a.1 + 1) % (2 * m + 1) = b.1 ∨ (b.1 + 1) % (2 * m + 1) = a.1 := Iff.rfl
theorem cycleAdj_symm {m : ℕ} {a b : Fin (2 * m + 1)} (h : cycleAdj m a b) : cycleAdj m b a :=
  Or.symm h
instance instDecidableRelCycleAdj (m : ℕ) : DecidableRel (cycleAdj m) := fun a b ↦
  inferInstanceAs (Decidable ((a.1 + 1) % (2 * m + 1) = b.1 ∨ (b.1 + 1) % (2 * m + 1) = a.1))
/-- Elements of the odd-cycle additively idempotent semiring `O_{2m+1}` on `Fin (2 * m + 1)`. -/
inductive OddCycleEl (m : ℕ) : Type
  | set (s : Finset (Fin (2 * m + 1))) (hs : s.Nonempty) | mid | top deriving DecidableEq

namespace OddCycleEl
instance instNonempty (m : ℕ) : Nonempty (OddCycleEl m) := ⟨.top⟩
theorem set_ext {m : ℕ} {s₁ s₂ : Finset (Fin (2 * m + 1))} {h₁ : s₁.Nonempty}
    {h₂ : s₂.Nonempty} (h : s₁ = s₂) : OddCycleEl.set s₁ h₁ = OddCycleEl.set s₂ h₂ := by
  subst h; rfl
instance instAdd (m : ℕ) : Add (OddCycleEl m) := ⟨fun
  | .set s₁ h₁, .set s₂ _ => .set (s₁ ∪ s₂) (h₁.mono Finset.subset_union_left)
  | .mid, .mid => .mid | _, _ => .top⟩
instance instMul (m : ℕ) : Mul (OddCycleEl m) := ⟨fun
  | .set s₁ _, .set s₂ _ => if ∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b then .mid else .top
  | _, _ => .top⟩
theorem mul_eq_mid_or_top {m : ℕ} (x y : OddCycleEl m) : x * y = .mid ∨ x * y = .top := by
  cases x <;> cases y <;> try exact Or.inr rfl
  change (if _ then OddCycleEl.mid else OddCycleEl.top) = OddCycleEl.mid ∨
    (if _ then OddCycleEl.mid else OddCycleEl.top) = OddCycleEl.top
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
private lemma ite_mid_pos {p : Prop} [Decidable p] {m : ℕ} (hp : p) :
    (if p then (OddCycleEl.mid : OddCycleEl m) else .top) = .mid := by split_ifs; rfl
private lemma ite_mid_neg {p : Prop} [Decidable p] {m : ℕ} (hp : ¬ p) :
    (if p then (OddCycleEl.mid : OddCycleEl m) else .top) = .top := by split_ifs; rfl
theorem mul_comm {m : ℕ} (a b : OddCycleEl m) : a * b = b * a := by
  cases a with
  | mid => cases b <;> rfl
  | top => cases b <;> rfl
  | set s₁ hs₁ =>
    cases b with
    | mid | top => rfl
    | set s₂ hs₂ =>
      change (if ∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b then OddCycleEl.mid else OddCycleEl.top) =
        if ∀ a ∈ s₂, ∀ b ∈ s₁, cycleAdj m a b then OddCycleEl.mid else OddCycleEl.top
      have heqv : (∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b) ↔
          (∀ a ∈ s₂, ∀ b ∈ s₁, cycleAdj m a b) :=
        ⟨fun h a ha b hb ↦ cycleAdj_symm (h b hb a ha),
         fun h a ha b hb ↦ cycleAdj_symm (h b hb a ha)⟩
      by_cases h₁ : ∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b
      · rw [ite_mid_pos h₁, ite_mid_pos (heqv.mp h₁)]
      · rw [ite_mid_neg h₁, ite_mid_neg (fun h ↦ h₁ (heqv.mpr h))]
theorem left_distrib_eq {m : ℕ} (a b c : OddCycleEl m) : a * (b + c) = a * b + a * c := by
  cases a with
  | mid => cases b <;> cases c <;> rfl
  | top => cases b <;> cases c <;> rfl
  | set s₁ hs₁ =>
    cases b with
    | mid => cases c <;> rfl
    | top => cases c <;> rfl
    | set s₂ hs₂ =>
      cases c with
      | mid | top =>
        rcases mul_eq_mid_or_top (.set s₁ hs₁) (.set s₂ hs₂) with h | h <;> rw [h] <;> rfl
      | set s₃ _ =>
        change (if ∀ a ∈ s₁, ∀ b ∈ s₂ ∪ s₃, cycleAdj m a b then OddCycleEl.mid
            else OddCycleEl.top) =
          (if ∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b then OddCycleEl.mid else OddCycleEl.top) +
            (if ∀ a ∈ s₁, ∀ b ∈ s₃, cycleAdj m a b then OddCycleEl.mid else OddCycleEl.top)
        by_cases h12 : ∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b <;>
          by_cases h13 : ∀ a ∈ s₁, ∀ b ∈ s₃, cycleAdj m a b
        · have h123 : ∀ a ∈ s₁, ∀ b ∈ s₂ ∪ s₃, cycleAdj m a b :=
            fun x hx y hy ↦ (Finset.mem_union.mp hy).elim (h12 x hx y) (h13 x hx y)
          rw [ite_mid_pos h123, ite_mid_pos h12, ite_mid_pos h13]; rfl
        · have h123 : ¬ ∀ a ∈ s₁, ∀ b ∈ s₂ ∪ s₃, cycleAdj m a b :=
            fun h ↦ h13 fun x hx y hy ↦ h x hx y (Finset.mem_union_right _ hy)
          rw [ite_mid_neg h123, ite_mid_pos h12, ite_mid_neg h13]; rfl
        · have h123 : ¬ ∀ a ∈ s₁, ∀ b ∈ s₂ ∪ s₃, cycleAdj m a b :=
            fun h ↦ h12 fun x hx y hy ↦ h x hx y (Finset.mem_union_left _ hy)
          rw [ite_mid_neg h123, ite_mid_neg h12, ite_mid_pos h13]; rfl
        · have h123 : ¬ ∀ a ∈ s₁, ∀ b ∈ s₂ ∪ s₃, cycleAdj m a b :=
            fun h ↦ h12 fun x hx y hy ↦ h x hx y (Finset.mem_union_left _ hy)
          rw [ite_mid_neg h123, ite_mid_neg h12, ite_mid_neg h13]; rfl
instance instAddIdempSemiring (m : ℕ) : AddIdempSemiring (OddCycleEl m) where
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact set_ext (Finset.union_assoc _ _ _)
  add_comm a b := by cases a <;> cases b <;> first | rfl | exact set_ext (Finset.union_comm _ _)
  add_self a := by cases a <;> first | rfl | exact set_ext (Finset.union_idempotent _)
  mul_assoc a b c := by rcases mul_eq_mid_or_top a b with h1 | h1 <;>
    rcases mul_eq_mid_or_top b c with h2 | h2 <;> rw [h1, h2] <;> cases a <;> cases c <;> rfl
  left_distrib := left_distrib_eq
  right_distrib a b c := by rw [mul_comm (a + b) c, left_distrib_eq, mul_comm c a, mul_comm c b]
theorem set_mul_set_eq_mid_iff {m : ℕ} (s₁ s₂ : Finset (Fin (2 * m + 1))) (h₁ : s₁.Nonempty)
    (h₂ : s₂.Nonempty) : OddCycleEl.set s₁ h₁ * OddCycleEl.set s₂ h₂ = OddCycleEl.mid ↔
      ∀ a ∈ s₁, ∀ b ∈ s₂, cycleAdj m a b := by
  change (if _ then OddCycleEl.mid else OddCycleEl.top) = OddCycleEl.mid ↔ _
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false (fun hc ↦ by cases hc) h]
end OddCycleEl

private lemma oddCycle_lift_ge_two {m : ℕ} {α : Type*} (v : α → OddCycleEl m)
    {w : FreeSemigroup α} (hw : 2 ≤ w.length) :
    FreeSemigroup.lift v w = .mid ∨ FreeSemigroup.lift v w = .top := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rw [FreeSemigroup.length_of] at hw; omega
  | ih2 _ _ _ => rw [FreeSemigroup.lift_of_mul]; exact OddCycleEl.mul_eq_mid_or_top _ _
private noncomputable def oddCycleRep {m : ℕ} : OddCycleEl m → Fin (2 * m + 1)
  | .set _ hs => Classical.choose hs | _ => 0

/-! ### Odd-Cycle Identities Separating `SR_6` from `O_{2m+1}` -/

/-- Summand `x_i * x_{(i+1) mod (2m+1)}` of the `(2m+1)`-cycle identity. -/
def oddCycleSummand (m : ℕ) (i : Fin (2 * m + 1)) : addIdempSemiring.Term (Fin (2 * m + 1)) :=
  mulTerm (.var i) (.var ⟨(i.1 + 1) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
/-- Left-hand side `∑_{i : Fin (2m+1)} x_i * x_{(i+1) mod (2m+1)}` of `oddCycleFinEq m`. -/
def oddCycleLHS (m : ℕ) : addIdempSemiring.Term (Fin (2 * m + 1)) := termListSum
  ((List.finRange (2 * m + 1)).map (oddCycleSummand m)) (by
    rw [← List.length_pos_iff_ne_nil, List.length_map, List.length_finRange]; omega)
/-- Right-hand side `x_0^3` of `oddCycleFinEq m`. -/
def oddCycleRHS (m : ℕ) : addIdempSemiring.Term (Fin (2 * m + 1)) := powSuccTerm (.var 0) 2
/-- The `(2m+1)`-variable odd-cycle identity `∑ x_i x_{i+1} ≈ x_0^3`. -/
def oddCycleFinEq (m : ℕ) : addIdempSemiring.FinEquation :=
  ⟨2 * m + 1, oddCycleLHS m, oddCycleRHS m⟩
theorem oddCycleFinEq_def (m : ℕ) :
    oddCycleFinEq m = ⟨2 * m + 1, oddCycleLHS m, oddCycleRHS m⟩ := rfl
private lemma realize_oddCycleLHS {S : Type*} [AddIdempSemiring S] (m : ℕ)
    (v : Fin (2 * m + 1) → S) :
    (oddCycleLHS m).realize v =
      listSum ((List.finRange (2 * m + 1)).map (fun i : Fin (2 * m + 1) ↦
        v i * v ⟨(i.1 + 1) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩))
        (by
          rw [← List.length_pos_iff_ne_nil, List.length_map, List.length_finRange]
          omega) := by
  rw [oddCycleLHS, realize_termListSum]; refine listSum_eq_of_eq (by
    rw [List.map_map]; exact List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, oddCycleSummand, realize_mulTerm, Term.realize_var]) _ _
private lemma listSum_mid_const {m : ℕ} :
    ∀ {l : List (OddCycleEl m)} (hl : l ≠ []), (∀ x ∈ l, x = .mid) → listSum l hl = .mid
  | [], hl, _ => (hl rfl).elim
  | [a], _, h => by rw [listSum_singleton, h a List.mem_cons_self]
  | a :: b :: t, _, h => by
    rw [listSum_cons_cons, h a List.mem_cons_self,
      listSum_mid_const (List.cons_ne_nil b t) fun x hx ↦ h x (List.mem_cons_of_mem a hx),
      add_self]
/-- `OddCycleEl m` refutes `oddCycleFinEq m`. -/
theorem oddCycleEl_not_satisfies_oddCycleFinEq (m : ℕ) :
    ¬ SatisfiesEquation (OddCycleEl m) (oddCycleFinEq m).2.1 (oddCycleFinEq m).2.2 := by
  intro hsat; let v : Fin (2 * m + 1) → OddCycleEl m :=
    fun i ↦ .set {i} (Finset.singleton_nonempty i)
  have hLHS : (oddCycleLHS m).realize v = OddCycleEl.mid := by
    rw [realize_oddCycleLHS]; refine listSum_mid_const _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (OddCycleEl.set_mul_set_eq_mid_iff _ _ _ _).mpr fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact Or.inl rfl
  have hv := hsat v; change (oddCycleLHS m).realize v = (oddCycleRHS m).realize v at hv
  rw [hLHS, oddCycleRHS, realize_powSuccTerm, Term.realize_var, powSucc_succ, powSucc_succ,
    powSucc_zero] at hv
  rcases OddCycleEl.mul_eq_mid_or_top (v 0) (v 0) with h | h <;> rw [h] at hv <;> cases hv
private lemma sr6_mul_eq_e1_or_e3 (a b : SR6) : a * b = SR6.e1 ∨ a * b = SR6.e3 := by
  simp only [SR6.mul_eq_mulOp, SR6.mulOp_def]
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
private lemma sr6_triple_mul (a b c : SR6) : a * b * c = SR6.e1 := by
  rcases sr6_mul_eq_e1_or_e3 a b with h | h <;> rw [h] <;>
    simp only [SR6.mul_eq_mulOp, SR6.mulOp_def]
private def sr6Side : SR6 → Option Bool
  | .e2 => some false | .e5 => some false | .e4 => some true | .e6 => some true | _ => none
private lemma sr6_mul_ne_e1_side {a b : SR6} (h : a * b ≠ SR6.e1) :
    a * b = SR6.e3 ∧ ∃ c : Bool, sr6Side a = some c ∧ sr6Side b = some (!c) := by
  simp only [SR6.mul_eq_mulOp, SR6.mulOp_def] at h ⊢; cases a <;> cases b <;>
    first | exact (h rfl).elim | exact ⟨rfl, false, rfl, rfl⟩ | exact ⟨rfl, true, rfl, rfl⟩
/-- `SR6` satisfies `oddCycleFinEq m` for all `m : ℕ`. -/
theorem sr6_satisfies_oddCycleFinEq (m : ℕ) :
    SatisfiesEquation SR6 (oddCycleFinEq m).2.1 (oddCycleFinEq m).2.2 := by
  change SatisfiesEquation SR6 (oddCycleLHS m) (oddCycleRHS m); intro v
  rw [oddCycleRHS, realize_powSuccTerm, Term.realize_var, powSucc_succ, powSucc_succ,
    powSucc_zero, sr6_triple_mul]; by_contra hne
  have hpair : ∀ i : Fin (2 * m + 1), v i * v ⟨(i.1 + 1) % (2 * m + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ ≠ SR6.e1 := fun i hi ↦ by
    apply hne; have hle : natLE SR6.e1 ((oddCycleLHS m).realize v) := by
      rw [realize_oddCycleLHS, ← hi]
      exact natLE_listSum_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    rw [natLE_iff, SR6.add_eq_addOp] at hle
    have htop : ∀ x : SR6, SR6.addOp SR6.e1 x = SR6.e1 := fun x ↦ by
      cases x <;> simp only [SR6.addOp_def]
    rw [htop] at hle; exact hle.symm
  let idx : ℕ → Fin (2 * m + 1) := fun k ↦ ⟨k % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  obtain ⟨_, c₀, hc₀, _⟩ := sr6_mul_ne_e1_side (hpair 0)
  have hwalk : ∀ k : ℕ, sr6Side (v (idx k)) = some (xor c₀ (decide (k % 2 = 1))) := fun k ↦ by
    induction k with
    | zero => rw [show idx 0 = 0 from Fin.ext (Nat.zero_mod _), hc₀]; cases c₀ <;> rfl
    | succ k ih =>
      obtain ⟨_, c, hck, hcn⟩ := sr6_mul_ne_e1_side (hpair (idx k))
      have hb : (!decide (k % 2 = 1)) = decide ((k + 1) % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [Nat.add_mod, h] <;> decide
      have hidx : idx (k + 1) = ⟨((idx k).1 + 1) % (2 * m + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
        Fin.ext (Nat.mod_add_mod k (2 * m + 1) 1).symm
      rw [hidx, hcn, Option.some.inj (hck.symm.trans ih), ← hb]
      cases c₀ <;> cases decide (k % 2 = 1) <;> rfl
  have hfin := hwalk (2 * m + 1); rw [show idx (2 * m + 1) = 0 from Fin.ext (Nat.mod_self _),
    hc₀, show (2 * m + 1) % 2 = 1 from by omega] at hfin; cases c₀ <;> cases Option.some.inj hfin

/-! ### Equational Characterization of `SR6` -/

private lemma sr6_eq_of_natLE_e3 {x : SR6} (h : natLE x SR6.e3) : x = SR6.e3 := by
  rw [natLE_iff, SR6.add_eq_addOp, SR6.addOp_def] at h; cases x <;> first | rfl | cases h
private lemma sr6_word_length_pos {α : Type*} (w : FreeSemigroup α) : 1 ≤ w.length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rw [FreeSemigroup.length_of]
  | ih2 _ _ ih => rw [FreeSemigroup.length_mul, FreeSemigroup.length_of]; omega
private lemma sr6_word_length_one_eq {α : Type*} (w : FreeSemigroup α) (hw : w.length = 1) :
    w = FreeSemigroup.of w.head := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ u _ =>
    have := sr6_word_length_pos u; rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hw
    omega
private lemma realize_le_two_const {S : Type*} [AddIdempSemiring S] {r : ℕ}
    {t : addIdempSemiring.Term (Fin r)} (hlen : ∀ w ∈ t.wordSupport, w.length ≤ 2)
    (g : Fin r → S) (c : S) (hL : ∀ z ∈ t.linearVars, g z = c)
    (hE : ∀ a b : Fin r, etaEdge₀ t a b → g a * g b = c) : t.realize g = c := by
  have hw : ∀ u ∈ t.wordSupport, FreeSemigroup.lift g u = c := fun u hu ↦ by
    have hu1 := sr6_word_length_pos u; rcases Nat.lt_or_eq_of_le (hlen u hu) with hlt | hlen2
    · rw [sr6_word_length_one_eq u (by omega), FreeSemigroup.lift_of]
      exact hL u.head ((Term.mem_linearVars_iff_of_mem_wordSupport t u.head).mpr
        (sr6_word_length_one_eq u (by omega) ▸ hu))
    · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin r, u = FreeSemigroup.of a * FreeSemigroup.of b := by
        induction u using FreeSemigroup.recOnMul with
        | ih1 _ => rw [FreeSemigroup.length_of] at hlen2; omega
        | ih2 a v _ =>
          rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen2
          have hv1 := sr6_word_length_one_eq v (by omega)
          exact ⟨a, v.head, congrArg (FreeSemigroup.of a * ·) hv1⟩
      rw [FreeSemigroup.lift_of_mul, FreeSemigroup.lift_of]
      exact hE a b ((etaEdge₀_def t a b).mpr ⟨_, hu, hlen2, by
        simp only [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.singleton_union]⟩)
  rw [realize_eq_finsetSum_wordSupport]; obtain ⟨w₀, hw₀⟩ := t.wordSupport_nonempty
  exact natLE_antisymm ((finsetSum_natLE_iff t.wordSupport_nonempty _).mpr fun w h ↦
    hw w h ▸ natLE_refl c) (hw w₀ hw₀ ▸ natLE_finsetSum t.wordSupport_nonempty _ hw₀)
private lemma sr6_wordSupport_eq_of_length_one {r : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin r)}
    (hsat : SatisfiesEquation SR6 t₁ t₂) (hlen : ∀ w ∈ t₁.wordSupport, w.length = 1) :
    t₂.wordSupport = t₁.wordSupport := by
  have he5_le : ∀ x : SR6, natLE x SR6.e5 → x = SR6.e5 := fun x h ↦ by
    rw [natLE_iff, SR6.add_eq_addOp, SR6.addOp_def] at h; cases x <;> first | rfl | cases h
  have hlen1 : ∀ {v : Fin r → SR6} {w : FreeSemigroup (Fin r)},
      FreeSemigroup.lift v w = SR6.e5 → w.length = 1 := fun {v w} hw ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 a => exact FreeSemigroup.length_of a
    | ih2 a u _ =>
      rw [FreeSemigroup.lift_of_mul] at hw
      rcases sr6_mul_eq_e1_or_e3 (v a) (FreeSemigroup.lift v u) with h | h <;> rw [h] at hw <;>
        cases hw
  have h_e5 : ∀ {u : addIdempSemiring.Term (Fin r)} {g : Fin r → SR6},
      (∀ w ∈ u.wordSupport, w.length = 1) → (∀ z ∈ u.linearVars, g z = SR6.e5) →
      u.realize g = SR6.e5 := fun hu hg ↦ realize_le_two_const (fun w hw ↦ le_trans (hu w hw).le
    (by omega)) _ _ hg fun _ _ hab ↦ by
      obtain ⟨w, hw, hw2, _⟩ := (etaEdge₀_def _ _ _).mp hab; have := hu w hw; omega
  let v₁ : Fin r → SR6 := fun i ↦ if i ∈ t₁.linearVars then SR6.e5 else SR6.e3
  have ht₁_v₁ : t₁.realize v₁ = SR6.e5 := h_e5 hlen fun z hz ↦ by simp [v₁, hz]
  have hsub₂₁ : t₂.wordSupport ⊆ t₁.wordSupport := fun w hw ↦ by
    have hwe5 : FreeSemigroup.lift v₁ w = SR6.e5 := he5_le _ (by
      have hle := natLE_finsetSum t₂.wordSupport_nonempty (FreeSemigroup.lift v₁) hw
      rwa [← realize_eq_finsetSum_wordSupport, ← hsat v₁, ht₁_v₁] at hle)
    have hw1' : w.length = 1 := hlen1 hwe5
    rw [sr6_word_length_one_eq w hw1'] at hwe5 ⊢
    rw [FreeSemigroup.lift_of] at hwe5
    exact (Term.mem_linearVars_iff_of_mem_wordSupport t₁ w.head).mp
      (by by_contra hnm; simp [v₁, hnm] at hwe5)
  refine Finset.Subset.antisymm hsub₂₁ fun w hw ↦ ?_
  have hw1 := hlen w hw; set a := w.head; by_contra hnw
  have hna2 : a ∉ t₂.linearVars := fun ha2 ↦ hnw ((sr6_word_length_one_eq w hw1).symm ▸
    (Term.mem_linearVars_iff_of_mem_wordSupport t₂ a).mp ha2)
  let v₂ : Fin r → SR6 := fun i ↦ if i = a then SR6.e3 else SR6.e5
  have ht₂_v₂ : t₂.realize v₂ = SR6.e5 := h_e5 (fun u hu ↦ hlen u (hsub₂₁ hu))
    fun z hz ↦ by simp [v₂, show z ≠ a from fun h ↦ hna2 (h ▸ hz)]
  have hae5 : v₂ a = SR6.e5 := he5_le _ (by
    have hle := natLE_finsetSum t₁.wordSupport_nonempty (FreeSemigroup.lift v₂) hw
    rwa [← realize_eq_finsetSum_wordSupport, hsat v₂, ht₂_v₂,
      sr6_word_length_one_eq w hw1, FreeSemigroup.lift_of] at hle)
  simp [v₂] at hae5
private lemma sr6_sub_of_color_e3 {r : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin r)}
    {color : Fin r → Bool} (hdisj : Disjoint t₁.linearVars (etaVerts t₁))
    (hlen₁ : ∀ w ∈ t₁.wordSupport, w.length ≤ 2)
    (hcol : ∀ a b, etaEdge₀ t₁ a b → color a ≠ color b) (hsat : SatisfiesEquation SR6 t₁ t₂) :
    (∀ w ∈ t₂.wordSupport, w.length ≤ 2) ∧ t₂.linearVars ⊆ t₁.linearVars ∧
      (∀ a b, etaEdge₀ t₂ a b → etaEdge₀ t₁ a b) := by
  let v₀ : Fin r → SR6 := fun z ↦ if z ∈ t₁.linearVars then SR6.e3 else
    if z ∈ etaVerts t₁ then (if color z then SR6.e6 else SR6.e5) else SR6.e1
  have hedge0 : ∀ {a b : Fin r}, etaEdge₀ t₁ a b →
      (v₀ a = SR6.e5 ∧ v₀ b = SR6.e6) ∨ (v₀ a = SR6.e6 ∧ v₀ b = SR6.e5) := fun {a b} hab ↦ by
    have ⟨haV, hbV⟩ := etaVerts_of_edge hab
    have haL := Finset.disjoint_right.mp hdisj haV; have hbL := Finset.disjoint_right.mp hdisj hbV
    cases hca : color a <;> cases hcb : color b
    · exact (hcol a b hab (hca.trans hcb.symm)).elim
    · exact Or.inl ⟨by simp [v₀, haL, haV, hca], by simp [v₀, hbL, hbV, hcb]⟩
    · exact Or.inr ⟨by simp [v₀, haL, haV, hca], by simp [v₀, hbL, hbV, hcb]⟩
    · exact (hcol a b hab (hca.trans hcb.symm)).elim
  have ht₁_v₀ : t₁.realize v₀ = SR6.e3 := realize_le_two_const hlen₁ v₀ SR6.e3
    (fun z hz ↦ by simp [v₀, hz]) fun a b hab ↦ by rcases hedge0 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [ha, hb, SR6.mul_eq_mulOp, SR6.mulOp_def]
  have hw3 : ∀ w ∈ t₂.wordSupport, FreeSemigroup.lift v₀ w = SR6.e3 := fun w hw ↦
    sr6_eq_of_natLE_e3 (by rw [← (hsat v₀).symm.trans ht₁_v₀, realize_eq_finsetSum_wordSupport]
                           exact natLE_finsetSum t₂.wordSupport_nonempty _ hw)
  have hlen₂ : ∀ w ∈ t₂.wordSupport, w.length ≤ 2 := fun w hw ↦ by
    by_contra hlt; have he1 := hw3 w hw
    induction w using FreeSemigroup.recOnMul with
    | ih1 _ => rw [FreeSemigroup.length_of] at hlt; omega
    | ih2 _ u _ =>
      induction u using FreeSemigroup.recOnMul with
      | ih1 _ =>
        rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, FreeSemigroup.length_of] at hlt
        omega
      | ih2 _ _ _ =>
        rw [FreeSemigroup.lift_of_mul, FreeSemigroup.lift_of_mul, ← mul_assoc,
          sr6_triple_mul] at he1
        cases he1
  have hlin₂₁ : t₂.linearVars ⊆ t₁.linearVars := fun z hz ↦ by
    have hvz := (FreeSemigroup.lift_of v₀ z).symm.trans
      (hw3 _ ((Term.mem_linearVars_iff_of_mem_wordSupport t₂ z).mp hz))
    by_contra hnz; dsimp only [v₀] at hvz; simp only [hnz, ↓reduceIte] at hvz
    split_ifs at hvz
  have hside : ∀ {x y : Fin r}, etaEdge₀ t₂ x y →
      v₀ x = SR6.e5 → v₀ y = SR6.e6 → etaEdge₀ t₁ x y := fun {x y} hxy hx5 hy6 ↦ by
    by_contra hno; have hne : x ≠ y := fun h ↦ by rw [h, hy6] at hx5; cases hx5
    let g : Fin r → SR6 := fun z ↦ if z = x then SR6.e2 else if z = y then SR6.e4 else v₀ z
    have hstep : ∀ {u v : Fin r}, etaEdge₀ t₁ u v → v₀ u = SR6.e5 → v₀ v = SR6.e6 →
        g u * g v = SR6.e3 := fun {u v} huv hu5 hv6 ↦ by
      have huy : u ≠ y := fun h ↦ by rw [h, hy6] at hu5; cases hu5
      have hvx : v ≠ x := fun h ↦ by rw [h, hx5] at hv6; cases hv6
      rw [(show g u = if u = x then SR6.e2 else SR6.e5 by simp [g, huy, hu5]),
        (show g v = if v = y then SR6.e4 else SR6.e6 by simp [g, hvx, hv6])]
      by_cases hu : u = x <;> by_cases hv : v = y
      · exact (hno (hu ▸ hv ▸ huv)).elim
      · simp [hu, hv, SR6.mul_eq_mulOp, SR6.mulOp_def]
      · simp [hu, hv, SR6.mul_eq_mulOp, SR6.mulOp_def]
      · simp [hu, hv, SR6.mul_eq_mulOp, SR6.mulOp_def]
    have ht₁_g : t₁.realize g = SR6.e3 := realize_le_two_const hlen₁ g SR6.e3
      (fun z hz ↦ by simp [g, show z ≠ x from fun h ↦ by simp [v₀, h ▸ hz] at hx5,
        show z ≠ y from fun h ↦ by simp [v₀, h ▸ hz] at hy6, v₀, hz]) fun a b hab ↦ by
      rcases hedge0 hab with ⟨ha5, hb6⟩ | ⟨ha6, hb5⟩
      · exact hstep hab ha5 hb6
      · rw [SR6.mul_comm]; exact hstep (etaEdge₀_symm t₁ hab) hb5 ha6
    obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq SR6.mul_comm g hxy
    have hmul : SR6.e2 * SR6.e4 = SR6.e3 := by
      rw [← show g x = SR6.e2 by simp [g], ← show g y = SR6.e4 by simp [g, hne.symm], ← hwv]
      exact sr6_eq_of_natLE_e3 (by rw [← (hsat g).symm.trans ht₁_g,
        realize_eq_finsetSum_wordSupport]; exact natLE_finsetSum t₂.wordSupport_nonempty _ hw)
    simp only [SR6.mul_eq_mulOp, SR6.mulOp_def] at hmul; cases hmul
  refine ⟨hlen₂, hlin₂₁, fun a b hab ↦ ?_⟩
  obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq SR6.mul_comm v₀ hab
  have hmul : v₀ a * v₀ b = SR6.e3 := hwv.symm.trans (hw3 w hw)
  have hmem : ∀ z, v₀ z = SR6.e3 ∨ v₀ z = SR6.e5 ∨ v₀ z = SR6.e6 ∨ v₀ z = SR6.e1 := fun z ↦ by
    dsimp only [v₀]; split_ifs <;> simp
  rcases hmem a with ha | ha | ha | ha <;> rcases hmem b with hb | hb | hb | hb <;>
    (rw [ha, hb] at hmul; simp only [SR6.mul_eq_mulOp, SR6.mulOp_def] at hmul; cases hmul)
  · exact hside hab ha hb
  · exact etaEdge₀_symm t₁ (hside (etaEdge₀_symm t₂ hab) hb ha)

/-! ### Cycle-Walk Obstruction, Bipartite Coloring, and Local Inclusion -/

private inductive VWalk {α : Type*} (R : α → α → Prop) : α → α → List α → Prop
  | refl (x : α) : VWalk R x x []
  | step {x y z : α} {t : List α} : R x y → VWalk R y z t → VWalk R x z (x :: t)
private lemma no_odd_closed_walk {m r : ℕ} (hr : r ≤ 2 * m) {R : Fin r → Fin r → Prop}
    {p : Fin r → Fin (2 * m + 1)} (hp : ∀ u v, R u v → cycleAdj m (p u) (p v)) :
    ∀ x : Fin r, ¬ WalkParity R true x x := fun x hx ↦ by
  have htrans : ∀ {x y z : Fin r} {l₁ l₂ : List (Fin r)}, VWalk R x y l₁ → VWalk R y z l₂ →
      VWalk R x z (l₁ ++ l₂) := fun h₁ h₂ ↦ by
    induction h₁ with
    | refl => exact h₂
    | step hxy _ ih => exact .step hxy (ih h₂)
  have hsplit : ∀ {l₁ l₂ : List (Fin r)} {x y z : Fin r}, VWalk R x z (l₁ ++ y :: l₂) →
      VWalk R x y l₁ ∧ VWalk R y z (y :: l₂) := fun {l₁} ↦ by
    induction l₁ with
    | nil =>
      intro _ _ _ _ hw
      cases hw with
      | step h₁ h₂ => exact ⟨.refl _, .step h₁ h₂⟩
    | cons _ _ ih =>
      intro _ _ _ _ hw
      cases hw with
      | step h₁ h₂ => obtain ⟨a, b⟩ := ih h₂; exact ⟨.step h₁ a, b⟩
  have hdup : ∀ {s : List (Fin r)}, ¬ s.Nodup → ∃ l₁ z l₂ l₃, s = l₁ ++ z :: l₂ ++ z :: l₃ := by
    intro s
    induction s with
    | nil => intro h; exact (h List.nodup_nil).elim
    | cons a t ih =>
      intro h; rw [List.nodup_cons] at h; by_cases hat : a ∈ t
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hat; exact ⟨[], a, l₂, l₃, rfl⟩
      · obtain ⟨l₁, z, l₂, l₃, rfl⟩ := ih (fun ht ↦ h ⟨hat, ht⟩); exact ⟨a :: l₁, z, l₂, l₃, rfl⟩
  have hadj : ∀ {a b : Fin (2 * m + 1)}, cycleAdj m a b → ∃ d : ℤ,
      (d = 1 ∨ d = -1) ∧ ((2 * m + 1 : ℕ) : ℤ) ∣ (((b.1 : ℤ) - (a.1 : ℤ)) - d) := by
    have hs : ∀ x y : Fin (2 * m + 1), (x.1 + 1) % (2 * m + 1) = y.1 →
        ((2 * m + 1 : ℕ) : ℤ) ∣ (((y.1 : ℤ) - (x.1 : ℤ)) - 1) := fun x y hxy ↦ by
      by_cases h : x.1 + 1 < 2 * m + 1
      · rw [Nat.mod_eq_of_lt h] at hxy
        exact ⟨0, by rw [← hxy]; simp only [Nat.cast_add, Nat.cast_one, mul_zero]; omega⟩
      · have he : x.1 + 1 = 2 * m + 1 := by omega
        rw [he, Nat.mod_self] at hxy
        exact ⟨-1, by rw [← hxy]; simp only [Nat.cast_zero]; omega⟩
    rintro a b (h1 | h2); · exact ⟨1, Or.inl rfl, hs a b h1⟩
    · obtain ⟨q, hq⟩ := hs b a h2; exact ⟨-1, Or.inr rfl, ⟨-q, by rw [mul_neg, ← hq]; omega⟩⟩
  have hto : ∀ {b : Bool} {x y : Fin r}, WalkParity R b x y →
      ∃ l : List (Fin r), VWalk R x y l ∧ decide (l.length % 2 = 1) = b := fun hw ↦ by
    induction hw with
    | refl a => exact ⟨[], .refl a, rfl⟩
    | @step _ a _ _ hac _ ih =>
      obtain ⟨l, hl, hpar⟩ := ih; refine ⟨a :: l, .step hac hl, ?_⟩; rw [List.length_cons, ← hpar]
      rcases Nat.mod_two_eq_zero_or_one l.length with h0 | h0 <;> rw [Nat.add_mod, h0] <;> decide
  have hsum : ∀ {x z : Fin r} {l : List (Fin r)}, VWalk R x z l → ∃ s : ℤ,
      (-(l.length : ℤ) ≤ s ∧ s ≤ l.length) ∧ (2 : ℤ) ∣ (s - l.length) ∧
      ((2 * m + 1 : ℕ) : ℤ) ∣ (((p z).1 : ℤ) - (p x).1 - s) := fun hw ↦ by
    induction hw with
    | refl => exact ⟨0, by simp, dvd_zero _, by simp⟩
    | @step a y c t hay _ ih =>
      obtain ⟨d, hd1, hd_dvd⟩ := hadj (hp a y hay); obtain ⟨s', ⟨hle1, hle2⟩, ⟨q, hq⟩, hmod⟩ := ih
      have hlen : ((a :: t).length : ℤ) = 1 + t.length := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
      have hm : ((2 * m + 1 : ℕ) : ℤ) ∣ (((p c).1 : ℤ) - (p a).1 - (d + s')) := by
        rw [show ((p c).1 : ℤ) - (p a).1 - (d + s') = (((p c).1 : ℤ) - (p y).1 - s') +
          (((p y).1 : ℤ) - (p a).1 - d) from by omega]; exact Int.dvd_add hmod hd_dvd
      rcases hd1 with rfl | rfl
      · exact ⟨1 + s', ⟨by omega, by omega⟩, ⟨q, by rw [hlen]; omega⟩, hm⟩
      · exact ⟨-1 + s', ⟨by omega, by omega⟩, ⟨q - 1, by rw [hlen]; omega⟩, hm⟩
  obtain ⟨l, hw0, hpar⟩ := hto hx
  have hmain : ∀ k : ℕ, ∀ x : Fin r, ∀ l : List (Fin r), l.length = k →
      l.length % 2 = 1 → VWalk R x x l → False := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x l hlen hodd hw; by_cases hle : l.length ≤ 2 * m
      · obtain ⟨s, ⟨hle1, hle2⟩, ⟨q, hq⟩, hmod⟩ := hsum hw
        rw [sub_self, zero_sub, dvd_neg] at hmod
        have hs0 : s = 0 := by
          by_contra h0
          exact absurd
            (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.ofNat_dvd_left.mp hmod)) (by omega)
        omega
      · obtain ⟨l₁, z, l₂, l₃, rfl⟩ := hdup fun hl ↦
          hle (le_trans hl.length_le_card (by rw [Fintype.card_fin]; exact hr))
        rw [List.append_assoc] at hw
        obtain ⟨hwA, hwBC⟩ := hsplit hw; obtain ⟨hwB, hwC⟩ := hsplit (l₁ := z :: l₂) hwBC
        have hlens : (z :: l₂).length < k ∧ (l₁ ++ z :: l₃).length < k ∧
            (z :: l₂).length + (l₁ ++ z :: l₃).length = (l₁ ++ z :: l₂ ++ z :: l₃).length := by
          rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
        rcases Nat.mod_two_eq_zero_or_one (z :: l₂).length with h1e | h1o
        · exact ih (l₁ ++ z :: l₃).length hlens.2.1 x _ rfl (by omega) (htrans hwA hwC)
        · exact ih (z :: l₂).length hlens.1 z _ rfl h1o hwB
  exact hmain l.length x l rfl (of_decide_eq_true hpar) hw0
private lemma bipartite_coloring_of_no_odd_loop {r : ℕ} {R : Fin r → Fin r → Prop}
    (hsym : ∀ ⦃a b : Fin r⦄, R a b → R b a) (hloop : ∀ x : Fin r, ¬ WalkParity R true x x) :
    ∃ color : Fin r → Bool, ∀ a b : Fin r, R a b → color a ≠ color b := by
  classical
  let comp (x : Fin r) : Finset (Fin r) :=
    Finset.univ.filter fun y ↦ ∃ b : Bool, WalkParity R b x y
  have hself : ∀ x, x ∈ comp x := fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, false, .refl x⟩
  let root (x : Fin r) : Fin r := (comp x).min' ⟨x, hself x⟩
  have hcomp : ∀ {a b : Fin r}, R a b → comp a = comp b := fun hab ↦ by
    ext y; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, h⟩ ↦ ⟨!c, Bool.true_xor c ▸ walkParity_trans (.step (hsym hab) (.refl _)) h⟩,
      fun ⟨c, h⟩ ↦ ⟨!c, Bool.true_xor c ▸ walkParity_trans (.step hab (.refl _)) h⟩⟩
  refine ⟨fun x ↦ decide (WalkParity R true (root x) x), fun a b hab ↦ ?_⟩
  have hroot : root a = root b := le_antisymm (Finset.min'_le _ _ (hcomp hab ▸
    Finset.min'_mem _ _)) (Finset.min'_le _ _ (hcomp (hsym hab) ▸ Finset.min'_mem _ _))
  have hmem := Finset.min'_mem (comp a) ⟨a, hself a⟩
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨b₀, hwa⟩ := hmem
  have hrb : WalkParity R (!b₀) (root a) b :=
    Bool.xor_true b₀ ▸ walkParity_trans (walkParity_symm hsym hwa) (.step hab (.refl b))
  have hcol : ∀ z c, WalkParity R c (root a) z → decide (WalkParity R true (root a) z) = c
    | z, false, h => decide_eq_false fun ht ↦ hloop z (walkParity_trans (walkParity_symm hsym h) ht)
    | _, true, h => decide_eq_true h
  dsimp only
  rw [hcol a b₀ (walkParity_symm hsym hwa), ← hroot, hcol b (!b₀) hrb]; cases b₀ <;> decide
private lemma oddCycleEl_realize_eq_of_ne_top {m r : ℕ} (hr : r ≤ 2 * m)
    {t₁ t₂ : addIdempSemiring.Term (Fin r)} (hsat : SatisfiesEquation SR6 t₁ t₂)
    (f : Fin r → OddCycleEl m) (hnt : t₁.realize f ≠ OddCycleEl.top) :
    t₁.realize f = t₂.realize f := by
  have hle_all : ∀ w ∈ t₁.wordSupport, natLE (FreeSemigroup.lift f w) (t₁.realize f) :=
    fun w hw ↦ by
      rw [realize_eq_finsetSum_wordSupport]; exact natLE_finsetSum t₁.wordSupport_nonempty _ hw
  have hcases : ∀ y : OddCycleEl m, t₁.realize f = y →
      t₁.realize f = .top ∨ (∃ s hs, t₁.realize f = .set s hs) ∨ t₁.realize f = .mid
    | .top, h => .inl h | .set s hs, h => .inr (.inl ⟨s, hs, h⟩) | .mid, h => .inr (.inr h)
  rcases hcases _ rfl with hval | ⟨s, hs, hval⟩ | hval
  · exact (hnt hval).elim
  · have hlen : ∀ w ∈ t₁.wordSupport, w.length = 1 := fun w hw ↦ by
      have hle := hval ▸ hle_all w hw; rw [natLE_iff] at hle; by_contra hne1
      have := sr6_word_length_pos w
      rcases oddCycle_lift_ge_two f (by omega : 2 ≤ w.length) with h | h <;> rw [h] at hle <;>
        cases hle
    exact realize_eq_of_wordSupport_eq (sr6_wordSupport_eq_of_length_one hsat hlen).symm f
  · have hw_mid : ∀ w ∈ t₁.wordSupport, FreeSemigroup.lift f w = OddCycleEl.mid := fun w hw ↦ by
      have hle := hval ▸ hle_all w hw; rw [natLE_iff] at hle
      have h : ∀ {x : OddCycleEl m}, x + .mid = .mid → x = .mid
        | .mid, _ => rfl | .set _ _, h | .top, h => by cases h
      exact h hle
    have hlen : ∀ w ∈ t₁.wordSupport, w.length ≤ 2 := fun w hw ↦ by
      by_contra hlt; have ht := hw_mid w hw
      induction w using FreeSemigroup.recOnMul with
      | ih1 _ => rw [FreeSemigroup.length_of] at hlt; omega
      | ih2 a u _ =>
        have hu : 2 ≤ u.length := by
          rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlt; omega
        rw [FreeSemigroup.lift_of_mul] at ht
        rcases oddCycle_lift_ge_two f hu with h | h <;> rw [h] at ht
        · have hfa : f a * OddCycleEl.mid = OddCycleEl.top := by cases f a <;> rfl
          rw [hfa] at ht; cases ht
        · have hfa : f a * OddCycleEl.top = OddCycleEl.top := by cases f a <;> rfl
          rw [hfa] at ht; cases ht
    have hlin : ∀ z ∈ t₁.linearVars, f z = OddCycleEl.mid := fun z hz ↦
      (FreeSemigroup.lift_of f z).symm.trans
        (hw_mid _ ((Term.mem_linearVars_iff_of_mem_wordSupport t₁ z).mp hz))
    have hedge : ∀ a b : Fin r, etaEdge₀ t₁ a b → (∃ s₁ h₁, f a = .set s₁ h₁) ∧
        f a * f b = OddCycleEl.mid ∧ cycleAdj m (oddCycleRep (f a)) (oddCycleRep (f b)) := by
      intro a b hab; obtain ⟨w, hw, hwv⟩ := etaEdge₀_lift_eq OddCycleEl.mul_comm f hab
      have hm : f a * f b = OddCycleEl.mid := hwv.symm.trans (hw_mid w hw)
      have hel : ∀ {x y : OddCycleEl m}, x * y = .mid → (∃ s h, x = .set s h) ∧
          cycleAdj m (oddCycleRep x) (oddCycleRep y) := fun {x y} hxy ↦ by
        cases x <;> cases y <;> try cases hxy
        rename_i s₁ h₁ s₂ h₂; exact ⟨⟨s₁, h₁, rfl⟩, (OddCycleEl.set_mul_set_eq_mid_iff
          s₁ s₂ h₁ h₂).mp hxy _ (Classical.choose_spec h₁) _ (Classical.choose_spec h₂)⟩
      exact ⟨(hel hm).1, hm, (hel hm).2⟩
    have hdisj : Disjoint t₁.linearVars (etaVerts t₁) := Finset.disjoint_left.mpr fun z hzL hzV ↦ by
      obtain ⟨y, hzy⟩ := (etaVerts_mem_iff t₁ z).mp hzV
      obtain ⟨⟨_, _, hfz⟩, _⟩ := hedge z y hzy; rw [hlin z hzL] at hfz; cases hfz
    obtain ⟨color, hcol⟩ := bipartite_coloring_of_no_odd_loop (etaEdge₀_symm t₁)
      (no_odd_closed_walk hr fun u v huv ↦ (hedge u v huv).2.2)
    obtain ⟨hlen₂, hlin₂₁, hedge₂₁⟩ := sr6_sub_of_color_e3 hdisj hlen hcol hsat
    exact hval.trans (realize_le_two_const hlen₂ f OddCycleEl.mid (fun z hz ↦ hlin z (hlin₂₁ hz))
      fun a b hab ↦ (hedge a b (hedge₂₁ a b hab)).2.1).symm

/-- `V(SR_6)` has infinite axiomatic rank (`HasInfiniteAxiomaticRank`). -/
theorem hasInfiniteAxiomaticRank_variety_sr6 :
    HasInfiniteAxiomaticRank (AddIdempSemiring.variety SR6) := by
  rintro ⟨k, E, hEk, hEbasis⟩; let m := max 1 k
  have hSR : bundled SR6 ∈ AddIdempSemiring.variety SR6 := by
    rw [AddIdempSemiring.variety_def]; exact subset_classHSP _ (Set.mem_singleton _)
  have hmod : ∀ e ∈ E, SatisfiesEquation (OddCycleEl m) e.2.1 e.2.2 := fun e he f ↦ by
    have hs := mem_finEquationalTheory_iff.mp (hEbasis.1 he) (bundled SR6) hSR
    have hr : e.1 ≤ 2 * m := le_trans (hEk e he) (by omega)
    by_cases h1 : e.2.1.realize f = OddCycleEl.top
    · by_cases h2 : e.2.2.realize f = OddCycleEl.top
      · exact h1.trans h2.symm
      · exact (oddCycleEl_realize_eq_of_ne_top hr hs.symm f h2).symm
    · exact oddCycleEl_realize_eq_of_ne_top hr hs f h1
  have hmem : oddCycleFinEq m ∈ finEquationalTheory (AddIdempSemiring.variety SR6) := by
    rw [mem_finEquationalTheory_iff]
    exact fun A hA ↦ (mem_variety_iff.mp hA) (oddCycleFinEq m) (sr6_satisfies_oddCycleFinEq m)
  exact oddCycleEl_not_satisfies_oddCycleFinEq m ((hEbasis.2 _ hmem).sound hmod)

/-- `V(SR_6)` is not finitely based, unconditionally under standard Lean axioms. -/
theorem not_isFinitelyBasedClass_variety_sr6 :
    ¬ FirstOrder.Language.IsFinitelyBasedClass (AddIdempSemiring.variety AddIdempSemiring.SR6) :=
  not_isFinitelyBasedClass_of_hasInfiniteAxiomaticRank
    (isEquationalVariety_variety SR6) hasInfiniteAxiomaticRank_variety_sr6

end Papers.arxiv_2610_23478
