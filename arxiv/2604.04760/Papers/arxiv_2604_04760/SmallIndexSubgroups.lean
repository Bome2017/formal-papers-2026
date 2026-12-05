module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04760.PermSupport

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Index Subgroups of `Sym_n` (Dixon–Mortimer Theorem 5.2B)

Unconditional proof under standard Lean axioms of Dixon–Mortimer Theorem 5.2B: for `|α| > 8` and
`1 ≤ k` with `4 * k ≤ |α| + 3`, every subgroup `H ≤ Sym(α)` with `H.index < C(|α|, k)` admits a
subset `S ⊆ α` with `|S| < k` such that `Alt(α \ S) ≤ H ≤ Stab(S)`.
-/

public section

namespace Papers.arxiv_2604_04760

section SmallIndexSubgroups

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem choose_le_choose_of_le_half {n a b : ℕ} (hb : b ≤ n / 2) (hab : a ≤ b) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hac ih =>
    have hstep := Nat.choose_succ_right_eq n c
    have hle : c + 1 ≤ n - c := by omega
    have hmul : Nat.choose n c * (c + 1) ≤ Nat.choose n (c + 1) * (c + 1) := by
      rw [hstep]
      exact Nat.mul_le_mul_left _ hle
    exact le_trans (ih (by omega)) (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos c))

/-! ### Imprimitive Wreath-Product Index Bound -/

/-- The wreath product index identity:
`(a * b)! = ((a!)^b * b!) * ∏ j ∈ Ico 1 b, C((j + 1) * a - 1, a - 1)`. -/
private theorem factorial_mul_eq_wreath_mul_prod (a : ℕ) (ha : 1 ≤ a) :
    ∀ b : ℕ, (a * b).factorial =
      a.factorial ^ b * b.factorial *
        ∏ j ∈ Finset.Ico 1 b, Nat.choose ((j + 1) * a - 1) (a - 1) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hb : b = 0
    · subst hb; simp
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      have hico : Finset.Ico 1 (b + 1) = insert b (Finset.Ico 1 b) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.prod_insert (by simp)]
      have hch : Nat.choose ((b + 1) * a) a * a.factorial * (a * b).factorial =
          (a * (b + 1)).factorial := by
        have hle : a ≤ (b + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos b)
        have hsub : (b + 1) * a - a = a * b := by
          have : (b + 1) * a = a * b + a := by ring
          omega
        have h1 := Nat.choose_mul_factorial_mul_factorial hle
        rw [hsub] at h1
        conv_rhs at h1 => rw [mul_comm]
        exact h1
      have hch2 : Nat.choose ((b + 1) * a) a = (b + 1) * Nat.choose ((b + 1) * a - 1) (a - 1) := by
        have h1 := Nat.add_one_mul_choose_eq ((b + 1) * a - 1) (a - 1)
        have hpos1 : 1 ≤ (b + 1) * a := Nat.mul_pos (Nat.succ_pos b) ha
        rw [Nat.sub_add_cancel hpos1, Nat.sub_add_cancel ha] at h1
        have h2 : a * ((b + 1) * Nat.choose ((b + 1) * a - 1) (a - 1)) =
            a * Nat.choose ((b + 1) * a) a := by linarith
        exact (Nat.eq_of_mul_eq_mul_left ha h2).symm
      rw [← hch, hch2, ih, pow_succ, Nat.factorial_succ]
      ring

/-- Arithmetic lower bound for imprimitive groups: for `a ≥ 2, b ≥ 2, a * b ≥ 8`,
`(a * b)! ≥ ((a!)^b * b!) * C(a * b, (a * b + 3) / 4)`. -/
private theorem wreath_index_ge_choose {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 8 ≤ a * b) :
    Nat.choose (a * b) ((a * b + 3) / 4) * (a.factorial ^ b * b.factorial) ≤ (a * b).factorial := by
  rw [factorial_mul_eq_wreath_mul_prod a (by omega) b, mul_comm (Nat.choose _ _)]
  apply Nat.mul_le_mul_left
  by_cases hb2 : b = 2
  · subst hb2
    have ha4 : 4 ≤ a := by omega
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.prod_singleton]
    by_cases ha9 : a < 9
    · interval_cases a <;> decide
    · have ha9' : 9 ≤ a := by omega
      set k := (a * 2 + 3) / 4
      have h1 : 2 * Nat.choose (2 * a - 1) (a - 1) = Nat.choose (2 * a) a := by
        have h := Nat.add_one_mul_choose_eq (2 * a - 1) (a - 1)
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
        have h' : a * (2 * Nat.choose (2 * a - 1) (a - 1)) = a * Nat.choose (2 * a) a := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) h'
      have hstep := Nat.choose_succ_right_eq (2 * a) k
      have hratio : 2 * (k + 1) ≤ 2 * a - k := by omega
      have h2k : 2 * Nat.choose (2 * a) k ≤ Nat.choose (2 * a) (k + 1) := by
        have hmul : (2 * Nat.choose (2 * a) k) * (k + 1) ≤
            Nat.choose (2 * a) (k + 1) * (k + 1) := by
          rw [hstep]
          calc 2 * Nat.choose (2 * a) k * (k + 1)
              = Nat.choose (2 * a) k * (2 * (k + 1)) := by ring
            _ ≤ Nat.choose (2 * a) k * (2 * a - k) := Nat.mul_le_mul_left _ hratio
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
      have hle_mid : Nat.choose (2 * a) (k + 1) ≤ Nat.choose (2 * a) a :=
        choose_le_choose_of_le_half (by omega) (by omega)
      have hcomm : a * 2 = 2 * a := mul_comm a 2
      change Nat.choose (a * 2) k ≤ Nat.choose (2 * a - 1) (a - 1)
      rw [hcomm]
      omega
  · by_cases hb3 : b = 3
    · subst hb3
      have ha3 : 3 ≤ a := by omega
      have hico : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hico, Finset.prod_pair (by decide)]
      by_cases ha3eq : a = 3
      · subst ha3eq; decide
      · have ha4 : 4 ≤ a := by omega
        have hle_k : (a * 3 + 3) / 4 ≤ a - 1 := by omega
        have hmono : Nat.choose (a * 3) ((a * 3 + 3) / 4) ≤ Nat.choose (a * 3) (a - 1) :=
          choose_le_choose_of_le_half (by omega) hle_k
        have hch1 : Nat.choose (3 * a) (a - 1) ≤ 2 * Nat.choose (3 * a - 1) (a - 1) := by
          have h1 := Nat.choose_mul_succ_eq (3 * a - 1) (a - 1)
          rw [Nat.sub_add_cancel (by omega)] at h1
          have hsub : 3 * a - (a - 1) = 2 * a + 1 := by omega
          rw [hsub] at h1
          nlinarith
        have hch2 : 2 ≤ Nat.choose (2 * a - 1) (a - 1) := by
          calc 2 ≤ 2 * a - 1 := by omega
            _ = Nat.choose (2 * a - 1) 1 := (Nat.choose_one_right _).symm
            _ ≤ Nat.choose (2 * a - 1) (a - 1) :=
              choose_le_choose_of_le_half (by omega) (by omega)
        have hcomm : a * 3 = 3 * a := mul_comm a 3
        rw [hcomm] at hmono
        calc Nat.choose (a * 3) ((a * 3 + 3) / 4)
            ≤ Nat.choose (3 * a) (a - 1) := by rwa [hcomm]
          _ ≤ 2 * Nat.choose (3 * a - 1) (a - 1) := hch1
          _ ≤ Nat.choose (2 * a - 1) (a - 1) * Nat.choose (3 * a - 1) (a - 1) :=
              Nat.mul_le_mul_right _ hch2
    · have hb4 : 4 ≤ b := by omega
      have hchoose_le : Nat.choose (a * b) ((a * b + 3) / 4) ≤ 2 ^ (a * b) := by
        calc Nat.choose (a * b) ((a * b + 3) / 4)
            ≤ ∑ i ∈ Finset.range (a * b + 1), Nat.choose (a * b) i :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_range.mpr (by omega))
          _ = 2 ^ (a * b) := Nat.sum_range_choose (a * b)
      have hch_pow : ∀ k r : ℕ, 1 ≤ k → k ^ r ≤ Nat.choose (k * (r + 1) - 1) r := by
        intro k r hk
        induction r with
        | zero => simp
        | succ r ih =>
          have hstep := Nat.add_one_mul_choose_eq (k * (r + 2) - 2) r
          have hpos : 2 ≤ k * (r + 2) := by nlinarith
          have hsub : k * (r + 2) - 2 + 1 = k * (r + 2) - 1 := by omega
          rw [hsub] at hstep
          have hge : k * (r + 1) - 1 ≤ k * (r + 2) - 2 := by
            have : k * (r + 2) = k * (r + 1) + k := by ring
            omega
          have hmono := Nat.choose_le_choose r hge
          have hmul : k ^ (r + 1) * (r + 1) ≤
              Nat.choose (k * (r + 2) - 1) (r + 1) * (r + 1) := by
            rw [← hstep, pow_succ]
            have hcoef : k * (r + 1) ≤ k * (r + 2) - 1 := by
              have : k * (r + 2) = k * (r + 1) + k := by ring
              omega
            calc k ^ r * k * (r + 1) = k ^ r * (k * (r + 1)) := by ring
              _ ≤ Nat.choose (k * (r + 1) - 1) r * (k * (r + 2) - 1) :=
                  Nat.mul_le_mul ih hcoef
              _ ≤ Nat.choose (k * (r + 2) - 2) r * (k * (r + 2) - 1) :=
                  Nat.mul_le_mul_right _ hmono
              _ = (k * (r + 2) - 1) * Nat.choose (k * (r + 2) - 2) r := mul_comm _ _
          exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)
      by_cases ha2 : a = 2
      · subst ha2
        by_cases hb12 : b < 12
        · interval_cases b <;> decide
        · have hb12' : 12 ≤ b := by omega
          have hprod_ge : 2 ^ (2 * b) ≤ ∏ j ∈ Finset.Ico 1 b, Nat.choose ((j + 1) * 2 - 1) 1 := by
            clear hchoose_le hb hab hb2 hb3 hb4 hb12
            induction b with
            | zero => omega
            | succ b ih =>
              by_cases hb_eq : b = 11
              · subst hb_eq; decide
              · have hb12'' : 12 ≤ b := by omega
                have hico : Finset.Ico 1 (b + 1) = insert b (Finset.Ico 1 b) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hico, Finset.prod_insert (by simp)]
                have hstep : 4 ≤ Nat.choose ((b + 1) * 2 - 1) 1 := by
                  rw [Nat.choose_one_right]; omega
                have hpow : 2 ^ (2 * (b + 1)) = 4 * 2 ^ (2 * b) := by
                  have : 2 * (b + 1) = 2 * b + 2 := by ring
                  rw [this, pow_add]; ring
                rw [hpow]
                exact Nat.mul_le_mul hstep (ih hb12'')
          exact le_trans hchoose_le hprod_ge
      · have ha3 : 3 ≤ a := by omega
        have hprod_ge : 2 ^ (a * b) ≤
            ∏ j ∈ Finset.Ico 1 b, Nat.choose ((j + 1) * a - 1) (a - 1) := by
          clear hchoose_le hb hab hb2 hb3
          induction b with
          | zero => omega
          | succ b ih =>
            by_cases hb_eq : b = 3
            · subst hb_eq
              have hico : Finset.Ico 1 4 = {1, 2, 3} := by decide
              rw [hico, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
              by_cases ha8 : a < 8
              · interval_cases a <;> decide
              · have h1 := hch_pow 2 (a - 1) (by omega)
                have h2 := hch_pow 3 (a - 1) (by omega)
                have h3 := hch_pow 4 (a - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega)] at h1 h2 h3
                have h24 : 2 ^ (a * 4) ≤ 24 ^ (a - 1) := by
                  have h16 : 2 ^ (a * 4) = 16 ^ a := by
                    rw [mul_comm, pow_mul]; norm_num
                  rw [h16]
                  have ha8' : 8 ≤ a := by omega
                  clear h1 h2 h3 h16 hico hb4 ha ha2 ha3 ha8 ih hch_pow
                  induction a with
                  | zero => omega
                  | succ a ih_a =>
                    by_cases ha8eq : a = 7
                    · subst ha8eq; decide
                    · have hprev := ih_a (by omega)
                      have hsub : a + 1 - 1 = (a - 1) + 1 := by omega
                      rw [hsub, pow_succ, pow_succ]
                      exact Nat.mul_le_mul hprev (by decide)
                calc 2 ^ (a * 4) ≤ 24 ^ (a - 1) := h24
                  _ = 2 ^ (a - 1) * (3 ^ (a - 1) * 4 ^ (a - 1)) := by
                      rw [← mul_pow, ← mul_pow]; norm_num
                  _ ≤ Nat.choose ((1 + 1) * a - 1) (a - 1) *
                        (Nat.choose ((2 + 1) * a - 1) (a - 1) *
                          Nat.choose ((3 + 1) * a - 1) (a - 1)) :=
                      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
            · have hb4' : 4 ≤ b := by omega
              have hico : Finset.Ico 1 (b + 1) = insert b (Finset.Ico 1 b) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hico, Finset.prod_insert (by simp)]
              have hstep : 2 ^ a ≤ Nat.choose ((b + 1) * a - 1) (a - 1) := by
                have h1 := hch_pow (b + 1) (a - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega)] at h1
                have h4 : 4 ^ (a - 1) ≤ (b + 1) ^ (a - 1) := Nat.pow_le_pow_left (by omega) _
                have h2a : 2 ^ a ≤ 4 ^ (a - 1) := by
                  have h4eq : 4 ^ (a - 1) = 2 ^ (2 * (a - 1)) := by
                    rw [pow_mul]; norm_num
                  rw [h4eq]
                  exact Nat.pow_le_pow_right (by omega) (by omega)
                exact le_trans (le_trans h2a h4) h1
              have hpow : 2 ^ (a * (b + 1)) = 2 ^ a * 2 ^ (a * b) := by
                rw [mul_add, mul_one, add_comm, pow_add]
              rw [hpow]
              exact Nat.mul_le_mul hstep (ih hb4')
        exact le_trans hchoose_le hprod_ge

open scoped Pointwise in
omit [DecidableEq α] in
/-- Index lower bound for any transitive imprimitive subgroup `H ≤ Sym(α)` (with `|α| = a * b`,
`a, b ≥ 2`): `H.index * ((a!)^b * b!) ≥ (a * b)!`. -/
private theorem imprimitive_index_bound {H : Subgroup (Equiv.Perm α)}
    (htrans : MulAction.IsPretransitive H α) (hnprim : ¬ MulAction.IsPreprimitive H α) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = Fintype.card α ∧
      (Fintype.card α).factorial ≤ H.index * (a.factorial ^ b * b.factorial) := by
  classical
  have hex_block : ∃ B : Set α, MulAction.IsBlock H B ∧ ¬ MulAction.IsTrivialBlock B := by
    by_contra hall
    push Not at hall
    exact hnprim ⟨fun hB ↦ hall _ hB⟩
  rcases hex_block with ⟨B, hB, hBnontriv⟩
  have hBne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hBnontriv
    left
    rw [h]
    exact Set.subsingleton_empty
  have hBnsub : ¬ B.Subsingleton := fun hs ↦ hBnontriv (Or.inl hs)
  have hBne_univ : B ≠ Set.univ := fun hu ↦ hBnontriv (Or.inr hu)
  have ha2 : 2 ≤ B.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    by_contra h
    have hle1 : B.toFinset.card ≤ 1 := by omega
    apply hBnsub
    intro x hx y hy
    exact Finset.card_le_one.mp hle1 x (Set.mem_toFinset.mpr hx) y (Set.mem_toFinset.mpr hy)
  have hmul_eq : B.ncard * (MulAction.orbit H B).ncard = Fintype.card α := by
    have h1 := hB.ncard_block_mul_ncard_orbit_eq hBne
    rwa [Nat.card_eq_fintype_card] at h1
  have hb2 : 2 ≤ (MulAction.orbit H B).ncard := by
    by_contra h
    have hpos : 0 < (MulAction.orbit H B).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.card_pos.mpr ⟨B, Set.mem_toFinset.mpr (MulAction.mem_orbit_self B)⟩
    have h1 : (MulAction.orbit H B).ncard = 1 := by omega
    rw [h1, mul_one] at hmul_eq
    have hfin : B.toFinset.card = Fintype.card α := by
      rw [← Set.ncard_eq_toFinset_card']
      exact hmul_eq
    have huniv : B.toFinset = Finset.univ := Finset.eq_univ_of_card _ hfin
    apply hBne_univ
    ext x
    have hx : x ∈ B.toFinset := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  set a := B.ncard
  set b := (MulAction.orbit H B).ncard
  refine ⟨a, b, ha2, hb2, hmul_eq, ?_⟩
  let ℬ := MulAction.orbit H B
  have : Fintype ℬ := Fintype.ofFinite _
  have : ∀ O : ℬ, Fintype O.1 := fun _ ↦ Fintype.ofFinite _
  have hcard_O : ∀ O : ℬ, Fintype.card O.1 = a := by
    rintro ⟨O, hO⟩
    rcases MulAction.mem_orbit_iff.mp hO with ⟨g, rfl⟩
    have hnc : (g • B).ncard = B.ncard := by
      change (g.1 '' B).ncard = B.ncard
      exact Set.ncard_image_of_injective B g.1.injective
    have hfin : (g • B).toFinset.card = Nat.card ↥(g • B) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Set.mem_toFinset
    rw [← Nat.card_eq_fintype_card]
    dsimp only
    rw [← hfin, ← Set.ncard_eq_toFinset_card']
    exact hnc
  let φ : (O : ℬ) → O.1 ≃ Fin a := fun O ↦ Fintype.equivFinOfCardEq (hcard_O O)
  let actBlk : H → Equiv.Perm ℬ := fun h ↦
    { toFun := fun O ↦ ⟨h • O.1, by
        rcases MulAction.mem_orbit_iff.mp O.2 with ⟨g, hg⟩
        exact ⟨h * g, by dsimp only; rw [mul_smul, hg]⟩⟩
      invFun := fun O ↦ ⟨h⁻¹ • O.1, by
        rcases MulAction.mem_orbit_iff.mp O.2 with ⟨g, hg⟩
        exact ⟨h⁻¹ * g, by dsimp only; rw [mul_smul, hg]⟩⟩
      left_inv := fun O ↦ Subtype.ext (inv_smul_smul h O.1)
      right_inv := fun O ↦ Subtype.ext (smul_inv_smul h O.1) }
  let actIn : H → (O : ℬ) → Equiv.Perm (Fin a) := fun h O ↦
    let eO : O.1 ≃ (actBlk h O).1 :=
      { toFun := fun x ↦ ⟨h • x.1, Set.smul_mem_smul_set x.2⟩
        invFun := fun y ↦ ⟨h⁻¹ • y.1, by
          rcases y.2 with ⟨z, hz, hzy⟩
          have : h⁻¹ • y.1 = z := by rw [← hzy, inv_smul_smul]
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext (inv_smul_smul h x.1)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul h y.1) }
    (φ O).symm.trans (eO.trans (φ (actBlk h O)))
  have hinj : Function.Injective (fun h : H ↦ (actBlk h, actIn h)) := by
    intro h₁ h₂ heq
    have hblk : actBlk h₁ = actBlk h₂ := congrArg Prod.fst heq
    have hin : actIn h₁ = actIn h₂ := congrArg Prod.snd heq
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    rcases hBne with ⟨b₀, hb₀⟩
    rcases MulAction.exists_smul_eq H b₀ x with ⟨g, hgx⟩
    let O : ℬ := ⟨g • B, ⟨g, rfl⟩⟩
    have hxO : x ∈ O.1 := ⟨b₀, hb₀, hgx⟩
    have h1 := congrArg (fun f : (O : ℬ) → Equiv.Perm (Fin a) ↦ f O (φ O ⟨x, hxO⟩)) hin
    have hOeq : actBlk h₁ O = actBlk h₂ O := congrArg (fun p : Equiv.Perm ℬ ↦ p O) hblk
    have h2 : φ (actBlk h₁ O) ⟨h₁ • x, Set.smul_mem_smul_set hxO⟩ =
        φ (actBlk h₂ O) ⟨h₂ • x, Set.smul_mem_smul_set hxO⟩ := by
      simpa [actIn] using h1
    have haux : ∀ (O₁ O₂ : ℬ) (_ : O₁ = O₂) (p₁ : h₁ • x ∈ O₁.1) (p₂ : h₂ • x ∈ O₂.1),
        φ O₁ ⟨h₁ • x, p₁⟩ = φ O₂ ⟨h₂ • x, p₂⟩ → h₁ • x = h₂ • x := by
      rintro O₁ _ rfl p₁ p₂ hφ
      exact congrArg Subtype.val ((φ O₁).injective hφ)
    exact haux (actBlk h₁ O) (actBlk h₂ O) hOeq _ _ h2
  have : Fintype H := Fintype.ofFinite _
  have hcard_H : Fintype.card H ≤ a.factorial ^ b * b.factorial := by
    have h1 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_pi] at h1
    have hcard_B : Fintype.card ℬ = b := by
      rw [← Nat.card_eq_fintype_card]
      simp [ℬ, b, Set.ncard_def]
    simp only [Fintype.card_perm, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      hcard_B] at h1
    linarith
  have hlag : Fintype.card H * H.index = (Fintype.card α).factorial := by
    have h1 := Subgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm] at h1
    exact h1
  calc (Fintype.card α).factorial = Fintype.card H * H.index := hlag.symm
    _ = H.index * Fintype.card H := mul_comm _ _
    _ ≤ H.index * (a.factorial ^ b * b.factorial) := Nat.mul_le_mul_left _ hcard_H

/-! ### Dixon–Mortimer Theorem 5.2B -/

private theorem alternatingGroup_le_of_transitive_of_index_lt {H : Subgroup (Equiv.Perm α)}
    (htrans : MulAction.IsPretransitive H α)
    (hbound :
      (9 ≤ Fintype.card α ∧ H.index < Nat.choose (Fintype.card α) ((Fintype.card α + 3) / 4)) ∨
      ((Fintype.card α = 7 ∨ Fintype.card α = 8) ∧ H.index < 24)) :
    alternatingGroup α ≤ H := by
  by_contra hnotalt
  by_cases hprim : MulAction.IsPreprimitive H α
  · rcases bochert_index_ge_of_ge_seven hprim hnotalt with
      ⟨h41, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17_40⟩
    rcases hbound with ⟨hge9, hlt⟩ | ⟨h78, hlt⟩
    · by_cases h41' : 41 ≤ Fintype.card α
      · have := h41 _ rfl h41' ((Fintype.card α + 3) / 4); omega
      · by_cases h17' : 17 ≤ Fintype.card α
        · have := h17_40 _ rfl h17' (by omega); omega
        · have hle16 : Fintype.card α ≤ 16 := by omega
          set n := Fintype.card α with hn_eq
          interval_cases n
          · have h1 := h9 rfl; have h2 : Nat.choose 9 ((9 + 3) / 4) = 84 := (by decide); omega
          · have h1 := h10 rfl; have h2 : Nat.choose 10 ((10 + 3) / 4) = 120 := (by decide); omega
          · have h1 := h11 rfl; have h2 : Nat.choose 11 ((11 + 3) / 4) = 165 := (by decide); omega
          · have h1 := h12 rfl; have h2 : Nat.choose 12 ((12 + 3) / 4) = 220 := (by decide); omega
          · have h1 := h13 rfl; have h2 : Nat.choose 13 ((13 + 3) / 4) = 715 := (by decide); omega
          · have h1 := h14 rfl; have h2 : Nat.choose 14 ((14 + 3) / 4) = 1001 := (by decide); omega
          · have h1 := h15 rfl; have h2 : Nat.choose 15 ((15 + 3) / 4) = 1365 := (by decide); omega
          · have h1 := h16 rfl; have h2 : Nat.choose 16 ((16 + 3) / 4) = 1820 := (by decide); omega
    · rcases h78 with h7eq | h8eq
      · have := h7 h7eq; omega
      · have := h8 h8eq; omega
  · rcases imprimitive_index_bound htrans hprim with ⟨a, b, ha, hb, hab, hfact⟩
    have hpos : 0 < a.factorial ^ b * b.factorial :=
      Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
    rcases hbound with ⟨hge9, hlt⟩ | ⟨h78, hlt⟩
    · have hw := wreath_index_ge_choose ha hb (by omega)
      rw [hab] at hw
      have hge := Nat.le_of_mul_le_mul_right (le_trans hw hfact) hpos
      omega
    · rcases h78 with h7eq | h8eq
      · have ha_le : a ≤ 7 := by nlinarith
        interval_cases a <;> omega
      · have hw := wreath_index_ge_choose ha hb (by omega)
        rw [hab, h8eq] at hw
        rw [h8eq] at hfact
        have hge := Nat.le_of_mul_le_mul_right (le_trans hw hfact) hpos
        have hc8 : Nat.choose 8 ((8 + 3) / 4) = 28 := by decide
        omega

omit [DecidableEq α] in
/-- The index of `setwiseStab S` in `Sym(α)` equals `C(|α|, |S|)`. -/
theorem index_setwiseStab (S : Finset α) :
    (setwiseStab S).index = Nat.choose (Fintype.card α) S.card := by
  classical
  have : Fintype (setwiseStab S) := Fintype.ofFinite _
  let rS : setwiseStab S → Equiv.Perm { x : α // x ∈ S } := fun σ ↦
    { toFun := fun x ↦ ⟨σ.1 x.1, (mem_setwiseStab.mp σ.2 x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨σ.1⁻¹ x.1, (mem_setwiseStab.mp ((setwiseStab S).inv_mem σ.2) x.1).mpr x.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  let rSc : setwiseStab S → Equiv.Perm { x : α // x ∉ S } := fun σ ↦
    { toFun := fun x ↦ ⟨σ.1 x.1, mt (mem_setwiseStab.mp σ.2 x.1).mp x.2⟩
      invFun := fun x ↦
        ⟨σ.1⁻¹ x.1, mt (mem_setwiseStab.mp ((setwiseStab S).inv_mem σ.2) x.1).mp x.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hcard_setwise : Fintype.card (setwiseStab S) =
      S.card.factorial * (Fintype.card α - S.card).factorial := by
    let e : setwiseStab S ≃ Equiv.Perm { x : α // x ∈ S } × Equiv.Perm { x : α // x ∉ S } :=
      { toFun := fun σ ↦ (rS σ, rSc σ)
        invFun := fun ⟨τ₁, τ₂⟩ ↦
          ⟨Equiv.Perm.ofSubtype τ₁ * Equiv.Perm.ofSubtype τ₂, by
            rw [mem_setwiseStab]
            intro a
            by_cases ha : a ∈ S
            · have h2 : Equiv.Perm.ofSubtype τ₂ a = a :=
                Equiv.Perm.ofSubtype_apply_of_not_mem τ₂ (not_not.mpr ha)
              change Equiv.Perm.ofSubtype τ₁ (Equiv.Perm.ofSubtype τ₂ a) ∈ S ↔ a ∈ S
              rw [h2, Equiv.Perm.ofSubtype_apply_of_mem τ₁ ha]
              exact ⟨fun _ ↦ ha, fun _ ↦ (τ₁ ⟨a, ha⟩).2⟩
            · have h2 : Equiv.Perm.ofSubtype τ₂ a = (τ₂ ⟨a, ha⟩).1 :=
                Equiv.Perm.ofSubtype_apply_of_mem τ₂ ha
              have h1 : Equiv.Perm.ofSubtype τ₁ (τ₂ ⟨a, ha⟩).1 = (τ₂ ⟨a, ha⟩).1 :=
                Equiv.Perm.ofSubtype_apply_of_not_mem τ₁ (τ₂ ⟨a, ha⟩).2
              change Equiv.Perm.ofSubtype τ₁ (Equiv.Perm.ofSubtype τ₂ a) ∈ S ↔ a ∈ S
              rw [h2, h1]
              exact ⟨fun h ↦ absurd h (τ₂ ⟨a, ha⟩).2, fun h ↦ absurd h ha⟩⟩
        left_inv := fun σ ↦ by
          apply Subtype.ext
          apply Equiv.Perm.ext
          intro a
          by_cases ha : a ∈ S
          · change Equiv.Perm.ofSubtype (rS σ) (Equiv.Perm.ofSubtype (rSc σ) a) = σ.1 a
            rw [Equiv.Perm.ofSubtype_apply_of_not_mem (rSc σ) (not_not.mpr ha),
              Equiv.Perm.ofSubtype_apply_of_mem (rS σ) ha]
            rfl
          · change Equiv.Perm.ofSubtype (rS σ) (Equiv.Perm.ofSubtype (rSc σ) a) = σ.1 a
            rw [Equiv.Perm.ofSubtype_apply_of_mem (rSc σ) ha]
            change Equiv.Perm.ofSubtype (rS σ) (σ.1 a) = σ.1 a
            rw [Equiv.Perm.ofSubtype_apply_of_not_mem (rS σ)
              (mt (mem_setwiseStab.mp σ.2 a).mp ha)]
        right_inv := fun ⟨τ₁, τ₂⟩ ↦ by
          apply Prod.ext <;> (ext ⟨a, ha⟩; dsimp only [rS, rSc])
          · change (Equiv.Perm.ofSubtype τ₁ * Equiv.Perm.ofSubtype τ₂) a = (τ₁ ⟨a, ha⟩).1
            rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ₂ (not_not.mpr ha),
              Equiv.Perm.ofSubtype_apply_of_mem τ₁ ha]
          · change (Equiv.Perm.ofSubtype τ₁ * Equiv.Perm.ofSubtype τ₂) a = (τ₂ ⟨a, ha⟩).1
            rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ₂ ha,
              Equiv.Perm.ofSubtype_apply_of_not_mem τ₁ (τ₂ ⟨a, ha⟩).2] }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_coe]
    have hc : Fintype.card { x : α // x ∉ S } = Fintype.card α - S.card := by
      have h1 : Fintype.card { x : α // x ∉ S } = Sᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩,
          fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Finset.card_compl]
    rw [hc]
  have hlag := Subgroup.card_mul_index (setwiseStab S)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, hcard_setwise] at hlag
  have hch := Nat.choose_mul_factorial_mul_factorial (Finset.card_le_univ S)
  have hpos : 0 < S.card.factorial * (Fintype.card α - S.card).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul : S.card.factorial * (Fintype.card α - S.card).factorial * (setwiseStab S).index =
      S.card.factorial * (Fintype.card α - S.card).factorial *
        Nat.choose (Fintype.card α) S.card := by
    rw [hlag, ← hch]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

omit [DecidableEq α] in
/-- If `H ≤ setwiseStab S`, then `C(|α|, |S|) ≤ H.index`. -/
theorem choose_le_index_of_le_setwiseStab {H : Subgroup (Equiv.Perm α)} {S : Finset α}
    (hH : H ≤ setwiseStab S) : Nat.choose (Fintype.card α) S.card ≤ H.index := by
  rw [← index_setwiseStab S]
  have hmul := Subgroup.relIndex_mul_index hH
  have hpos : 0 < H.relIndex (setwiseStab S) := by
    have : 0 < H.index := by
      have : Fintype (Equiv.Perm α ⧸ H) := Fintype.ofFinite _
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    by_contra h0
    have hz : H.relIndex (setwiseStab S) = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at hmul
    omega
  calc (setwiseStab S).index = 1 * (setwiseStab S).index := (one_mul _).symm
    _ ≤ H.relIndex (setwiseStab S) * (setwiseStab S).index := Nat.mul_le_mul_right _ hpos
    _ = H.index := hmul

/-- Dixon–Mortimer Theorem 5.2B (for `|α| > 8` and `1 ≤ k ≤ ⌈|α|/4⌉`):
if `H ≤ Sym(α)` has index `H.index < C(|α|, k)`, then there exists a subset `S ⊆ α` with
`|S| < k` such that `Alt(α \ S) ≤ H ≤ Stab(S)`. -/
theorem exists_alt_le_of_index_lt_choose {H : Subgroup (Equiv.Perm α)} {k : ℕ}
    (hn : 8 < Fintype.card α) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Fintype.card α + 3)
    (hidx : H.index < Nat.choose (Fintype.card α) k) :
    ∃ S : Finset α, S.card < k ∧ altPointwiseStab S ≤ H ∧ H ≤ setwiseStab S := by
  classical
  set n := Fintype.card α with hn_eq
  have hkle : k ≤ (n + 3) / 4 := by omega
  have hchoose_le : Nat.choose n k ≤ Nat.choose n ((n + 3) / 4) :=
    choose_le_choose_of_le_half (by omega) hkle
  by_cases htrans : MulAction.IsPretransitive H α
  · refine ⟨∅, by simp; omega, ?_, by intro π _; rw [mem_setwiseStab]; intro a; simp⟩
    have halt : alternatingGroup α ≤ H :=
      alternatingGroup_le_of_transitive_of_index_lt htrans
        (Or.inl ⟨by omega, lt_of_lt_of_le hidx hchoose_le⟩)
    intro π hπ
    exact halt (mem_altPointwiseStab_iff.mp hπ).2
  · have horb_inv : ∀ x : α, H ≤ setwiseStab (MulAction.orbit H x).toFinset := by
      intro x g hg
      rw [mem_setwiseStab]
      intro a
      simp only [Set.mem_toFinset, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨h, hh⟩
        change h.1 x = g a at hh
        exact ⟨⟨g, hg⟩⁻¹ * h, by
          change (g⁻¹ * h.1) x = a
          rw [Equiv.Perm.mul_apply, hh, Equiv.Perm.inv_def, g.symm_apply_apply]⟩
      · rintro ⟨h, rfl⟩
        exact ⟨⟨g, hg⟩ * h, rfl⟩
    have hinv_extreme : ∀ S : Finset α, H ≤ setwiseStab S → S.card < k ∨ n - k < S.card := by
      intro S hS
      have hge := choose_le_index_of_le_setwiseStab hS
      rw [← hn_eq] at hge
      by_contra hmid
      push Not at hmid
      rcases hmid with ⟨hge_k, hle_nk⟩
      have hch_ge : Nat.choose n k ≤ Nat.choose n S.card := by
        by_cases hhalf : S.card ≤ n / 2
        · exact choose_le_choose_of_le_half (by omega) hge_k
        · rw [← Nat.choose_symm (Finset.card_le_univ S)]
          exact choose_le_choose_of_le_half (by omega) (by omega)
      omega
    have hex_large : ∃ x : α, n - k < (MulAction.orbit H x).toFinset.card := by
      by_contra hno
      push Not at hno
      have hall_small : ∀ x : α, (MulAction.orbit H x).toFinset.card < k := by
        intro x
        rcases hinv_extreme (MulAction.orbit H x).toFinset (horb_inv x) with hlt | hgt
        · exact hlt
        · exact absurd hgt (not_lt.mpr (hno x))
      let P : Finset α → Prop := fun S ↦ H ≤ setwiseStab S ∧ S.card < k
      have hP0 : ∃ S : Finset α, P S :=
        ⟨∅, fun _ _ ↦ mem_setwiseStab.mpr (fun _ ↦ by simp), by simp; omega⟩
      have hex_max : ∃ S : Finset α, P S ∧ ∀ T : Finset α, P T → T.card ≤ S.card := by
        let M := Finset.univ.filter P
        have hMne : M.Nonempty := by
          rcases hP0 with ⟨S, hS⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
        rcases Finset.exists_max_image M Finset.card hMne with ⟨S, hSM, hSmax⟩
        exact ⟨S, (Finset.mem_filter.mp hSM).2, fun T hT ↦
          hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
      rcases hex_max with ⟨S, ⟨hSinv, hSlt⟩, hSmax⟩
      have hex_x : ∃ x : α, x ∉ S := by
        by_contra hall
        push Not at hall
        have huniv : S = Finset.univ := Finset.eq_univ_of_forall hall
        rw [huniv, Finset.card_univ] at hSlt
        omega
      rcases hex_x with ⟨x, hx⟩
      let O := (MulAction.orbit H x).toFinset
      have hdisj : Disjoint S O := by
        rw [Finset.disjoint_left]
        intro y hyS hyO
        rcases MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hyO) with ⟨g, rfl⟩
        exact hx ((mem_setwiseStab.mp (hSinv g.2) x).mp hyS)
      have hunion_inv : H ≤ setwiseStab (S ∪ O) := by
        intro g hg
        rw [mem_setwiseStab]
        intro a
        simp only [Finset.mem_union]
        exact or_congr (mem_setwiseStab.mp (hSinv hg) a) (mem_setwiseStab.mp (horb_inv x hg) a)
      have hunion_card : (S ∪ O).card = S.card + O.card := Finset.card_union_of_disjoint hdisj
      have hOpos : 1 ≤ O.card :=
        Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr (MulAction.mem_orbit_self x)⟩
      have hnot_small : ¬ (S ∪ O).card < k := fun hlt ↦ by
        have hle := hSmax (S ∪ O) ⟨hunion_inv, hlt⟩
        omega
      rcases hinv_extreme (S ∪ O) hunion_inv with hlt | hgt
      · exact hnot_small hlt
      · have hOlt : O.card < k := hall_small x
        omega
    rcases hex_large with ⟨x₀, hx₀⟩
    let L : Finset α := (MulAction.orbit H x₀).toFinset
    let S : Finset α := Lᶜ
    have hLgt : n - k < L.card := hx₀
    have hL_inv : H ≤ setwiseStab L := horb_inv x₀
    have hS_inv : H ≤ setwiseStab S := by
      intro g hg
      rw [mem_setwiseStab]
      intro a
      simp only [S, Finset.mem_compl]
      exact not_congr (mem_setwiseStab.mp (hL_inv hg) a)
    have hScard_lt : S.card < k := by
      have : S.card = n - L.card := Finset.card_compl L
      omega
    have hScard_pos : 1 ≤ S.card := by
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hLu : L = Finset.univ := by
        ext a
        have : a ∉ S := by simp [hSe]
        simpa [S] using this
      apply htrans
      refine ⟨fun a b ↦ ?_⟩
      have haL : a ∈ L := by rw [hLu]; exact Finset.mem_univ a
      have hbL : b ∈ L := by rw [hLu]; exact Finset.mem_univ b
      have ha : a ∈ MulAction.orbit H x₀ := Set.mem_toFinset.mp haL
      have hb : b ∈ MulAction.orbit H x₀ := Set.mem_toFinset.mp hbL
      rcases MulAction.mem_orbit_iff.mp ha with ⟨g₁, rfl⟩
      rcases MulAction.mem_orbit_iff.mp hb with ⟨g₂, rfl⟩
      exact ⟨g₂ * g₁⁻¹, by simp [mul_smul]⟩
    let φL : setwiseStab S →* Equiv.Perm { x : α // x ∈ L } :=
      { toFun := fun σ ↦
          { toFun := fun x ↦ ⟨σ.1 x.1, by
              have h1 := (mem_setwiseStab.mp σ.2 x.1).not
              have hxS : x.1 ∉ S := by simp [S, x.2]
              have h2 : σ.1 x.1 ∉ S := h1.mpr hxS
              simpa [S] using h2⟩
            invFun := fun x ↦ ⟨σ.1⁻¹ x.1, by
              have h1 := (mem_setwiseStab.mp ((setwiseStab S).inv_mem σ.2) x.1).not
              have hxS : x.1 ∉ S := by simp [S, x.2]
              have h2 : σ.1⁻¹ x.1 ∉ S := h1.mpr hxS
              simpa [S] using h2⟩
            left_inv := fun x ↦ Subtype.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) }
        map_one' := by ext ⟨x, hx⟩; rfl
        map_mul' := fun σ τ ↦ by ext ⟨x, hx⟩; rfl }
    let φS : setwiseStab S →* Equiv.Perm { x : α // x ∈ S } :=
      { toFun := fun σ ↦
          { toFun := fun x ↦ ⟨σ.1 x.1, (mem_setwiseStab.mp σ.2 x.1).mpr x.2⟩
            invFun := fun x ↦
              ⟨σ.1⁻¹ x.1, (mem_setwiseStab.mp ((setwiseStab S).inv_mem σ.2) x.1).mpr x.2⟩
            left_inv := fun x ↦ Subtype.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) }
        map_one' := by ext ⟨x, hx⟩; rfl
        map_mul' := fun σ τ ↦ by ext ⟨x, hx⟩; rfl }
    have hφL_surj : Function.Surjective φL := by
      intro τ
      refine ⟨⟨Equiv.Perm.ofSubtype τ, ?_⟩, ?_⟩
      · rw [mem_setwiseStab]
        intro a
        by_cases ha : a ∈ L
        · rw [Equiv.Perm.ofSubtype_apply_of_mem τ ha]
          simp [S, ha, (τ ⟨a, ha⟩).2]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ ha]
      · ext ⟨a, ha⟩
        exact Equiv.Perm.ofSubtype_apply_of_mem τ ha
    let H' : Subgroup (setwiseStab S) := H.comap (setwiseStab S).subtype
    let HL : Subgroup (Equiv.Perm { x : α // x ∈ L }) := H'.map φL
    have hHL_trans : MulAction.IsPretransitive HL { x : α // x ∈ L } := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
      rcases MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp ha) with ⟨g₁, rfl⟩
      rcases MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hb) with ⟨g₂, rfl⟩
      let g : setwiseStab S := ⟨(g₂ * g₁⁻¹).1, hS_inv (g₂ * g₁⁻¹).2⟩
      have hgH' : g ∈ H' := (g₂ * g₁⁻¹).2
      refine ⟨⟨φL g, ⟨g, hgH', rfl⟩⟩, Subtype.ext ?_⟩
      change (g₂.1 * g₁.1⁻¹) (g₁.1 x₀) = g₂.1 x₀
      simp
    have hHL_index : HL.index * Nat.choose n S.card ≤ H.index := by
      have hrel : H'.index * (setwiseStab S).index = H.index := by
        have h1 := Subgroup.relIndex_mul_index hS_inv
        exact h1
      rw [index_setwiseStab S] at hrel
      have hmap_le : HL.index ≤ H'.index := by
        have hsurj : Function.Surjective (fun q : setwiseStab S ⧸ H' ↦
            Quotient.liftOn' q (fun g ↦ (φL g : Equiv.Perm { x : α // x ∈ L } ⧸ HL))
              (fun g₁ g₂ h12 ↦ by
                rw [QuotientGroup.leftRel_apply] at h12
                apply QuotientGroup.eq.mpr
                change (φL g₁)⁻¹ * φL g₂ ∈ HL
                rw [← map_inv, ← map_mul]
                exact ⟨g₁⁻¹ * g₂, h12, rfl⟩)) := by
          intro q
          rcases QuotientGroup.mk_surjective q with ⟨τ, rfl⟩
          rcases hφL_surj τ with ⟨g, rfl⟩
          exact ⟨(g : setwiseStab S ⧸ H'), rfl⟩
        have : Fintype (setwiseStab S ⧸ H') := Fintype.ofFinite _
        have : Fintype (Equiv.Perm { x : α // x ∈ L } ⧸ HL) := Fintype.ofFinite _
        rw [Subgroup.index_eq_card, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_surjective _ hsurj
      calc HL.index * Nat.choose n S.card ≤ H'.index * Nat.choose n S.card :=
            Nat.mul_le_mul_right _ hmap_le
        _ = H.index := hrel
    have hHL_lt : HL.index * Nat.choose n S.card < Nat.choose n k :=
      lt_of_le_of_lt hHL_index hidx
    have hLcard : Fintype.card { x : α // x ∈ L } = n - S.card := by
      rw [Fintype.card_coe]
      have : S.card = n - L.card := Finset.card_compl L
      have : L.card ≤ n := Finset.card_le_univ L
      omega
    have hch_ratio :
        Nat.choose n k ≤ Nat.choose n S.card * Nat.choose (n - S.card) (k - S.card) := by
      have h1 := Nat.choose_mul (n := n) (k := k) (s := S.card) (le_of_lt hScard_lt)
      have hpos : 1 ≤ Nat.choose k S.card := Nat.choose_pos (le_of_lt hScard_lt)
      calc Nat.choose n k ≤ Nat.choose n k * Nat.choose k S.card :=
            Nat.le_mul_of_pos_right _ hpos
        _ = Nat.choose n S.card * Nat.choose (n - S.card) (k - S.card) := h1
    have hHL_lt_ch : HL.index < Nat.choose (n - S.card) (k - S.card) := by
      have hmul : HL.index * Nat.choose n S.card <
          Nat.choose (n - S.card) (k - S.card) * Nat.choose n S.card := by
        calc HL.index * Nat.choose n S.card < Nat.choose n k := hHL_lt
          _ ≤ Nat.choose n S.card * Nat.choose (n - S.card) (k - S.card) := hch_ratio
          _ = Nat.choose (n - S.card) (k - S.card) * Nat.choose n S.card := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul
    have haltL : alternatingGroup { x : α // x ∈ L } ≤ HL := by
      apply alternatingGroup_le_of_transitive_of_index_lt hHL_trans
      rw [hLcard]
      by_cases hge9 : 9 ≤ n - S.card
      · left
        refine ⟨hge9, lt_of_lt_of_le hHL_lt_ch ?_⟩
        exact choose_le_choose_of_le_half (by omega) (by omega)
      · right
        have hn_le : n ≤ 11 := by omega
        have hk_le : k ≤ 3 := by omega
        have hs_le : S.card ≤ 2 := by omega
        refine ⟨by omega, ?_⟩
        set s := S.card
        have hlt_24 : Nat.choose n k < 24 * Nat.choose n s := by
          interval_cases n <;> interval_cases k <;> interval_cases s <;> decide
        have : HL.index * Nat.choose n s < 24 * Nat.choose n s := lt_trans hHL_lt hlt_24
        exact Nat.lt_of_mul_lt_mul_right this
    let K : Subgroup (setwiseStab S) := H' ⊓ φS.ker
    let N : Subgroup (Equiv.Perm { x : α // x ∈ L }) := K.map φL
    have hN_conj : ∀ τ ∈ HL, ∀ ρ ∈ N, τ * ρ * τ⁻¹ ∈ N := by
      rintro _ ⟨g, hgH', rfl⟩ _ ⟨u, ⟨huH', huKer⟩, rfl⟩
      refine ⟨g * u * g⁻¹, ⟨H'.mul_mem (H'.mul_mem hgH' huH') (H'.inv_mem hgH'), ?_⟩, ?_⟩
      · change g * u * g⁻¹ ∈ φS.ker
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp huKer,
          mul_one, mul_inv_cancel]
      · rw [map_mul, map_mul, map_inv]
    have hL5 : 5 ≤ Fintype.card { x : α // x ∈ L } := by rw [hLcard]; omega
    have : Fintype (alternatingGroup { x : α // x ∈ L }) := Fintype.ofFinite _
    have halt_gt : S.card.factorial < Fintype.card (alternatingGroup { x : α // x ∈ L }) := by
      have : Nontrivial { x : α // x ∈ L } := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hcard_alt : 2 * Fintype.card (alternatingGroup { x : α // x ∈ L }) =
          (n - S.card).factorial := by
        have h1 := alternatingGroup.index_eq_two (α := { x : α // x ∈ L })
        have h2 := Subgroup.card_mul_index (alternatingGroup { x : α // x ∈ L })
        rw [h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, hLcard,
          mul_comm] at h2
        exact h2
      have h2fact : 2 * S.card.factorial < (n - S.card).factorial := by
        have hge2 : S.card + 2 ≤ n - S.card := by omega
        have hle_m : (S.card + 2).factorial ≤ (n - S.card).factorial := Nat.factorial_le hge2
        have hexp : (S.card + 2).factorial = (S.card + 2) * (S.card + 1) * S.card.factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        have hcoef : 2 < (S.card + 2) * (S.card + 1) := by nlinarith
        have hpos : 0 < S.card.factorial := Nat.factorial_pos _
        calc 2 * S.card.factorial < ((S.card + 2) * (S.card + 1)) * S.card.factorial :=
              Nat.mul_lt_mul_of_pos_right hcoef hpos
          _ = (S.card + 2).factorial := hexp.symm
          _ ≤ (n - S.card).factorial := hle_m
      omega
    have hex_nontriv : ∃ ρ : Equiv.Perm { x : α // x ∈ L },
        ρ ∈ N ∧ ρ ∈ alternatingGroup { x : α // x ∈ L } ∧ ρ ≠ 1 := by
      by_contra htriv
      push Not at htriv
      let lift : alternatingGroup { x : α // x ∈ L } → H' := fun ρ ↦
        ⟨(haltL ρ.2).choose, (haltL ρ.2).choose_spec.1⟩
      have hlift : ∀ ρ : alternatingGroup { x : α // x ∈ L }, φL (lift ρ).1 = ρ.1 :=
        fun ρ ↦ (haltL ρ.2).choose_spec.2
      have hinj : Function.Injective (fun ρ : alternatingGroup { x : α // x ∈ L } ↦
          φS (lift ρ).1) := by
        intro ρ₁ ρ₂ h12
        dsimp only at h12
        let u : setwiseStab S := (lift ρ₁).1⁻¹ * (lift ρ₂).1
        have huH' : u ∈ H' := H'.mul_mem (H'.inv_mem (lift ρ₁).2) (lift ρ₂).2
        have huKer : u ∈ φS.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h12, inv_mul_cancel]
        have hφu : φL u = ρ₁.1⁻¹ * ρ₂.1 := by
          rw [map_mul, map_inv, hlift, hlift]
        have hmemN : ρ₁.1⁻¹ * ρ₂.1 ∈ N := ⟨u, ⟨huH', huKer⟩, hφu⟩
        have hmemA : ρ₁.1⁻¹ * ρ₂.1 ∈ alternatingGroup { x : α // x ∈ L } :=
          (alternatingGroup _).mul_mem ((alternatingGroup _).inv_mem ρ₁.2) ρ₂.2
        have h1 : ρ₁.1⁻¹ * ρ₂.1 = 1 := htriv _ hmemN hmemA
        exact Subtype.ext (inv_mul_eq_one.mp h1)
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_perm, Fintype.card_coe] at hle
      omega
    have haltL_le_N : alternatingGroup { x : α // x ∈ L } ≤ N := by
      let NAlt : Subgroup (Equiv.Perm { x : α // x ∈ L }) := N ⊓ alternatingGroup { x : α // x ∈ L }
      have hNAlt_norm : (NAlt.subgroupOf (alternatingGroup { x : α // x ∈ L })).Normal := by
        constructor
        intro a ha b
        refine ⟨hN_conj b.1 (haltL b.2) a.1 ha.1, ?_⟩
        exact (alternatingGroup _).mul_mem
          ((alternatingGroup _).mul_mem b.2 ha.2) ((alternatingGroup _).inv_mem b.2)
      have hNAlt_ne_bot : NAlt ≠ ⊥ := by
        rcases hex_nontriv with ⟨ρ, hρN, hρA, hρ1⟩
        intro hbot
        have hmem : ρ ∈ NAlt := ⟨hρN, hρA⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hρ1 hmem
      have hsimp : IsSimpleGroup (alternatingGroup { x : α // x ∈ L }) :=
        alternatingGroup.isSimpleGroup (by rwa [Nat.card_eq_fintype_card])
      have hdisj := (Subgroup.isSimpleGroup_iff.mp hsimp).2 NAlt inf_le_right hNAlt_norm
      have heq : NAlt = alternatingGroup { x : α // x ∈ L } := hdisj.resolve_left hNAlt_ne_bot
      intro ρ hρ
      have : ρ ∈ NAlt := heq.symm ▸ hρ
      exact this.1
    refine ⟨S, hScard_lt, ?_, hS_inv⟩
    intro π hπ
    rcases mem_altPointwiseStab_iff.mp hπ with ⟨hπS, hπA⟩
    have hπ_setwise : π ∈ setwiseStab S := by
      rw [mem_setwiseStab]
      intro a
      constructor
      · intro hπa
        by_contra ha
        have h2 : π⁻¹ (π a) = π a :=
          mem_pointwiseStab.mp ((pointwiseStab S).inv_mem (mem_pointwiseStab.mpr hπS)) (π a) hπa
        rw [Equiv.Perm.inv_def, π.symm_apply_apply] at h2
        exact ha (h2 ▸ hπa)
      · intro ha; rw [hπS a ha]; exact ha
    let τ : Equiv.Perm { x : α // x ∈ L } := φL ⟨π, hπ_setwise⟩
    have hτ_eq : Equiv.Perm.ofSubtype τ = π := by
      ext a
      by_cases ha : a ∈ L
      · exact Equiv.Perm.ofSubtype_apply_of_mem τ ha
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ ha]
        have haS : a ∈ S := by simpa [S] using ha
        exact (hπS a haS).symm
    have hτA : τ ∈ alternatingGroup { x : α // x ∈ L } := by
      rw [Equiv.Perm.mem_alternatingGroup] at hπA ⊢
      rw [← hτ_eq, Equiv.Perm.sign_ofSubtype] at hπA
      exact hπA
    rcases haltL_le_N hτA with ⟨u, ⟨huH', huKer⟩, hφu⟩
    have hu_eq : u.1 = π := by
      ext a
      by_cases ha : a ∈ L
      · exact congrArg (fun p : Equiv.Perm { x : α // x ∈ L } ↦ (p ⟨a, ha⟩).1) hφu
      · have haS : a ∈ S := by simpa [S] using ha
        have h1 := congrArg (fun p : Equiv.Perm { x : α // x ∈ S } ↦ (p ⟨a, haS⟩).1)
          (MonoidHom.mem_ker.mp huKer)
        exact h1.trans (hπS a haS).symm
    rw [← hu_eq]
    exact huH'

end SmallIndexSubgroups

end Papers.arxiv_2604_04760

end
