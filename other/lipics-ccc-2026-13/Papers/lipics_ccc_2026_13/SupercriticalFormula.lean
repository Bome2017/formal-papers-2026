module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson, Vladimir Podolskii, and
   Alexander Shekhovtsov, "Resolution Width Lifts to Near-Quadratic-Depth Res( ( ) Size",
   lipics-ccc-2026-13, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.13. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.lipics_ccc_2026_13.MatClosure
public import Papers.lipics_ccc_2026_13.WinningStrategy

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supercritical Resolution Width–Depth Tradeoff (Theorem 6.3)

Self-contained formalization of Theorem 6.3 (the Buss–Thapen supercritical width–depth tradeoff
for resolution) under standard Lean axioms, building on `ExpanderMatrices` and `MatClosure`:

- `exists_resRefutation_of_isProof_width` and `res_eliminate_list`: binary-tree resolution
  elimination and conversion from `CNF.IsProof` to `ResRefutation`.
- `completeCNF`: complete truth-table contradiction handling `n < 2 ^ 48`.
- `localIterCNF`: `LOCAL-ITER(M, K) ∘ (M_u)` formula with `poly(n)`-size `O(log n)`-width
  resolution refutation and a `(w + 1, h)`-winning strategy for Bob.
- **Theorem 6.3 (`exists_supercritical_resolution_width_depth`)**: family `{Ψ_n}` of unsatisfiable
  `n`-variable CNF formulas exhibiting the supercritical width–depth tradeoff.
-/

public section

namespace Papers.lipics_ccc_2026_13

open Cslib.Logic.PL

local instance instFactPrimeTwoSC : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Converting `CNF.IsProof` to `ResRefutation` and binary-tree resolution elimination -/

/-- Convert any `CNF.IsProof` deriving `[]` with clause width `≤ W` into an explicit
`ResRefutation` of size `≤ ls.length` and width `≤ W`. -/
theorem exists_resRefutation_of_isProof_width {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} {W : ℕ} (hp : φ.IsProof ls) (hnil : [] ∈ ls)
    (hw : ∀ c ∈ ls, c.width ≤ W) :
    ∃ R : ResRefutation φ, R.size ≤ ls.length ∧ R.width ≤ W := by
  have hlift : ∀ {s : ℕ} {lines : Fin s → Clause V} (c : Clause V)
      (hsteps : ∀ j : Fin s, Nonempty (ResStep φ lines j)) (j : Fin s),
      Nonempty (ResStep φ (Fin.snoc lines c) j.castSucc) := fun c hsteps j => by
    obtain ⟨st⟩ := hsteps j
    cases st with
    | axiomClause hd => exact ⟨ResStep.axiomClause (by simpa using hd)⟩
    | resolve j₁ j₂ hj₁ hj₂ u hu₁ hu₂ heq =>
      exact ⟨ResStep.resolve j₁.castSucc j₂.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj₁)
        (Fin.castSucc_lt_castSucc_iff.2 hj₂) u (by simpa using hu₁) (by simpa using hu₂)
        (by simpa using heq)⟩
  have hbuild : ∀ {ls' : List (Clause V)}, φ.IsProof ls' →
      (∀ c ∈ ls', c.width ≤ W) →
      ∃ (s : ℕ) (lines : Fin s → Clause V),
        s = ls'.length ∧
        (∀ i : Fin s, (lines i).width ≤ W) ∧
        (∀ c ∈ ls', ∃ i : Fin s, lines i = c) ∧
        ∀ i : Fin s, Nonempty (ResStep φ lines i) := by
    intro ls' hp' hw'
    induction hp' with
    | nil =>
      exact ⟨0, Fin.elim0, rfl, fun i => i.elim0, fun _ hc => absurd hc List.not_mem_nil,
        fun i => i.elim0⟩
    | @mem ls0 c h0 hc ih =>
      obtain ⟨s, lines, hs_eq, hwl, hmem, hsteps⟩ :=
        ih fun d hd => hw' d (List.mem_cons_of_mem _ hd)
      refine ⟨s + 1, Fin.snoc lines c, by simp [hs_eq],
        Fin.lastCases (by simpa using hw' c List.mem_cons_self) (fun j => by simpa using hwl j),
        fun d hd => (List.mem_cons.1 hd).elim (fun h => ⟨Fin.last s, by simp [h]⟩)
          (fun h => let ⟨j, hj⟩ := hmem d h; ⟨j.castSucc, by simpa using hj⟩),
        Fin.lastCases ⟨ResStep.axiomClause (by simpa using hc)⟩ (hlift c hsteps)⟩
    | @resolvent ls0 c₁ c₂ v h0 h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨s, lines, hs_eq, hwl, hmem, hsteps⟩ :=
        ih fun d hd => hw' d (List.mem_cons_of_mem _ hd)
      obtain ⟨i₁, hi₁⟩ := hmem c₁ h₁
      obtain ⟨i₂, hi₂⟩ := hmem c₂ h₂
      refine ⟨s + 1, Fin.snoc lines (c₁.resolvent c₂ v), by simp [hs_eq],
        Fin.lastCases (by simpa using hw' _ List.mem_cons_self) (fun j => by simpa using hwl j),
        fun d hd => (List.mem_cons.1 hd).elim (fun h => ⟨Fin.last s, by simp [h]⟩)
          (fun h => let ⟨j, hj⟩ := hmem d h; ⟨j.castSucc, by simpa using hj⟩),
        Fin.lastCases ⟨ResStep.resolve i₁.castSucc i₂.castSucc (Fin.castSucc_lt_last i₁)
          (Fin.castSucc_lt_last i₂) v (by simpa [hi₁] using hv₁) (by simpa [hi₂] using hv₂)
          (by simp [hi₁, hi₂])⟩ (hlift _ hsteps)⟩
  obtain ⟨s, lines, rfl, hwl, hmem, hsteps⟩ := hbuild hp hw
  obtain ⟨i₀, hi₀⟩ := hmem [] hnil
  let s' := i₀.val + 1
  let emb : Fin s' → Fin ls.length := fun j => ⟨j.val, lt_of_lt_of_le j.isLt i₀.isLt⟩
  let lines' : Fin s' → Clause V := fun j => lines (emb j)
  have hsteps' : ∀ j : Fin s', ResStep φ lines' j := fun j => by
    have st := Classical.choice (hsteps (emb j))
    cases st with
    | axiomClause hc => exact ResStep.axiomClause hc
    | resolve j₁ j₂ hj₁ hj₂ v hv₁ hv₂ heq =>
      exact ResStep.resolve ⟨j₁.val, lt_trans hj₁ j.isLt⟩ ⟨j₂.val, lt_trans hj₂ j.isLt⟩
        hj₁ hj₂ v hv₁ hv₂ heq
  let R : ResRefutation φ := ⟨s', Nat.succ_pos _, lines', hsteps', hi₀⟩
  refine ⟨R, i₀.isLt, R.width_le_of_forall fun j => hwl (emb j)⟩

/-- Width bound for any clause whose literals all either have variable in `L` or lie in `C`. -/
theorem clause_width_le_two_mul_add {V : Type*} [DecidableEq V] (L : List V) (C d : Clause V)
    (h : ∀ l ∈ d, l.1 ∈ L ∨ l ∈ C) : d.width ≤ 2 * L.length + C.width := by
  have hsub : d.toFinset ⊆ (L.toFinset ×ˢ ({false, true} : Finset Bool)) ∪ C.toFinset := by
    intro l hl
    rw [Finset.mem_union, Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    rcases h l (List.mem_toFinset.1 hl) with hv | hC
    · left
      refine ⟨hv, ?_⟩
      cases l.2 <;> simp
    · exact Or.inr hC
  have hcard : d.width ≤ ((L.toFinset ×ˢ ({false, true} : Finset Bool)) ∪ C.toFinset).card :=
    Finset.card_le_card hsub
  have h1 : ((L.toFinset ×ˢ ({false, true} : Finset Bool)) ∪ C.toFinset).card ≤
      (L.toFinset ×ˢ ({false, true} : Finset Bool)).card + C.toFinset.card :=
    Finset.card_union_le _ _
  have h2 : (L.toFinset ×ˢ ({false, true} : Finset Bool)).card = L.toFinset.card * 2 := by
    rw [Finset.card_product]
    simp
  have h3 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  change d.width ≤ 2 * L.length + C.toFinset.card
  omega

/-- Complete binary-tree resolution elimination over a duplicate-free variable list `L`.
If every truth assignment `a : V → Bool` has a clause `D ∈ ls` whose literals all either
falsify `a` on `L` or belong to `C`, then adding at most `2 ^ L.length - 1` resolution steps
derives a subclause `D' ⊆ C` with every new clause supported on `L` and `C`. -/
theorem res_eliminate_list {V : Type*} [DecidableEq V] {φ : CNF V} :
    ∀ (L : List V), L.Nodup →
      ∀ (C : Clause V) (ls : List (Clause V)),
        φ.IsProof ls →
        (∀ a : V → Bool, ∃ D ∈ ls, ∀ l ∈ D, (l.1 ∈ L ∧ l.2 = !(a l.1)) ∨ l ∈ C) →
        ∃ (ls' : List (Clause V)) (D' : Clause V),
          φ.IsProof ls' ∧
          (∀ d ∈ ls, d ∈ ls') ∧
          D' ∈ ls' ∧
          ls'.length ≤ ls.length + (2 ^ L.length - 1) ∧
          (∀ d ∈ ls', d ∈ ls ∨ ∀ l ∈ d, l.1 ∈ L ∨ l ∈ C) ∧
          (∀ l ∈ D', l ∈ C) := by
  intro L
  induction L with
  | nil =>
    intro _ C ls hp hall
    obtain ⟨D, hD, hDsub⟩ := hall (fun _ => false)
    exact ⟨ls, D, hp, fun _ h => h, hD, by simp, fun _ h => Or.inl h,
      fun l hl => (hDsub l hl).resolve_left (by simp)⟩
  | cons v rest ih =>
    intro hnd C ls hp hall
    rw [List.nodup_cons] at hnd
    obtain ⟨hv_not, hnd_rest⟩ := hnd
    have hbranch : ∀ (b₀ : Bool) (ls₀ : List (Clause V)), (∀ d ∈ ls, d ∈ ls₀) →
        ∀ a : V → Bool, ∃ D ∈ ls₀,
          ∀ l ∈ D, (l.1 ∈ rest ∧ l.2 = !(a l.1)) ∨ l ∈ (v, !b₀) :: C := by
      intro b₀ ls₀ hsub₀ a
      obtain ⟨D, hD, hsub⟩ := hall (Function.update a v b₀)
      refine ⟨D, hsub₀ D hD, fun l hl => ?_⟩
      rcases hsub l hl with ⟨hlmem, hlb⟩ | hlC
      · rcases List.mem_cons.1 hlmem with hv_eq | hrest
        · right
          rcases l with ⟨u, b⟩
          dsimp only at hv_eq hlb
          subst hv_eq
          simp only [Function.update_self] at hlb
          subst hlb
          exact List.mem_cons_self
        · left
          have hne : l.1 ≠ v := fun heq => hv_not (heq ▸ hrest)
          exact ⟨hrest, by simpa [Function.update_of_ne hne] using hlb⟩
      · exact Or.inr (List.mem_cons_of_mem _ hlC)
    obtain ⟨ls₁, D₁, hp₁, hsub₁, hD₁, hlen₁, hnew₁, hD₁C⟩ :=
      ih hnd_rest ((v, false) :: C) ls hp (hbranch true ls fun _ h => h)
    obtain ⟨ls₂, D₂, hp₂, hsub₂, hD₂, hlen₂, hnew₂, hD₂C⟩ :=
      ih hnd_rest ((v, true) :: C) ls₁ hp₁ (hbranch false ls₁ hsub₁)
    have hpow_pos : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by norm_num)
    have hnew_all : ∀ d ∈ ls₂, d ∈ ls ∨ ∀ l ∈ d, l.1 ∈ v :: rest ∨ l ∈ C := by
      intro d hd
      rcases hnew₂ d hd with hd₁ | hdnew₂
      · rcases hnew₁ d hd₁ with hd₀ | hdnew₁
        · exact Or.inl hd₀
        · refine Or.inr fun l hl => ?_
          rcases hdnew₁ l hl with hr | hC
          · exact Or.inl (List.mem_cons_of_mem _ hr)
          · rcases List.mem_cons.1 hC with rfl | hC'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hC'
      · refine Or.inr fun l hl => ?_
        rcases hdnew₂ l hl with hr | hC
        · exact Or.inl (List.mem_cons_of_mem _ hr)
        · rcases List.mem_cons.1 hC with rfl | hC'
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hC'
    by_cases h1 : (v, false) ∈ D₁
    · by_cases h2 : (v, true) ∈ D₂
      · refine ⟨D₂.resolvent D₁ v :: ls₂, D₂.resolvent D₁ v,
          hp₂.resolvent v hD₂ (hsub₂ D₁ hD₁) h2 h1,
          fun d hd => List.mem_cons_of_mem _ (hsub₂ d (hsub₁ d hd)),
          List.mem_cons_self, ?_, ?_, ?_⟩
        · simp only [List.length_cons, pow_succ]
          omega
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · refine Or.inr fun l hl => Or.inr ?_
            rcases Clause.mem_resolvent.1 hl with ⟨hl₂, hne⟩ | ⟨hl₁, hne⟩
            · exact (List.mem_cons.1 (hD₂C l hl₂)).resolve_left hne
            · exact (List.mem_cons.1 (hD₁C l hl₁)).resolve_left hne
          · exact hnew_all d hd
        · intro l hl
          rcases Clause.mem_resolvent.1 hl with ⟨hl₂, hne⟩ | ⟨hl₁, hne⟩
          · exact (List.mem_cons.1 (hD₂C l hl₂)).resolve_left hne
          · exact (List.mem_cons.1 (hD₁C l hl₁)).resolve_left hne
      · refine ⟨ls₂, D₂, hp₂, fun d hd => hsub₂ d (hsub₁ d hd), hD₂, ?_, hnew_all, fun l hl => ?_⟩
        · simp only [List.length_cons, pow_succ]; omega
        · exact (List.mem_cons.1 (hD₂C l hl)).resolve_left (fun heq => h2 (heq ▸ hl))
    · refine ⟨ls₂, D₁, hp₂, fun d hd => hsub₂ d (hsub₁ d hd), hsub₂ D₁ hD₁, ?_, hnew_all,
        fun l hl => ?_⟩
      · simp only [List.length_cons, pow_succ]; omega
      · exact (List.mem_cons.1 (hD₁C l hl)).resolve_left (fun heq => h1 (heq ▸ hl))

/-! ### Complete contradiction CNF (used for bounded small `n`) -/

/-- The single clause on variables `L` falsified precisely when `x` agrees with `a` on `L`. -/
def clauseForList {V : Type*} (L : List V) (a : V → Bool) : Clause V :=
  L.map fun v => (v, !(a v))

theorem eval_clauseForList_eq_false {V : Type*} (L : List V) (a x : V → Bool) :
    (clauseForList L a).eval x = false ↔ ∀ v ∈ L, x v = a v := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  simp only [clauseForList, List.mem_map, not_exists, not_and]
  constructor
  · intro h v hv
    have hne := h (v, !(a v)) ⟨v, hv, rfl⟩
    cases hxv : x v <;> cases hav : a v <;> simp_all
  · rintro h _ ⟨v, hv, rfl⟩
    simp [h v hv]

theorem width_clauseForList_le {V : Type*} [DecidableEq V] (L : List V) (a : V → Bool) :
    (clauseForList L a).width ≤ L.length :=
  (List.toFinset_card_le _).trans (by simp [clauseForList])

/-- Complete truth-table contradiction on `Fin n`: all `2^n` clauses of width `n`. -/
noncomputable def completeCNF (n : ℕ) : CNF (Fin n) :=
  (Finset.univ : Finset (Fin n → Bool)).toList.map fun a =>
    clauseForList (List.finRange n) a

theorem completeCNF_unsat (n : ℕ) : ¬ (completeCNF n).Satisfiable := by
  rintro ⟨x, hx⟩
  have hmem : clauseForList (List.finRange n) x ∈ completeCNF n :=
    List.mem_map.2 ⟨x, Finset.mem_toList.2 (Finset.mem_univ x), rfl⟩
  have hev := (CNF.eval_eq_true_iff x (completeCNF n)).1 hx _ hmem
  have hf := (eval_clauseForList_eq_false (List.finRange n) x x).2 (fun _ _ => rfl)
  simp [hf] at hev

theorem completeCNF_width_eq (n : ℕ) :
    ∀ c ∈ completeCNF n, c.width = n := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
  have hinj : Function.Injective fun v : Fin n => (v, !(a v)) := fun u w h =>
    congrArg Prod.fst h
  have hnd : (clauseForList (List.finRange n) a).Nodup :=
    (List.nodup_finRange n).map hinj
  rw [Clause.width, List.toFinset_card_of_nodup hnd]
  simp [clauseForList]

theorem completeCNF_length (n : ℕ) : (completeCNF n).length = 2 ^ n := by
  simp [completeCNF]

theorem completeCNF_not_refutableInWidthDepth (n w h : ℕ) (hw : w < n) :
    ¬ RefutableInWidthDepth (completeCNF n) w h := by
  have hnone : ∀ d c, ¬ ResDerivesWD (completeCNF n) w d c := by
    intro d c hder
    induction hder with
    | mem hc hcw =>
      have := completeCNF_width_eq n _ hc
      omega
    | resolvent _ _ _ _ _ _ ih₁ _ => exact ih₁
  exact hnone h []

private theorem isProof_load_list {V : Type*} [DecidableEq V] (φ : CNF V) :
    ∀ (L : List (Clause V)), (∀ c ∈ L, c ∈ φ) →
      ∃ ls, φ.IsProof ls ∧ ls.length = L.length ∧ (∀ c ∈ L, c ∈ ls) ∧ ∀ c ∈ ls, c ∈ φ := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], CNF.IsProof.nil, rfl, by simp, by simp⟩
  | cons c rest ih =>
    intro hsub
    obtain ⟨ls, hp, hlen, hin, hall⟩ := ih fun d hd => hsub d (List.mem_cons_of_mem _ hd)
    exact ⟨c :: ls, hp.mem (hsub c List.mem_cons_self), by simp [hlen],
      fun d hd => (List.mem_cons.1 hd).elim (fun h => h ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (hin d h)),
      fun d hd => (List.mem_cons.1 hd).elim (fun h => h ▸ hsub c List.mem_cons_self) (hall d)⟩

theorem completeCNF_exists_refutation (n : ℕ) :
    ∃ R : ResRefutation (completeCNF n), R.size ≤ 2 ^ (n + 1) ∧ R.width ≤ 2 * n := by
  obtain ⟨ls₀, hp₀, hlen₀, hin₀, hall₀⟩ := isProof_load_list (completeCNF n) _ (fun _ h => h)
  have hcov : ∀ a : Fin n → Bool, ∃ D ∈ ls₀,
      ∀ l ∈ D, (l.1 ∈ List.finRange n ∧ l.2 = !(a l.1)) ∨ l ∈ ([] : Clause (Fin n)) := by
    intro a
    refine ⟨clauseForList (List.finRange n) a,
      hin₀ _ (List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩), fun l hl => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
    exact Or.inl ⟨hv, rfl⟩
  obtain ⟨ls', D', hp', _, hD', hlen', hnew', hD'sub⟩ :=
    res_eliminate_list (List.finRange n) (List.nodup_finRange n) [] ls₀ hp₀ hcov
  have hD'nil : D' = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hD'sub l hl)
  subst hD'nil
  have hw' : ∀ d ∈ ls', d.width ≤ 2 * n := by
    intro d hd
    rcases hnew' d hd with hd₀ | hdnew
    · have := completeCNF_width_eq n d (hall₀ d hd₀)
      omega
    · have := clause_width_le_two_mul_add (List.finRange n) [] d hdnew
      simpa using this
  obtain ⟨R, hRsize, hRwidth⟩ := exists_resRefutation_of_isProof_width hp' hD' hw'
  refine ⟨R, hRsize.trans ?_, hRwidth⟩
  rw [hlen₀, completeCNF_length, List.length_finRange] at hlen'
  rw [pow_succ]
  omega

/-! ### `LOCAL-ITER(M, K) ∘ (M_u)` Formula, Resolution Refutation, and Winning Strategy -/

section LocalIter

/-- Convert a `b`-bit `ZMod 2` vector into a natural number `< 2 ^ b`. -/
def vecToNat {b : ℕ} (z : Fin b → ZMod 2) : ℕ :=
  ∑ r : Fin b, (z r).val * 2 ^ r.val

/-- Convert a natural number `t` into its `b`-bit `ZMod 2` binary representation. -/
def natToVec {b : ℕ} (t : ℕ) : Fin b → ZMod 2 :=
  fun r => if Nat.testBit t r.val then 1 else 0

private theorem vecToNat_lt {b : ℕ} (z : Fin b → ZMod 2) : vecToNat z < 2 ^ b := by
  have hle : ∀ r : Fin b, (z r).val * 2 ^ r.val ≤ 2 ^ r.val := fun r => by
    have h1 : (z r).val ≤ 1 := Nat.lt_succ_iff.1 (z r).val_lt
    exact (Nat.mul_le_mul_right _ h1).trans (by simp)
  have hsum : vecToNat z ≤ ∑ r : Fin b, 2 ^ r.val := Finset.sum_le_sum fun r _ => hle r
  have hgeom_nat : ∀ k, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
  have hgeom : ∑ r : Fin b, 2 ^ r.val = 2 ^ b - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k), hgeom_nat b]
  have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
  omega

private theorem vecToNat_natToVec {b t : ℕ} (ht : t < 2 ^ b) :
    vecToNat (natToVec (b := b) t) = t := by
  induction b generalizing t with
  | zero => simp at ht; simp [vecToNat, ht]
  | succ k ih =>
    rw [vecToNat, Fin.sum_univ_succ]
    have hhead : (natToVec (b := k + 1) t 0).val * 2 ^ (0 : Fin (k + 1)).val = t % 2 := by
      simp only [natToVec, Fin.val_zero, pow_zero, mul_one, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · simp [h0]
      · have hval1 : (1 : ZMod 2).val = 1 := rfl
        simp only [h1, decide_true, ↓reduceIte, hval1]
    have htail : ∑ r : Fin k, (natToVec (b := k + 1) t r.succ).val * 2 ^ r.succ.val =
        2 * vecToNat (natToVec (b := k) (t / 2)) := by
      rw [vecToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [natToVec, Fin.val_succ, Nat.testBit_succ, pow_succ]
      ring
    rw [hhead, htail, ih (by rw [pow_succ'] at ht; omega)]
    omega

/-- Block value `val(u, x) ∈ {0, …, 2^b - 1}` on a Boolean assignment `x : Fin n → Bool`. -/
def blockValBool {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (x : Fin n → Bool) : ℕ :=
  vecToNat fun r => evalForm (matRowForm S Mat u r) (fun v => boolToF2 (x v))

/-- Block value `val(u, x)` evaluated on a `ZMod 2` vector `x : Fin n → ZMod 2`. -/
def blockValF2 {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (x : Fin n → ZMod 2) : ℕ :=
  vecToNat fun r => evalForm (matRowForm S Mat u r) x

private theorem blockValBool_eq_blockValF2 {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (x : Fin n → Bool) :
    blockValBool S Mat u x = blockValF2 S Mat u (fun v => boolToF2 (x v)) := rfl

/-- Support list of block `u` (duplicate-free, length `≤ d`). -/
def blockSuppList {M d n : ℕ} (S : Fin M → Fin d → Fin n) (u : Fin M) : List (Fin n) :=
  ((List.finRange d).map (S u)).dedup

private theorem nodup_blockSuppList {M d n : ℕ} (S : Fin M → Fin d → Fin n) (u : Fin M) :
    (blockSuppList S u).Nodup := List.nodup_dedup _

private theorem length_blockSuppList_le {M d n : ℕ} (S : Fin M → Fin d → Fin n) (u : Fin M) :
    (blockSuppList S u).length ≤ d := by
  calc
    (blockSuppList S u).length ≤ ((List.finRange d).map (S u)).length :=
      List.Sublist.length_le (List.dedup_sublist _)
    _ = d := by simp

private theorem mem_blockSuppList_iff {M d n : ℕ} (S : Fin M → Fin d →
    Fin n) (u : Fin M) (v : Fin n) :
    v ∈ blockSuppList S u ↔ v ∈ Finset.univ.image (S u) := by
  simp [blockSuppList, List.mem_dedup]

/-- `matRowForm S Mat u r` depends only on variables in `blockSuppList S u`. -/
private theorem evalForm_matRowForm_congr {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (r : Fin b) {x y : Fin n → ZMod 2}
    (h : ∀ v ∈ blockSuppList S u, x v = y v) :
    evalForm (matRowForm S Mat u r) x = evalForm (matRowForm S Mat u r) y := by
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ blockSuppList S u
  · rw [h v hv]
  · have h0 : matRowForm S Mat u r v = 0 := by
      rw [matRowForm_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : S u k ≠ v := fun heq => hv ((mem_blockSuppList_iff S u v).2
        (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      simp [hne]
    simp [h0]

/-- `blockValBool` depends only on variables in `blockSuppList S u`. -/
private theorem blockValBool_congr {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) {x y : Fin n → Bool}
    (h : ∀ v ∈ blockSuppList S u, x v = y v) :
    blockValBool S Mat u x = blockValBool S Mat u y := by
  simp only [blockValBool, vecToNat]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evalForm_matRowForm_congr S Mat u r (fun v hv => by rw [h v hv])]

/-- Enumerate all `2 ^ L.length` clauses corresponding to Boolean assignments on `L`, filtered
by a predicate `P` evaluated on extended assignments `Fin n → Bool`. -/
def allAssignsOn {V : Type*} [DecidableEq V] : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: rest =>
    (allAssignsOn rest).map (fun a => Function.update a v false) ++
    (allAssignsOn rest).map (fun a => Function.update a v true)

private theorem length_allAssignsOn {V : Type*} [DecidableEq V] (L : List V) :
    (allAssignsOn L).length = 2 ^ L.length := by
  induction L with
  | nil => simp [allAssignsOn]
  | cons v rest ih =>
    simp only [allAssignsOn, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    omega

private theorem exists_mem_allAssignsOn_agree {V : Type*} [DecidableEq V] :
    ∀ (L : List V), L.Nodup → ∀ (x : V → Bool),
      ∃ a ∈ allAssignsOn L, ∀ v ∈ L, a v = x v := by
  intro L
  induction L with
  | nil => intro _ _; exact ⟨fun _ => false, List.mem_singleton_self _, by simp⟩
  | cons v rest ih =>
    intro hnd x
    rw [List.nodup_cons] at hnd
    obtain ⟨a, ha, hagree⟩ := ih hnd.2 x
    cases hxv : x v with
    | false =>
      refine ⟨Function.update a v false,
        List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩), fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · simp [hxv]
      · have hne : u ≠ v := fun heq => hnd.1 (heq ▸ hu)
        simpa [Function.update_of_ne hne] using hagree u hu
    | true =>
      refine ⟨Function.update a v true,
        List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩), fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · simp [hxv]
      · have hne : u ≠ v := fun heq => hnd.1 (heq ▸ hu)
        simpa [Function.update_of_ne hne] using hagree u hu

/-- Truth-table CNF encoding `blockValBool S Mat u x ≠ t` supported on `blockSuppList S u`. -/
def blockNeqCNF {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (t : ℕ) : CNF (Fin n) :=
  ((allAssignsOn (blockSuppList S u)).filter fun a => decide (blockValBool S Mat u a = t)).map
    fun a => clauseForList (blockSuppList S u) a

private theorem length_blockNeqCNF_le {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (t : ℕ) :
    (blockNeqCNF S Mat u t).length ≤ 2 ^ d := by
  calc
    (blockNeqCNF S Mat u t).length
        ≤ (allAssignsOn (blockSuppList S u)).length := by
      simp only [blockNeqCNF, List.length_map]
      exact List.length_filter_le _ _
    _ = 2 ^ (blockSuppList S u).length := length_allAssignsOn _
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (length_blockSuppList_le S u)

private theorem width_blockNeqCNF_le {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (t : ℕ) :
    ∀ c ∈ blockNeqCNF S Mat u t, c.width ≤ d := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
  exact (width_clauseForList_le _ a).trans (length_blockSuppList_le S u)

/-- `LOCAL-ITER(M, K) ∘ (M_u)` CNF formula on `Fin n`. -/
def localIterCNF {M b d n : ℕ} (hM : 0 < M) (K : ℕ)
    (S : Fin M → Fin d → Fin n) (Mat : Fin M → Fin b → Fin d → ZMod 2) : CNF (Fin n) :=
  -- Type 1: `val(0, x) ≠ 0`
  blockNeqCNF S Mat ⟨0, hM⟩ 0 ++
  -- Type 2: for every `u` and `t < 2^b` with `t > K ∨ u + t ≥ M`, `val(u, x) ≠ t`
  ((List.finRange M).flatMap fun u =>
    (List.range (2 ^ b)).flatMap fun t =>
      if K < t ∨ M ≤ u.val + t then blockNeqCNF S Mat u t else []) ++
  -- Type 3: for every `u` and `1 ≤ t ≤ K` with `u + t < M`, `val(u, x) = t → val(u + t, x) ≠ 0`
  ((List.finRange M).flatMap fun u =>
    (List.range (K + 1)).flatMap fun t =>
      if h : 1 ≤ t ∧ u.val + t < M then
        cnfOr (blockNeqCNF S Mat u t) (blockNeqCNF S Mat ⟨u.val + t, h.2⟩ 0)
      else [])

private theorem width_localIterCNF_le {M b d n : ℕ} (hM : 0 < M) (K : ℕ)
    (S : Fin M → Fin d → Fin n) (Mat : Fin M → Fin b → Fin d → ZMod 2) :
    ∀ c ∈ localIterCNF hM K S Mat, c.width ≤ 2 * d := by
  intro c hc
  simp only [localIterCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (h1 | ⟨u, _, t, _, h2⟩) | ⟨u, _, t, _, h3⟩
  · exact (width_blockNeqCNF_le S Mat _ 0 c h1).trans (by omega)
  · split_ifs at h2
    · exact (width_blockNeqCNF_le S Mat u t c h2).trans (by omega)
    · cases h2
  · split_ifs at h3 with h
    · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cnfOr.1 h3
      have hw1 := width_blockNeqCNF_le S Mat u t c₁ hc₁
      have hw2 := width_blockNeqCNF_le S Mat ⟨u.val + t, h.2⟩ 0 c₂ hc₂
      have hcard : (c₁ ++ c₂).width ≤ c₁.width + c₂.width := by
        simpa [Clause.width] using Finset.card_union_le c₁.toFinset c₂.toFinset
      omega
    · cases h3

private theorem length_localIterCNF_le {M b d n : ℕ} (hM : 0 < M) (K : ℕ)
    (S : Fin M → Fin d → Fin n) (Mat : Fin M → Fin b → Fin d → ZMod 2) :
    (localIterCNF hM K S Mat).length ≤
      2 ^ d + M * (2 ^ b * 2 ^ d) + M * ((K + 1) * 2 ^ (2 * d)) := by
  have h1 : (blockNeqCNF S Mat ⟨0, hM⟩ 0).length ≤ 2 ^ d := length_blockNeqCNF_le S Mat _ 0
  have hflat_le : ∀ {α β : Type} (L : List α) (f : α → List β) (B : ℕ),
      (∀ a ∈ L, (f a).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro α β L f B hf
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hf a List.mem_cons_self
      have hr := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
      omega
  have h2 : ((List.finRange M).flatMap fun u =>
      (List.range (2 ^ b)).flatMap fun t =>
        if K < t ∨ M ≤ u.val + t then blockNeqCNF S Mat u t else []).length ≤
      M * (2 ^ b * 2 ^ d) := by
    have houter := hflat_le (List.finRange M)
      (fun u => (List.range (2 ^ b)).flatMap fun t =>
        if K < t ∨ M ≤ u.val + t then blockNeqCNF S Mat u t else [])
      (2 ^ b * 2 ^ d) fun u _ => by
      have hinner := hflat_le (List.range (2 ^ b))
        (fun t => if K < t ∨ M ≤ u.val + t then blockNeqCNF S Mat u t else [])
        (2 ^ d) fun t _ => by
        split_ifs
        · exact length_blockNeqCNF_le S Mat u t
        · simp
      simpa using hinner
    simpa using houter
  have h3 : ((List.finRange M).flatMap fun u =>
      (List.range (K + 1)).flatMap fun t =>
        if h : 1 ≤ t ∧ u.val + t < M then
          cnfOr (blockNeqCNF S Mat u t) (blockNeqCNF S Mat ⟨u.val + t, h.2⟩ 0)
        else []).length ≤ M * ((K + 1) * 2 ^ (2 * d)) := by
    have houter := hflat_le (List.finRange M)
      (fun u => (List.range (K + 1)).flatMap fun t =>
        if h : 1 ≤ t ∧ u.val + t < M then
          cnfOr (blockNeqCNF S Mat u t) (blockNeqCNF S Mat ⟨u.val + t, h.2⟩ 0)
        else [])
      ((K + 1) * 2 ^ (2 * d)) fun u _ => by
      have hinner := hflat_le (List.range (K + 1))
        (fun t => if h : 1 ≤ t ∧ u.val + t < M then
          cnfOr (blockNeqCNF S Mat u t) (blockNeqCNF S Mat ⟨u.val + t, h.2⟩ 0)
        else [])
        (2 ^ (2 * d)) fun t _ => by
        split_ifs with h
        · have hlen_or : (cnfOr (blockNeqCNF S Mat u t) (blockNeqCNF S Mat ⟨u.val +
          t, h.2⟩ 0)).length =
              (blockNeqCNF S Mat u t).length * (blockNeqCNF S Mat ⟨u.val + t, h.2⟩ 0).length :=
            length_cnfOr _ _
          rw [hlen_or, show 2 * d = d + d by omega, pow_add]
          exact Nat.mul_le_mul (length_blockNeqCNF_le S Mat u t) (length_blockNeqCNF_le S Mat _ 0)
        · simp
      simpa using hinner
    simpa using houter
  simp only [localIterCNF, List.length_append]
  omega

/-- **Resolution refutation of `localIterCNF`**: width `≤ 3 * d` and size
`≤ (localIterCNF).length + (M + 1) * 2 ^ (2 * d) + 2 ^ d`. -/
private theorem localIterCNF_exists_refutation {M b d n : ℕ} (hM : 0 < M) (K : ℕ)
    (S : Fin M → Fin d → Fin n) (Mat : Fin M → Fin b → Fin d → ZMod 2) :
    ∃ R : ResRefutation (localIterCNF hM K S Mat),
      R.size ≤ (localIterCNF hM K S Mat).length + M * 2 ^ (2 * d) + 2 ^ d ∧
      R.width ≤ 3 * d := by
  set φ := localIterCNF hM K S Mat
  obtain ⟨ls₀, hp₀, hlen₀, hin₀, hall₀⟩ := isProof_load_list φ φ (fun _ h => h)
  have hw₀ : ∀ c ∈ ls₀, c.width ≤ 3 * d := fun c hc =>
    (width_localIterCNF_le hM K S Mat c (hall₀ c hc)).trans (by omega)
  -- Helper: clause-inclusion predicate for block `u` being forbidden to take any nonzero value.
  let HasNonzeroDeriv (ls : List (Clause (Fin n))) (u : Fin M) : Prop :=
    ∀ a : Fin n → Bool, blockValBool S Mat u a ≠ 0 →
      ∃ D ∈ ls, ∀ l ∈ D, l.1 ∈ blockSuppList S u ∧ l.2 = !(a l.1)
  -- Helper: derive `HasNonzeroDeriv` for one vertex `u` assuming it already holds for all `v > u`.
  have hstep_u : ∀ (u : Fin M) (ls : List (Clause (Fin n))),
      φ.IsProof ls → (∀ c ∈ ls₀, c ∈ ls) → (∀ c ∈ ls, c.width ≤ 3 * d) →
      (∀ v : Fin M, u.val < v.val → HasNonzeroDeriv ls v) →
      ∃ ls', φ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
        ls'.length ≤ ls.length + 2 ^ (2 * d) ∧
        (∀ c ∈ ls', c.width ≤ 3 * d) ∧
        HasNonzeroDeriv ls' u := by
    intro u ls hp hls0 hw hgt
    -- Iterate over `a ∈ allAssignsOn (blockSuppList S u)` to derive a subclause of `clauseForList
    -- (blockSuppList S u) a`
    -- whenever `blockValBool S Mat u a ≠ 0`.
    have hiter : ∀ (As : List (Fin n → Bool)),
        ∃ ls', φ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
          ls'.length ≤ ls.length + As.length * 2 ^ d ∧
          (∀ c ∈ ls', c.width ≤ 3 * d) ∧
          ∀ a ∈ As, blockValBool S Mat u a ≠ 0 →
            ∃ D ∈ ls', ∀ l ∈ D, l ∈ clauseForList (blockSuppList S u) a := by
      intro As
      induction As with
      | nil => exact ⟨ls, hp, fun _ h => h, by simp, hw, by simp⟩
      | cons a rest ih =>
        obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hw₁, hcov₁⟩ := ih
        by_cases hval0 : blockValBool S Mat u a = 0
        · refine ⟨ls₁, hp₁, hsub₁, ?_, hw₁, fun a' ha' hne => ?_⟩
          · rw [List.length_cons, Nat.succ_mul, ← add_assoc]
            exact hlen₁.trans (Nat.le_add_right _ _)
          · rcases List.mem_cons.1 ha' with rfl | ha'
            · exact absurd hval0 hne
            · exact hcov₁ a' ha' hne
        · set t := blockValBool S Mat u a
          have ht_lt : t < 2 ^ b := vecToNat_lt _
          by_cases hbound : K < t ∨ M ≤ u.val + t
          · -- Already a Type 2 axiom!
            -- Pick `a_rep ∈ allAssignsOn (blockSuppList S u)` agreeing with `a` on `blockSuppList S
            -- u`.
            obtain ⟨a_rep, ha_rep, hagree⟩ := exists_mem_allAssignsOn_agree (blockSuppList S u)
              (nodup_blockSuppList S u) a
            have hval_rep : blockValBool S Mat u a_rep = t := blockValBool_congr S Mat u hagree
            have hcl_eq : clauseForList (blockSuppList S u) a_rep =
                clauseForList (blockSuppList S u) a := by
              simp only [clauseForList]
              exact List.map_congr_left fun v hv => by rw [hagree v hv]
            have hmem_ax : clauseForList (blockSuppList S u) a ∈ φ := by
              rw [← hcl_eq]
              simp only [φ, localIterCNF, List.mem_append, List.mem_flatMap]
              left; right
              refine ⟨u, List.mem_finRange u, t, List.mem_range.2 ht_lt, ?_⟩
              simp only [hbound, ↓reduceIte]
              exact List.mem_map.2 ⟨a_rep, List.mem_filter.2 ⟨ha_rep, decide_eq_true hval_rep⟩, rfl⟩
            refine ⟨ls₁, hp₁, hsub₁, ?_, hw₁, fun a' ha' hne => ?_⟩
            · rw [List.length_cons, Nat.succ_mul, ← add_assoc]
              exact hlen₁.trans (Nat.le_add_right _ _)
            · rcases List.mem_cons.1 ha' with ha_eq | ha'
              · rw [ha_eq]
                exact ⟨clauseForList (blockSuppList S u) a, hsub₁ _ (hls0 _ (hin₀ _ hmem_ax)),
                  fun _ h => h⟩
              · exact hcov₁ a' ha' hne
          · -- `1 ≤ t ≤ K` and `u.val + t < M`: eliminate `blockSuppList S v` where `v = u + t`!
            push Not at hbound
            have ht1 : 1 ≤ t := Nat.pos_of_ne_zero hval0
            have hv_lt : u.val + t < M := hbound.2
            let v : Fin M := ⟨u.val + t, hv_lt⟩
            let Cu : Clause (Fin n) := clauseForList (blockSuppList S u) a
            have hcov_v : ∀ av : Fin n → Bool, ∃ D ∈ ls₁,
                ∀ l ∈ D, (l.1 ∈ blockSuppList S v ∧ l.2 = !(av l.1)) ∨ l ∈ Cu := by
              intro av
              by_cases hv0 : blockValBool S Mat v av = 0
              · -- Use Type 3 axiom!
                obtain ⟨au_rep, hau_rep, hagu⟩ := exists_mem_allAssignsOn_agree
                  (blockSuppList S u) (nodup_blockSuppList S u) a
                obtain ⟨av_rep, hav_rep, hagv⟩ := exists_mem_allAssignsOn_agree
                  (blockSuppList S v) (nodup_blockSuppList S v) av
                have hvu : blockValBool S Mat u au_rep = t := blockValBool_congr S Mat u hagu
                have hvv : blockValBool S Mat v av_rep = 0 :=
                  (blockValBool_congr S Mat v hagv).trans hv0
                have hclu : clauseForList (blockSuppList S u) au_rep = Cu :=
                  List.map_congr_left fun w hw => by rw [hagu w hw]
                have hmem_ax : Cu ++ clauseForList (blockSuppList S v) av_rep ∈ φ := by
                  rw [← hclu]
                  simp only [φ, localIterCNF, List.mem_append, List.mem_flatMap]
                  right
                  refine ⟨u, List.mem_finRange u, t, List.mem_range.2 (by omega), ?_⟩
                  have hcond : 1 ≤ t ∧ u.val + t < M := ⟨ht1, hv_lt⟩
                  simp only [hcond]
                  refine mem_cnfOr.2 ⟨clauseForList (blockSuppList S u) au_rep,
                    List.mem_map.2 ⟨au_rep, List.mem_filter.2 ⟨hau_rep, decide_eq_true hvu⟩, rfl⟩,
                    clauseForList (blockSuppList S v) av_rep,
                    List.mem_map.2 ⟨av_rep, List.mem_filter.2 ⟨hav_rep, decide_eq_true hvv⟩, rfl⟩,
                      rfl⟩
                refine ⟨Cu ++ clauseForList (blockSuppList S v) av_rep,
                  hsub₁ _ (hls0 _ (hin₀ _ hmem_ax)), fun l hl => ?_⟩
                rcases List.mem_append.1 hl with hlu | hlv
                · exact Or.inr hlu
                · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hlv
                  exact Or.inl ⟨hw, by rw [hagv w hw]⟩
              · -- Use IH `hgt v`!
                obtain ⟨D, hD, hDsub⟩ := hgt v (by change u.val < u.val + t; omega) av hv0
                exact ⟨D, hsub₁ D hD, fun l hl => Or.inl (hDsub l hl)⟩
            obtain ⟨ls₂, D', hp₂, hsub₂, hD', hlen₂, hnew₂, hD'sub⟩ :=
              res_eliminate_list (blockSuppList S v) (nodup_blockSuppList S v) Cu ls₁ hp₁ hcov_v
            have hpow_v : 2 ^ (blockSuppList S v).length - 1 ≤ 2 ^ d :=
              (Nat.sub_le _ 1).trans
                (Nat.pow_le_pow_right (by norm_num) (length_blockSuppList_le S v))
            refine ⟨ls₂, hp₂, fun c hc => hsub₂ c (hsub₁ c hc), ?_, ?_, fun a' ha' hne => ?_⟩
            · simp only [List.length_cons, Nat.succ_mul]
              omega
            · intro c hc
              rcases hnew₂ c hc with hc₁ | hcnew
              · exact hw₁ c hc₁
              · have hwc := clause_width_le_two_mul_add (blockSuppList S v) Cu c hcnew
                have hl1 := length_blockSuppList_le S v
                have hl2 : Cu.width ≤ d :=
                  (width_clauseForList_le _ a).trans (length_blockSuppList_le S u)
                omega
            · rcases List.mem_cons.1 ha' with rfl | ha'
              · exact ⟨D', hD', hD'sub⟩
              · obtain ⟨D, hD, hDsub⟩ := hcov₁ a' ha' hne
                exact ⟨D, hsub₂ D hD, hDsub⟩
    obtain ⟨ls', hp', hsub', hlen', hw', hcov'⟩ := hiter (allAssignsOn (blockSuppList S u))
    refine ⟨ls', hp', hsub', ?_, hw', fun a hne => ?_⟩
    · have hlen_as : (allAssignsOn (blockSuppList S u)).length ≤ 2 ^ d := by
        rw [length_allAssignsOn]
        exact Nat.pow_le_pow_right (by norm_num) (length_blockSuppList_le S u)
      have hprod : (allAssignsOn (blockSuppList S u)).length * 2 ^ d ≤ 2 ^ (2 * d) := by
        rw [show 2 * d = d + d by omega, pow_add]
        exact Nat.mul_le_mul_right _ hlen_as
      omega
    · obtain ⟨a_rep, ha_rep, hagree⟩ := exists_mem_allAssignsOn_agree
        (blockSuppList S u) (nodup_blockSuppList S u) a
      have hne_rep : blockValBool S Mat u a_rep ≠ 0 := by
        rwa [blockValBool_congr S Mat u hagree]
      obtain ⟨D, hD, hDsub⟩ := hcov' a_rep ha_rep hne_rep
      refine ⟨D, hD, fun l hl => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hDsub l hl)
      exact ⟨hw, by rw [hagree w hw]⟩
  -- Downward induction on `k` (number of top vertices `{M - k, …, M - 1}` already processed).
  have hdown : ∀ k : ℕ, k ≤ M →
      ∃ ls, φ.IsProof ls ∧ (∀ c ∈ ls₀, c ∈ ls) ∧
        ls.length ≤ ls₀.length + k * 2 ^ (2 * d) ∧
        (∀ c ∈ ls, c.width ≤ 3 * d) ∧
        ∀ u : Fin M, M - k ≤ u.val → HasNonzeroDeriv ls u := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨ls₀, hp₀, fun _ h => h, by simp, hw₀, fun u hu => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ls, hp, hls0, hlen, hw, hgt⟩ := ih (by omega)
      let u : Fin M := ⟨M - (k + 1), by omega⟩
      obtain ⟨ls', hp', hsub', hlen', hw', hu'⟩ := hstep_u u ls hp hls0 hw fun v hv =>
        hgt v (by dsimp only [u] at hv; omega)
      refine ⟨ls', hp', fun c hc => hsub' c (hls0 c hc), ?_, hw', fun v hv => ?_⟩
      · rw [Nat.succ_mul]; omega
      · by_cases heq : v.val = M - (k + 1)
        · have hv_eq : v = u := Fin.ext heq
          exact hv_eq ▸ hu'
        · have hv_gt : M - k ≤ v.val := by omega
          intro a hne
          obtain ⟨D, hD, hDsub⟩ := hgt v hv_gt a hne
          exact ⟨D, hsub' D hD, hDsub⟩
  obtain ⟨lsM, hpM, hls0M, hlenM, hwM, hallM⟩ := hdown M le_rfl
  -- Final elimination on block `0` with `C = []` derives `[]`.
  have hcov0 : ∀ a : Fin n → Bool, ∃ D ∈ lsM,
      ∀ l ∈ D, (l.1 ∈ blockSuppList S ⟨0, hM⟩ ∧ l.2 = !(a l.1)) ∨ l ∈ ([] : Clause (Fin n)) := by
    intro a
    by_cases hv0 : blockValBool S Mat ⟨0, hM⟩ a = 0
    · obtain ⟨a_rep, ha_rep, hagree⟩ := exists_mem_allAssignsOn_agree
        (blockSuppList S ⟨0, hM⟩) (nodup_blockSuppList S ⟨0, hM⟩) a
      have hv_rep : blockValBool S Mat ⟨0, hM⟩ a_rep = 0 :=
        (blockValBool_congr S Mat _ hagree).trans hv0
      have hmem_ax : clauseForList (blockSuppList S ⟨0, hM⟩) a_rep ∈ φ := by
        simp only [φ, localIterCNF, List.mem_append]
        left; left
        exact List.mem_map.2 ⟨a_rep, List.mem_filter.2 ⟨ha_rep, decide_eq_true hv_rep⟩, rfl⟩
      refine ⟨clauseForList (blockSuppList S ⟨0, hM⟩) a_rep, hls0M _ (hin₀ _ hmem_ax),
        fun l hl => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
      exact Or.inl ⟨hw, by rw [hagree w hw]⟩
    · obtain ⟨D, hD, hDsub⟩ := hallM ⟨0, hM⟩ (by omega) a hv0
      exact ⟨D, hD, fun l hl => Or.inl (hDsub l hl)⟩
  obtain ⟨lsF, DF, hpF, _, hDF, hlenF, hnewF, hDFsub⟩ :=
    res_eliminate_list (blockSuppList S ⟨0, hM⟩) (nodup_blockSuppList S ⟨0, hM⟩) [] lsM hpM hcov0
  have hDFnil : DF = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hDFsub l hl)
  subst hDFnil
  have hwF : ∀ c ∈ lsF, c.width ≤ 3 * d := by
    intro c hc
    rcases hnewF c hc with hcM | hcnew
    · exact hwM c hcM
    · have hwc := clause_width_le_two_mul_add (blockSuppList S ⟨0, hM⟩) [] c hcnew
      have hl := length_blockSuppList_le S ⟨0, hM⟩
      simp only [Clause.width_nil, add_zero] at hwc
      omega
  obtain ⟨R, hRsize, hRwidth⟩ := exists_resRefutation_of_isProof_width hpF hDF hwF
  have hpow0 : 2 ^ (blockSuppList S ⟨0, hM⟩).length - 1 ≤ 2 ^ d :=
    (Nat.sub_le _ 1).trans (Nat.pow_le_pow_right (by norm_num) (length_blockSuppList_le S _))
  refine ⟨R, hRsize.trans (by omega), hRwidth⟩

/-- **Bob's `(W, h)`-winning strategy on `localIterCNF`** under `HasLinearWeightExpansion`:
whenever `K = q + 1`, `W ≤ 3 * (q - 1)`, `K + 1 < 2 ^ b`, `h * (q + 1) < M`, and `b ≥ 1`,
`localIterCNF` admits a `(W, h)`-winning strategy. -/
private theorem localIterCNF_exists_winningStrategy {M b d n W q h : ℕ}
    (hM : 0 < M) (hb : 1 ≤ b) (hW3 : 3 ≤ W) (hWq : W ≤ 3 * (q - 1)) (hq1 : 1 ≤ q)
    (hKb : q + 2 ≤ 2 ^ b) (hhM : h * (q + 1) < M)
    (S : Fin M → Fin d → Fin n) (Mat : Fin M → Fin b → Fin d → ZMod 2)
    (hexp : HasLinearWeightExpansion S Mat W) :
    ∃ B, IsWinningStrategy (localIterCNF hM (q + 1) S Mat) W h B := by
  classical
  set K := q + 1
  let B : Set ((Fin n → Option Bool) × ℕ) :=
    {p | (partialDom p.1).card ≤ W ∧ p.2 ≤ h ∧
      ∃ (x : Fin n → ZMod 2) (vstar : ℕ),
        vstar ≤ p.2 * (q + 1) ∧
        (∀ v b', p.1 v = some b' → x v = boolToF2 b') ∧
        (⟨0, hM⟩ ∈ matClosure S Mat W (partialDom p.1) → 0 < blockValF2 S Mat ⟨0, hM⟩ x) ∧
        (∀ u ∈ matClosure S Mat W (partialDom p.1),
          blockValF2 S Mat u x ≤ K ∧ u.val + blockValF2 S Mat u x < M) ∧
        (∀ u ∈ matClosure S Mat W (partialDom p.1),
          0 < blockValF2 S Mat u x → u.val + blockValF2 S Mat u x ≤ vstar) ∧
        (∀ u ∈ matClosure S Mat W (partialDom p.1), ∀ u' ∈ matClosure S Mat W (partialDom p.1),
          0 < blockValF2 S Mat u x → u.val + blockValF2 S Mat u x = u'.val →
            0 < blockValF2 S Mat u' x)}
  -- Helper: if `ρ` falsifies `clauseForList (blockSuppList S u) a`, then
  -- `Finset.univ.image (S u) ⊆ partialDom ρ` and `blockValF2 S Mat u x = blockValBool S Mat u a`.
  have hfals_block : ∀ (ρ : Fin n → Option Bool) (x : Fin n → ZMod 2)
      (hx : ∀ v b', ρ v = some b' → x v = boolToF2 b') (u : Fin M) (a : Fin n → Bool),
      PartialFalsifies ρ (clauseForList (blockSuppList S u) a) →
      Finset.univ.image (S u) ⊆ partialDom ρ ∧ blockValF2 S Mat u x = blockValBool S Mat u a := by
    intro ρ x hx u a hf
    have hagree : ∀ v ∈ blockSuppList S u, ρ v = some (a v) := by
      intro v hv
      have h1 := hf (v, !(a v)) (List.mem_map.2 ⟨v, hv, rfl⟩)
      simpa using h1
    refine ⟨fun v hv => ?_, ?_⟩
    · have hvL := (mem_blockSuppList_iff S u v).2 hv
      exact (mem_partialDom_iff _ _).2 (by simp [hagree v hvL])
    · simp only [blockValF2, blockValBool, vecToNat]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evalForm_matRowForm_congr S Mat u r fun v hv => hx v (a v) (hagree v hv)]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · -- Base `(emptyPartial, 0) ∈ B`: `matClosure ∅ = ∅`.
    have hcl0 : matClosure S Mat W ∅ = ∅ := by
      have h3 := three_mul_card_matClosure_le S Mat hexp ∅
      rw [Finset.card_empty] at h3
      have : (matClosure S Mat W ∅).card = 0 := by omega
      exact Finset.card_eq_zero.1 this
    refine ⟨by simp, Nat.zero_le h, 0, 0, by simp,
      (fun _ _ h => by dsimp only at h; rw [emptyPartial_apply] at h; cases h),
      by simp [partialDom_empty, hcl0], by simp [partialDom_empty, hcl0],
      by simp [partialDom_empty, hcl0], by simp [partialDom_empty, hcl0]⟩
  · -- Validity and non-falsification of all clauses of `localIterCNF`.
    rintro ρ i ⟨hcard, hi, x, vstar, hvstar, hx, hS1, hS2, hS3, hS4⟩
    refine ⟨hcard, hi, fun c hc hf => ?_⟩
    simp only [localIterCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with (h1 | ⟨u, _, t, _, h2⟩) | ⟨u, _, t, _, h3⟩
    · -- Type 1: `val(0, x) = 0`, contradicting `hS1`.
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
      have hval : blockValBool S Mat ⟨0, hM⟩ a = 0 :=
        of_decide_eq_true (List.mem_filter.1 ha).2
      obtain ⟨hsub, hveq⟩ := hfals_block ρ x hx ⟨0, hM⟩ a hf
      have h0mem := mem_matClosure_of_support_subset S Mat hexp hb hcard hW3 hsub
      have hpos := hS1 h0mem
      omega
    · -- Type 2: `val(u, x) = t` with `K < t ∨ M ≤ u + t`, contradicting `hS2`.
      split_ifs at h2 with hcond
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h2
        have hval : blockValBool S Mat u a = t :=
          of_decide_eq_true (List.mem_filter.1 ha).2
        obtain ⟨hsub, hveq⟩ := hfals_block ρ x hx u a hf
        have humem := mem_matClosure_of_support_subset S Mat hexp hb hcard hW3 hsub
        have ⟨hleK, hltM⟩ := hS2 u humem
        omega
      · cases h2
    · -- Type 3: `val(u, x) = t ≥ 1` and `val(u + t, x) = 0`, contradicting `hS4`.
      split_ifs at h3 with hcond
      · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cnfOr.1 h3
        obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 hc₁
        obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 hc₂
        have hval₁ : blockValBool S Mat u a₁ = t :=
          of_decide_eq_true (List.mem_filter.1 ha₁).2
        have hval₂ : blockValBool S Mat ⟨u.val + t, hcond.2⟩ a₂ = 0 :=
          of_decide_eq_true (List.mem_filter.1 ha₂).2
        have hf₁ : PartialFalsifies ρ (clauseForList (blockSuppList S u) a₁) :=
          fun l hl => hf l (List.mem_append_left _ hl)
        have hf₂ : PartialFalsifies ρ (clauseForList (blockSuppList S ⟨u.val + t, hcond.2⟩) a₂) :=
          fun l hl => hf l (List.mem_append_right _ hl)
        obtain ⟨hsub₁, hveq₁⟩ := hfals_block ρ x hx u a₁ hf₁
        obtain ⟨hsub₂, hveq₂⟩ := hfals_block ρ x hx ⟨u.val + t, hcond.2⟩ a₂ hf₂
        have hu_mem := mem_matClosure_of_support_subset S Mat hexp hb hcard hW3 hsub₁
        have hv_mem := mem_matClosure_of_support_subset S Mat hexp hb hcard hW3 hsub₂
        have hpos := hS4 u hu_mem ⟨u.val + t, hcond.2⟩ hv_mem (by omega) (by simp [hveq₁, hval₁])
        omega
      · cases h3
  · -- Downward closure via monotonicity of `matClosure`.
    rintro ρ ρ' i ⟨hcard, hi, x, vstar, hvstar, hx, hS1, hS2, hS3, hS4⟩ hsub
    have hdom_sub : partialDom ρ' ⊆ partialDom ρ := hsub.dom_subset
    have hcl_sub : matClosure S Mat W (partialDom ρ') ⊆ matClosure S Mat W (partialDom ρ) :=
      matClosure_mono S Mat hexp hdom_sub hcard
    exact ⟨(Finset.card_le_card hdom_sub).trans hcard, hi, x, vstar, hvstar,
      fun v b' hv => hx v b' (hsub v b' hv),
      fun h0 => hS1 (hcl_sub h0),
      fun u hu => hS2 u (hcl_sub hu),
      fun u hu => hS3 u (hcl_sub hu),
      fun u hu u' hu' => hS4 u (hcl_sub hu) u' (hcl_sub hu')⟩
  · -- Extension when `|(partialDom ρ)| < W`, `i < h`, `ρ v₀ = none`.
    rintro ρ i ⟨hcard, hi, x, vstar, hvstar, hx, hS1, hS2, hS3, hS4⟩ hltW hlth v₀ hv₀
    dsimp only at hvstar
    change h * (q + 1) < M at hhM
    set J := partialDom ρ
    set J' := insert v₀ J
    have hJ'_card : J'.card ≤ W := by
      rw [Finset.card_insert_of_notMem (by rw [mem_partialDom_iff, hv₀]; simp)]
      omega
    set A := matClosure S Mat W J
    set A' := matClosure S Mat W J'
    have hA_sub_A' : A ⊆ A' := matClosure_mono S Mat hexp (Finset.subset_insert v₀ J) hJ'_card
    set Bnew := A' \ A
    have hdisj : Disjoint A Bnew := Finset.disjoint_sdiff
    have hunion : A ∪ Bnew = A' := Finset.union_sdiff_of_subset hA_sub_A'
    have hA'_card_lt : A'.card + 1 ≤ q := by
      have h3 : 3 * A'.card ≤ J'.card := three_mul_card_matClosure_le S Mat hexp J'
      omega
    -- Forced newly closed blocks: `u = 0` or pointed to from some active `u₀ ∈ A`.
    let isForced (u : Fin M) : Prop :=
      u = ⟨0, hM⟩ ∨ ∃ u₀ ∈ A, 0 < blockValF2 S Mat u₀ x ∧ u₀.val + blockValF2 S Mat u₀ x = u.val
    -- For every `u ∈ Bnew` with `isForced u`, pick a jump `t ∈ {1, …, A'.card + 1}` avoiding `A'`.
    have hjump_ex : ∀ u : Fin M, ∃ t : ℕ, 1 ≤ t ∧ t ≤ A'.card + 1 ∧
        ∀ u' ∈ A', u'.val ≠ u.val + t := fun u => by
      let I : Finset ℕ := (Finset.Icc 1 (A'.card + 1)).image (fun t => u.val + t)
      have hI_card : I.card = A'.card + 1 := by
        rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by omega), Nat.card_Icc]
        omega
      let Img : Finset ℕ := A'.image Fin.val
      have hImg_card : Img.card ≤ A'.card := Finset.card_image_le
      have hlt : Img.card < I.card := by omega
      obtain ⟨y, hyI, hyNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨t, htI, rfl⟩ := Finset.mem_image.1 hyI
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 htI
      refine ⟨t, ht1, ht2, fun u' hu' heq => hyNot (Finset.mem_image.2 ⟨u', hu', heq⟩)⟩
    choose jumpOf hjump_pos hjump_le hjump_avoid using hjump_ex
    let targetNat (u : Bnew) : ℕ := if isForced u.1 then jumpOf u.1 else 0
    have htarget_lt : ∀ u : Bnew, targetNat u < 2 ^ b := fun u => by
      dsimp only [targetNat]
      split_ifs
      · have := hjump_le u.1; omega
      · exact Nat.one_le_pow b 2 (by norm_num)
    let β : Bnew → Fin b → ZMod 2 := fun u => natToVec (targetNat u)
    obtain ⟨x', hx'_J, hx'_A, hx'_B⟩ := exists_extend_independent_off_matClosure S Mat
      (W := W) hdisj (by rw [hunion]; exact (matClosure_spec S Mat (W := W) J').1) x β
    have hval_A : ∀ u ∈ A, blockValF2 S Mat u x' = blockValF2 S Mat u x := fun u hu => by
      simp only [blockValF2, vecToNat]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hx'_A u hu r]
    have hval_B : ∀ u : Bnew, blockValF2 S Mat u.1 x' = targetNat u := fun u => by
      have heq : (fun r => evalForm (matRowForm S Mat u.1 r) x') = natToVec (targetNat u) :=
        funext fun r => hx'_B u r
      rw [blockValF2, heq, vecToNat_natToVec (htarget_lt u)]
    let a : Bool := f2ToBool (x' v₀)
    have hdom_upd : partialDom (Function.update ρ v₀ (some a)) = J' := by
      rw [partialDom_update_some]
    refine ⟨a, ?_, by omega, x', (i + 1) * (q + 1), le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdom_upd]; exact hJ'_card
    · intro v b' hv
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        simp only [Function.update_self, Option.some.injEq] at hv
        subst hv; simp [a]
      · simp only [Function.update_of_ne hvv₀] at hv
        have hvJ : v ∈ J := (mem_partialDom_iff _ _).2 (by simp [hv])
        rw [hx'_J v hvJ, hx v b' hv]
    · rw [hdom_upd]
      intro h0A'
      by_cases h0A : ⟨0, hM⟩ ∈ A
      · rw [hval_A _ h0A]; exact hS1 h0A
      · have h0B : ⟨0, hM⟩ ∈ Bnew := Finset.mem_sdiff.2 ⟨h0A', h0A⟩
        rw [hval_B ⟨⟨0, hM⟩, h0B⟩]
        have hf : isForced ⟨0, hM⟩ := Or.inl rfl
        simp only [targetNat, hf, ↓reduceIte]
        exact hjump_pos _
    · rw [hdom_upd]
      intro u huA'
      by_cases huA : u ∈ A
      · rw [hval_A u huA]; exact hS2 u huA
      · have huB : u ∈ Bnew := Finset.mem_sdiff.2 ⟨huA', huA⟩
        rw [hval_B ⟨u, huB⟩]
        dsimp only [targetNat]
        split_ifs with hf
        · have hu_le_vstar : u.val ≤ vstar := by
            rcases hf with rfl | ⟨u₀, hu₀A, hpos₀, heq₀⟩
            · exact Nat.zero_le _
            · have := hS3 u₀ hu₀A hpos₀; omega
          have h1 := hjump_le u
          have h2 : (i + 1) * (q + 1) ≤ h * (q + 1) := Nat.mul_le_mul_right _ hlth
          have hmul : (i + 1) * (q + 1) = i * (q + 1) + (q + 1) := by ring
          have hK_eq : K = q + 1 := rfl
          omega
        · exact ⟨Nat.zero_le _, by simp⟩
    · rw [hdom_upd]
      intro u huA' hpos
      by_cases huA : u ∈ A
      · rw [hval_A u huA] at hpos ⊢
        have := hS3 u huA hpos
        have hstep : i * (q + 1) ≤ (i + 1) * (q + 1) := Nat.mul_le_mul_right _ (Nat.le_succ i)
        omega
      · have huB : u ∈ Bnew := Finset.mem_sdiff.2 ⟨huA', huA⟩
        rw [hval_B ⟨u, huB⟩] at hpos ⊢
        dsimp only [targetNat] at hpos ⊢
        split_ifs at hpos ⊢ with hf
        · have hu_le_vstar : u.val ≤ vstar := by
            rcases hf with rfl | ⟨u₀, hu₀A, hpos₀, heq₀⟩
            · exact Nat.zero_le _
            · have := hS3 u₀ hu₀A hpos₀; omega
          have h1 := hjump_le u
          have hmul : (i + 1) * (q + 1) = i * (q + 1) + (q + 1) := by ring
          omega
        · omega
    · rw [hdom_upd]
      intro u huA' u' hu'A' hpos heq
      by_cases huA : u ∈ A
      · rw [hval_A u huA] at hpos heq
        by_cases hu'A : u' ∈ A
        · rw [hval_A u' hu'A]
          exact hS4 u huA u' hu'A hpos heq
        · have hu'B : u' ∈ Bnew := Finset.mem_sdiff.2 ⟨hu'A', hu'A⟩
          rw [hval_B ⟨u', hu'B⟩]
          have hf' : isForced u' := Or.inr ⟨u, huA, hpos, heq⟩
          simp only [targetNat, hf', ↓reduceIte]
          exact hjump_pos u'
      · have huB : u ∈ Bnew := Finset.mem_sdiff.2 ⟨huA', huA⟩
        rw [hval_B ⟨u, huB⟩] at hpos heq
        dsimp only [targetNat] at hpos heq
        split_ifs at hpos heq with hf
        · exact absurd heq.symm (hjump_avoid u u' hu'A')
        · omega

end LocalIter

/-! ### Theorem 6.3: Buss–Thapen Supercritical Resolution Width–Depth Tradeoff -/

/-- Threshold `2 ^ 48` above which `localIterCNF` parameters satisfy all counting inequalities. -/
def supercriticalThreshold : ℕ := 2 ^ 48

/-- Parameter verification for `n ≥ 2 ^ 48`. -/
private theorem large_n_params {n : ℕ} (hn : supercriticalThreshold ≤ n) :
    let q := Nat.ceil ((n : ℝ) / (80 * Real.log (n : ℝ))) + 2
    let w := 2 * q
    let W := w + 1
    let b := Nat.log 2 (q + 2) + 1
    let M := 2 ^ (3 * b + 5)
    let h := (M - 1) / (q + 1)
    (n : ℝ) / (40 * Real.log (n : ℝ)) ≤ (w : ℝ) ∧
    (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) < (h : ℝ) ∧
    34 ≤ b ∧
    18 * b * W ≤ n ∧
    2 ^ b ≤ n ∧
    (b : ℝ) ≤ (5 / 3 : ℝ) * Real.log (n : ℝ) ∧
    W ≤ 3 * (q - 1) ∧
    q + 2 ≤ 2 ^ b ∧
    h * (q + 1) < M := by
  intro q w W b M h
  have hst : 0 < supercriticalThreshold := by unfold supercriticalThreshold; norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le hst hn
    exact_mod_cast this
  have hlog2_pos : (3 : ℝ) / 5 < Real.log 2 := three_fifths_lt_log_two
  have hn_ge_pow : ((2 : ℝ) ^ 48) ≤ (n : ℝ) := by
    have : 2 ^ 48 ≤ n := hn
    exact_mod_cast this
  have hlog_ge : (28 : ℝ) < Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 48) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_ge_pow
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Upper bound on `log n`: `log n ≤ 38 + n / 2^38`, hence `80 * 2^33 * log n < n`!
  have hlog_le : Real.log (n : ℝ) ≤ 41 + (n : ℝ) / (2 : ℝ) ^ 41 := by
    have hdiv_pos : 0 < (n : ℝ) / (2 : ℝ) ^ 41 := by positivity
    have hsplit : Real.log (n : ℝ) =
      Real.log ((2 : ℝ) ^ 41) + Real.log ((n : ℝ) / (2 : ℝ) ^ 41) := by
      rw [← Real.log_mul (by positivity) hdiv_pos.ne']
      congr 1; field_simp
    have h1 : Real.log ((2 : ℝ) ^ 41) ≤ 41 := by
      rw [Real.log_pow]; push_cast; linarith [log_two_le_one]
    have h2 : Real.log ((n : ℝ) / (2 : ℝ) ^ 41) ≤ (n : ℝ) / (2 : ℝ) ^ 41 := by
      linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    rw [hsplit]
    exact add_le_add h1 h2
  have hq_big : (2 : ℝ) ^ 33 ≤ (n : ℝ) / (80 * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ 33 * (80 * Real.log (n : ℝ)) ≤
        (2 : ℝ) ^ 33 * (80 * (41 + (n : ℝ) / (2 : ℝ) ^ 41)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (by positivity)
    have h2 : (2 : ℝ) ^ 33 * (80 * (41 + (n : ℝ) / (2 : ℝ) ^ 41)) =
        (2 : ℝ) ^ 33 * 3280 + (80 / (2 : ℝ) ^ 8) * (n : ℝ) := by ring
    have h3 : (2 : ℝ) ^ 33 * 3280 ≤ (1 : ℝ) / 2 * (n : ℝ) := by
      have : (2 : ℝ) ^ 33 * 3280 ≤ (1 : ℝ) / 2 * (2 : ℝ) ^ 48 := by norm_num
      linarith
    linarith
  have hq_nat_big : 2 ^ 33 ≤ q := by
    have h1 : (2 : ℝ) ^ 33 ≤ (Nat.ceil ((n : ℝ) / (80 * Real.log (n : ℝ))) : ℝ) :=
      hq_big.trans (Nat.le_ceil _)
    have h2 : 2 ^ 33 ≤ Nat.ceil ((n : ℝ) / (80 * Real.log (n : ℝ))) := by exact_mod_cast h1
    omega
  have hb_ge34 : 34 ≤ b := by
    have hlog2 : 33 ≤ Nat.log 2 (q + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hKb : q + 2 ≤ 2 ^ b :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q + 2))
  have h2b_le : 2 ^ b ≤ 2 * (q + 2) := by
    have h1 := Nat.pow_log_le_self 2 (show q + 2 ≠ 0 by omega)
    change 2 ^ (Nat.log 2 (q + 2) + 1) ≤ 2 * (q + 2)
    rw [pow_succ']
    omega
  -- Upper bound `q ≤ n / (79 * log n)` and `W ≤ n / (39 * log n)`.
  have hq_upper : (q : ℝ) ≤ (n : ℝ) / (79 * Real.log (n : ℝ)) := by
    have hceil : (Nat.ceil ((n : ℝ) / (80 * Real.log (n : ℝ))) : ℝ) <
        (n : ℝ) / (80 * Real.log (n : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hq_lt : (q : ℝ) < (n : ℝ) / (80 * Real.log (n : ℝ)) + 3 := by
      simp only [q, Nat.cast_add, Nat.cast_ofNat]; linarith
    have h3 : (3 : ℝ) ≤ (n : ℝ) / (79 * Real.log (n : ℝ)) - (n : ℝ) / (80 * Real.log (n : ℝ)) := by
      have hdiff : (n : ℝ) / (79 * Real.log (n : ℝ)) - (n : ℝ) / (80 * Real.log (n : ℝ)) =
          (1 / 79 : ℝ) * ((n : ℝ) / (80 * Real.log (n : ℝ))) := by
        field_simp [hlog_pos.ne']; ring
      rw [hdiff]
      have : (2 : ℝ) ^ 33 ≥ 300 := by norm_num
      linarith
    linarith
  have hW_upper : (W : ℝ) ≤ (n : ℝ) / (39 * Real.log (n : ℝ)) := by
    have h1 : (W : ℝ) = 2 * (q : ℝ) + 1 := by simp only [W, w]; push_cast; ring
    have h2 : (1 : ℝ) ≤
      (n : ℝ) / (39 * Real.log (n : ℝ)) - 2 * ((n : ℝ) / (79 * Real.log (n : ℝ))) := by
      have hdiff : (n : ℝ) / (39 * Real.log (n : ℝ)) - 2 * ((n : ℝ) / (79 * Real.log (n : ℝ))) =
          (80 / (39 * 79) : ℝ) * ((n : ℝ) / (80 * Real.log (n : ℝ))) := by
        field_simp [hlog_pos.ne']; ring
      rw [hdiff]
      have : (2 : ℝ) ^ 33 ≥ 1000 := by norm_num
      linarith
    linarith
  have h2b_le_n : 2 ^ b ≤ n := by
    have h1 : (2 * (q + 2) : ℝ) ≤ (n : ℝ) := by
      have hW_lt : (2 * (q + 2) : ℝ) ≤ (n : ℝ) / (39 * Real.log (n : ℝ)) + 3 := by
        have : (2 * (q + 2) : ℝ) = (W : ℝ) + 3 := by simp only [W, w]; push_cast; ring
        linarith
      have hdiv : (n : ℝ) / (39 * Real.log (n : ℝ)) ≤ (n : ℝ) / 100 := by
        refine div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by linarith)
      linarith
    have h2 : ((2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) :=
      (Nat.cast_le.2 h2b_le).trans (by push_cast; exact h1)
    exact_mod_cast h2
  have hb_log : (b : ℝ) ≤ (5 / 3 : ℝ) * Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ b ≤ (n : ℝ) := by exact_mod_cast h2b_le_n
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hmul : (b : ℝ) * ((3 : ℝ) / 5) < (b : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_pos (by exact_mod_cast (by omega : 0 < b))
    linarith
  have h18_le : 18 * b * W ≤ n := by
    have hr : (18 * (b : ℝ) * (W : ℝ)) ≤ (n : ℝ) := by
      calc
        18 * (b : ℝ) * (W : ℝ)
            ≤ 18 * ((5 / 3 : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) / (39 * Real.log (n : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb_log (by norm_num)) hW_upper
            (Nat.cast_nonneg _) (by positivity)
        _ = (30 / 39 : ℝ) * (n : ℝ) := by field_simp [hlog_pos.ne']; ring
        _ ≤ (n : ℝ) := by linarith
    exact_mod_cast hr
  have hw_ge : (n : ℝ) / (40 * Real.log (n : ℝ)) ≤ (w : ℝ) := by
    have h1 : (n : ℝ) / (80 * Real.log (n : ℝ)) ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by simp [q])
    simp only [w, Nat.cast_mul, Nat.cast_ofNat]
    have heq : (n : ℝ) / (40 * Real.log (n : ℝ)) = 2 * ((n : ℝ) / (80 * Real.log (n : ℝ))) := by
      field_simp [hlog_pos.ne']; ring
    linarith
  have hh_gt : (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) < (h : ℝ) := by
    -- `M = 32 * (2^b)^3 ≥ 32 * (q + 2)^3`, so `h = (M - 1) / (q + 1) ≥ 16 * (q + 1)^2`.
    have hM_ge : 32 * (q + 2) ^ 3 ≤ M := by
      have hM_eq : M = 32 * (2 ^ b) ^ 3 := by
        change 2 ^ (3 * b + 5) = 32 * (2 ^ b) ^ 3
        rw [pow_add, ← pow_mul, mul_comm 3 b, mul_comm _ (2 ^ 5)]
        rfl
      rw [hM_eq]
      exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hKb 3)
    have hM1 : 16 * (q + 1) ^ 3 ≤ M - 1 := by
      have h1 : 16 * (q + 1) ^ 3 + 1 ≤ 32 * (q + 2) ^ 3 := by
        have : (q + 1) ^ 3 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have : 1 ≤ (q + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        omega
      omega
    have hh_ge : 16 * (q + 1) ^ 2 ≤ h := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < q + 1)).2 ?_
      calc
        16 * (q + 1) ^ 2 * (q + 1) = 16 * (q + 1) ^ 3 := by ring
        _ ≤ M - 1 := hM1
    have hq_strict : (n : ℝ) / (80 * Real.log (n : ℝ)) < (q + 1 : ℝ) := by
      have h1 := Nat.le_ceil ((n : ℝ) / (80 * Real.log (n : ℝ)))
      simp only [q, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hsq : ((n : ℝ) / (80 * Real.log (n : ℝ))) ^ 2 < ((q + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have hpos_lhs : 0 < (n : ℝ) / (80 * Real.log (n : ℝ)) :=
        div_pos hn_pos (mul_pos (by norm_num) hlog_pos)
      exact sq_lt_sq' (by linarith) hq_strict
    have h16 : (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) =
        16 * ((n : ℝ) / (80 * Real.log (n : ℝ))) ^ 2 := by
      field_simp [hlog_pos.ne']; ring
    have hh_r : (16 : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 ≤ (h : ℝ) := by exact_mod_cast hh_ge
    linarith
  have hhM : h * (q + 1) < M := by
    have h1 : h * (q + 1) ≤ M - 1 := Nat.div_mul_le_self (M - 1) (q + 1)
    have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
    omega
  refine ⟨hw_ge, hh_gt, hb_ge34, h18_le, h2b_le_n, hb_log, by omega, hKb, hhM⟩

private theorem eval_eq_true_of_isProof {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (hp : φ.IsProof ls) {σ : V → Bool} (hσ : φ.eval σ = true) :
    ∀ c ∈ ls, c.eval σ = true := by
  induction hp with
  | nil => simp
  | mem _ hc ih =>
    intro c hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc
    · exact ih c hc'
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    intro c hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · rw [Clause.eval_eq_true_iff]
      have h1 := (Clause.eval_eq_true_iff _ _).1 (ih _ h₁)
      have h2 := (Clause.eval_eq_true_iff _ _).1 (ih _ h₂)
      cases hv : σ v
      · obtain ⟨l, hl, hle⟩ := h1
        have hne : l ≠ (v, true) := by rintro rfl; simp_all
        exact ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hle⟩
      · obtain ⟨l, hl, hle⟩ := h2
        have hne : l ≠ (v, false) := by rintro rfl; simp_all
        exact ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hle⟩
    · exact ih c hc'

private theorem pow_poly_bounds {b n : ℕ} (h2b : 2 ^ b ≤ n) :
    2 ^ (3 * b + 5) ≤ 32 * n ^ 3 ∧ 2 ^ (24 * b) ≤ n ^ 24 ∧ 2 ^ (2 * (24 * b)) ≤ n ^ 48 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 ^ (3 * b + 5) = 32 * (2 ^ b) ^ 3 := by
      rw [pow_add, ← pow_mul, mul_comm 3 b, mul_comm _ (2 ^ 5)]; rfl
    rw [h1]; exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h2b 3)
  · have h1 : 2 ^ (24 * b) = (2 ^ b) ^ 24 := by rw [← pow_mul, mul_comm b 24]
    rw [h1]; exact Nat.pow_le_pow_left h2b 24
  · have h1 : 2 ^ (2 * (24 * b)) = (2 ^ b) ^ 48 := by
      rw [show 2 * (24 * b) = b * 48 by ring, pow_mul]
    rw [h1]; exact Nat.pow_le_pow_left h2b 48

/-- Helper assembling the `localIterCNF` witness with abstract `M` and `d` so `2 ^ (3 * b + 5)`
is never reduced during elaboration. -/
private theorem large_n_formula_exists {n q w b M d h : ℕ}
    (hM_pos : 0 < M) (hn1 : 1 ≤ n)
    (hw_ge : (n : ℝ) / (40 * Real.log (n : ℝ)) ≤ (w : ℝ))
    (hh_gt : (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) < (h : ℝ))
    (hb1 : 1 ≤ b) (h2b_le_n : 2 ^ b ≤ n)
    (hb_log : (b : ℝ) ≤ (5 / 3 : ℝ) * Real.log (n : ℝ))
    (hq1 : 1 ≤ q) (hW3 : 3 ≤ w + 1) (hWq : w + 1 ≤ 3 * (q - 1))
    (hKb : q + 2 ≤ 2 ^ b) (hhM : h * (q + 1) < M)
    (hM_poly : M ≤ 32 * n ^ 3) (h2d_poly : 2 ^ d ≤ n ^ 24) (h22d_poly : 2 ^ (2 * d) ≤ n ^ 48)
    (hd_eq : d = 24 * b)
    (S : Fin M → Fin d → Fin n) (Mat : Fin M → Fin b → Fin d → ZMod 2)
    (hMat : HasLinearWeightExpansion S Mat (w + 1)) :
    ∃ φ : CNF (Fin n),
      ¬ φ.Satisfiable ∧
      (∀ c ∈ φ, (c.width : ℝ) ≤ 120 * (Real.log (n : ℝ) + 1)) ∧
      φ.length ≤ 128 * n ^ 53 ∧
      (∃ R : ResRefutation φ,
        R.size ≤ 256 * n ^ 53 ∧ (R.width : ℝ) ≤ 120 * (Real.log (n : ℝ) + 1)) ∧
      (∀ R : ResRefutation φ,
        (R.width : ℝ) ≤ (n : ℝ) / (40 * Real.log (n : ℝ)) →
          (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) < (R.depth : ℝ)) := by
  let φ := localIterCNF hM_pos (q + 1) S Mat
  obtain ⟨R₀, hR₀size, hR₀width⟩ := localIterCNF_exists_refutation hM_pos (q + 1) S Mat
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    obtain ⟨ls, hp, hnil, _⟩ := R₀.refutableInWidthDepth.exists_isProof
    have hfalse := eval_eq_true_of_isProof hp hσ [] hnil
    simp at hfalse
  have h3d_log : (3 * d : ℝ) ≤ 120 * (Real.log (n : ℝ) + 1) := by
    have : (3 * d : ℝ) = 72 * (b : ℝ) := by rw [hd_eq]; push_cast; ring
    rw [this]
    linarith
  have hq_le_n : q + 2 ≤ n := hKb.trans h2b_le_n
  have hlen_poly : φ.length ≤ 128 * n ^ 53 := by
    have h1 : φ.length ≤ 2 ^ d + M * (2 ^ b * 2 ^ d) + M * ((q + 2) * 2 ^ (2 * d)) :=
      length_localIterCNF_le hM_pos (q + 1) S Mat
    have ht1 : 2 ^ d ≤ n ^ 53 := h2d_poly.trans (Nat.pow_le_pow_right hn1 (by omega))
    have ht2 : M * (2 ^ b * 2 ^ d) ≤ 32 * n ^ 53 := by
      calc
        M * (2 ^ b * 2 ^ d) ≤ (32 * n ^ 3) * (n * n ^ 24) :=
          Nat.mul_le_mul hM_poly (Nat.mul_le_mul h2b_le_n h2d_poly)
        _ = 32 * n ^ 28 := by ring
        _ ≤ 32 * n ^ 53 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hn1 (by omega))
    have ht3 : M * ((q + 2) * 2 ^ (2 * d)) ≤ 32 * n ^ 53 := by
      calc
        M * ((q + 2) * 2 ^ (2 * d)) ≤ (32 * n ^ 3) * (n * n ^ 48) :=
          Nat.mul_le_mul hM_poly (Nat.mul_le_mul hq_le_n h22d_poly)
        _ = 32 * n ^ 52 := by ring
        _ ≤ 32 * n ^ 53 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hn1 (by omega))
    omega
  have hR₀_poly : R₀.size ≤ 256 * n ^ 53 := by
    have hR₀size' : R₀.size ≤ φ.length + M * 2 ^ (2 * d) + 2 ^ d := hR₀size
    have ht1 : M * 2 ^ (2 * d) ≤ 32 * n ^ 53 := by
      calc
        M * 2 ^ (2 * d) ≤ (32 * n ^ 3) * n ^ 48 := Nat.mul_le_mul hM_poly h22d_poly
        _ = 32 * n ^ 51 := by ring
        _ ≤ 32 * n ^ 53 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hn1 (by omega))
    have ht2 : 2 ^ d ≤ n ^ 53 := h2d_poly.trans (Nat.pow_le_pow_right hn1 (by omega))
    omega
  obtain ⟨B, hB⟩ := localIterCNF_exists_winningStrategy hM_pos hb1 hW3 hWq hq1 hKb hhM S Mat hMat
  have hno : ¬ RefutableInWidthDepth φ w h :=
    not_refutableInWidthDepth_of_winningStrategy hB
  have hR₀w_real : (R₀.width : ℝ) ≤ (3 * d : ℝ) := by exact_mod_cast hR₀width
  refine ⟨φ, hunsat, ?_, hlen_poly, ⟨R₀, hR₀_poly, hR₀w_real.trans h3d_log⟩, ?_⟩
  · intro c hc
    have hcw : c.width ≤ 3 * d :=
      (width_localIterCNF_le hM_pos (q + 1) S Mat c hc).trans (by omega)
    have hcw_real : (c.width : ℝ) ≤ (3 * d : ℝ) := by exact_mod_cast hcw
    exact hcw_real.trans h3d_log
  · intro R hRw
    have hRw_nat : R.width ≤ w := by exact_mod_cast (hRw.trans hw_ge)
    have hRd_gt : h < R.depth := by
      by_contra hle
      push Not at hle
      exact hno ((R.refutableInWidthDepth.mono_width hRw_nat).mono_depth hle)
    exact lt_trans hh_gt (Nat.cast_lt.2 hRd_gt)

/-- **Theorem 6.3 ([14, 29], Buss–Thapen supercritical Resolution width–depth tradeoff)**:
there exists a family `{Ψ_n}` of unsatisfiable CNF formulas on `Fin n` and explicit universal
constants `C_w, C_s, deg` such that for every `n ≥ 1`:
1. `Ψ n` is unsatisfiable;
2. every clause of `Ψ n` has width at most `C_w * (Real.log n + 1)`;
3. `Ψ n` has at most `C_s * n ^ deg` clauses and admits a resolution refutation `R` of size at
   most `C_s * n ^ deg` and width at most `C_w * (Real.log n + 1)`;
4. for every `n ≥ 2`, every resolution refutation `R` of `Ψ n` with
   `(R.width : ℝ) ≤ (n : ℝ) / (40 * Real.log n)` has
   `(n : ℝ) ^ 2 / (400 * (Real.log n) ^ 2) < (R.depth : ℝ)`. -/
theorem exists_supercritical_resolution_width_depth :
    ∃ (Ψ : ∀ n : ℕ, CNF (Fin n)) (C_w : ℝ) (C_s deg : ℕ),
      0 < C_w ∧ 0 < C_s ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ (Ψ n).Satisfiable ∧
        (∀ c ∈ Ψ n, (c.width : ℝ) ≤ C_w * (Real.log (n : ℝ) + 1)) ∧
        (Ψ n).length ≤ C_s * n ^ deg ∧
        (∃ R : ResRefutation (Ψ n),
          R.size ≤ C_s * n ^ deg ∧ (R.width : ℝ) ≤ C_w * (Real.log (n : ℝ) + 1)) ∧
        (2 ≤ n → ∀ R : ResRefutation (Ψ n),
          (R.width : ℝ) ≤ (n : ℝ) / (40 * Real.log (n : ℝ)) →
            (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) < (R.depth : ℝ)) := by
  classical
  have hst1 : 1 ≤ supercriticalThreshold := by unfold supercriticalThreshold; norm_num
  -- Construct `Ψ n` for each `n`: `completeCNF n` for `n < 2^48`, `localIterCNF` for `n ≥ 2^48`.
  have hex_large : ∀ n : ℕ, supercriticalThreshold ≤ n →
      ∃ φ : CNF (Fin n),
        ¬ φ.Satisfiable ∧
        (∀ c ∈ φ, (c.width : ℝ) ≤ 120 * (Real.log (n : ℝ) + 1)) ∧
        φ.length ≤ 128 * n ^ 53 ∧
        (∃ R : ResRefutation φ,
          R.size ≤ 256 * n ^ 53 ∧ (R.width : ℝ) ≤ 120 * (Real.log (n : ℝ) + 1)) ∧
        (∀ R : ResRefutation φ,
          (R.width : ℝ) ≤ (n : ℝ) / (40 * Real.log (n : ℝ)) →
            (n : ℝ) ^ 2 / (400 * (Real.log (n : ℝ)) ^ 2) < (R.depth : ℝ)) := by
    intro n hn
    obtain ⟨hw_ge, hh_gt, hb_ge34, h18_le, h2b_le_n, hb_log, hWq, hKb, hhM⟩ := large_n_params hn
    set q := Nat.ceil ((n : ℝ) / (80 * Real.log (n : ℝ))) + 2
    set w := 2 * q
    set W := w + 1
    set b := Nat.log 2 (q + 2) + 1
    have hM_pos : 0 < 2 ^ (3 * b + 5) := Nat.pos_of_ne_zero (by positivity)
    have hn1 : 1 ≤ n := le_trans hst1 hn
    have hW1 : 1 ≤ W := by omega
    obtain ⟨S, hS⟩ := exists_expander_supports hb_ge34 hW1 h18_le
    obtain ⟨Mat, hMat⟩ := exists_linear_expander_matrices hb_ge34 S hS
    obtain ⟨hM_poly, h2d_poly, h22d_poly⟩ := pow_poly_bounds h2b_le_n
    exact large_n_formula_exists hM_pos hn1 hw_ge hh_gt (by omega) h2b_le_n hb_log
      (by omega) (by omega) hWq hKb hhM hM_poly h2d_poly h22d_poly rfl S Mat hMat
  -- Assemble the full family `Ψ : ∀ n, CNF (Fin n)` with unified constants.
  have hsmall_cs : ∀ T : ℕ, ∃ C_s : ℕ, 256 ≤ C_s ∧ ∀ n < T, 2 ^ (n + 1) ≤ C_s := fun T =>
    ⟨max 256 (2 ^ (T + 1)), le_max_left _ _, fun n hn =>
      (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hn.le)).trans (le_max_right _ _)⟩
  obtain ⟨C_s, hCs_ge, hCs_small⟩ := hsmall_cs supercriticalThreshold
  let Ψ : ∀ n : ℕ, CNF (Fin n) := fun n =>
    if h : supercriticalThreshold ≤ n then (hex_large n h).choose else completeCNF n
  let C_w : ℝ := max 120 (2 * (supercriticalThreshold : ℝ))
  refine ⟨Ψ, C_w, C_s, 53,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 120) (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : 0 < 256) hCs_ge,
    fun n hn1 => ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  by_cases hbig : supercriticalThreshold ≤ n
  · have hΨ : Ψ n = (hex_large n hbig).choose := by simp [Ψ, hbig]
    rw [hΨ]
    obtain ⟨hunsat, hcw, hlen, ⟨R₀, hR₀s, hR₀w⟩, htrade⟩ := (hex_large n hbig).choose_spec
    have hCw_ge : (120 : ℝ) ≤ C_w := le_max_left _ _
    refine ⟨hunsat, fun c hc => (hcw c hc).trans (mul_le_mul_of_nonneg_right hCw_ge (by linarith)),
      hlen.trans (Nat.mul_le_mul_right _ (Nat.le_trans (by norm_num : 128 ≤ 256) hCs_ge)),
      ⟨R₀, hR₀s.trans (Nat.mul_le_mul_right _ hCs_ge),
        hR₀w.trans (mul_le_mul_of_nonneg_right hCw_ge (by linarith))⟩,
      fun _ => htrade⟩
  · have hΨ : Ψ n = completeCNF n := by simp [Ψ, hbig]
    rw [hΨ]
    obtain ⟨R₀, hR₀s, hR₀w⟩ := completeCNF_exists_refutation n
    have hn_lt : n < supercriticalThreshold := Nat.lt_of_not_ge hbig
    have h2n_le_Cw : ((2 * n : ℕ) : ℝ) ≤ C_w * (Real.log (n : ℝ) + 1) := by
      have h1 : (2 * n : ℝ) ≤ 2 * (supercriticalThreshold : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 hn_lt.le
      have h2 : 2 * (supercriticalThreshold : ℝ) ≤ C_w := le_max_right _ _
      push_cast
      nlinarith
    have hpow_le_Cs : 2 ^ (n + 1) ≤ C_s * n ^ 53 := by
      have h1 : 2 ^ (n + 1) ≤ C_s := hCs_small n hn_lt
      have h2 : 1 ≤ n ^ 53 := Nat.one_le_pow 53 n hn1
      calc 2 ^ (n + 1) ≤ C_s := h1
      _ = C_s * 1 := (Nat.mul_one C_s).symm
      _ ≤ C_s * n ^ 53 := Nat.mul_le_mul_left C_s h2
    refine ⟨completeCNF_unsat n, fun c hc => ?_, ?_,
      ⟨R₀, hR₀s.trans hpow_le_Cs, (Nat.cast_le.2 hR₀w).trans h2n_le_Cw⟩,
      fun hn2 R hRw => ?_⟩
    · rw [completeCNF_width_eq n c hc]
      have : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact this.trans h2n_le_Cw
    · rw [completeCNF_length]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)).trans hpow_le_Cs
    · -- For `2 ≤ n`, `40 * Real.log n > 20 > 1`, so `R.width ≤ n / (40 * log n) < n`, impossible!
      have hlog_ge : (3 : ℝ) / 5 < Real.log (n : ℝ) :=
        lt_of_lt_of_le three_fifths_lt_log_two
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      have hlt_n : (n : ℝ) / (40 * Real.log (n : ℝ)) < (n : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        nlinarith
      have hRw_lt : R.width < n := by exact_mod_cast (lt_of_le_of_lt hRw hlt_n)
      exact absurd R.refutableInWidthDepth
        (completeCNF_not_refutableInWidthDepth n R.width R.depth hRw_lt)

end Papers.lipics_ccc_2026_13

end
