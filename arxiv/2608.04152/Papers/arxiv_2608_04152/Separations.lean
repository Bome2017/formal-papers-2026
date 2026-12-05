module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04152.ORComposition
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separations Between Amortized and Single-Instance Costs (`arXiv:2608.04152`, §1.2 & Appendix)

Formalization of Section 1.2 (`Introduction.tex:174-235`) and the Appendix (`Appendices.tex`) of
Daiki Suruga, *Zero-error expectation equals amortized query complexity* (`arXiv:2608.04152`),
together with unconditional non-degenerate witnesses for the main theorems.

## Main definitions

* `parityExcept0`, `distSepFn`, `distSepDist`: the distributional separation family
  `f_m : {0, 1}^m → {0, 1}` and distribution `μ_m` (`Fact_f_dist`, Appendix `Fact1`).
* `IsCertificate`, `certComplexityAt`, `certComplexity`: certificate complexity for total functions
  with arbitrary codomain `Z`.
* `majDomain`, `relFindOne`: the majority-ones relation `f ⊆ B_m × [m]` (`Fact_f_rand` /
  `Fact_appendix_cont`).

## Main results

* `fact_f_dist`, `cor_dist_separation` (`Fact_f_dist` / Appendix `Fact1` and Corollary).
* `certComplexity_le_expRandComplexity_zero`, `detRelComplexity_le_certComplexity_sq`,
  `fact_rand_sep`, `fact_rand_sep_cslib`, `cor_rand_square` (`Fact_rand_sep`, `Cor_rand_square`).
* `randWorstComplexity_eq_detRelComplexity_of_lt_inv_card` (Appendix `Fact2`, `ε < 1 / |X|`).
* `fact_f_rand`, `cor_sep_relation` (`Fact_f_rand` / `Fact_appendix_cont`, `Cor_sep_relation`).
* `witness_thm_asymptotics`, `witness_thm_or_composition`: concrete non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Filter Topology Finset
open scoped BigOperators

/-! ### Partial-assignment query tree helper -/

section QueryListHelper

variable {ι Z : Type*} [DecidableEq ι]

/-- Partial Boolean assignment on coordinates `ι`. -/
@[expose] def Matches (ρ : ι → Option Bool) (x : ι → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

/-- Extend a partial assignment `ρ` by reading the bits of `x` on every coordinate in `L`. -/
def extendAssign (ρ : ι → Option Bool) (x : ι → Bool) : List ι → (ι → Option Bool)
  | [] => ρ
  | i :: rest => extendAssign (Function.update ρ i (some (x i))) x rest

/-- Query every coordinate in `L` sequentially and invoke `cont` on the resulting partial
assignment. -/
def queryList (L : List ι) (ρ : ι → Option Bool)
    (cont : (ι → Option Bool) → DecisionTree ι Z) : DecisionTree ι Z :=
  match L with
  | [] => cont ρ
  | i :: rest =>
    .node i
      (queryList rest (Function.update ρ i (some false)) cont)
      (queryList rest (Function.update ρ i (some true)) cont)

private theorem eval_queryList (L : List ι) (ρ : ι → Option Bool)
    (cont : (ι → Option Bool) → DecisionTree ι Z) (x : ι → Bool) :
    (queryList L ρ cont).eval x = (cont (extendAssign ρ x L)).eval x := by
  induction L generalizing ρ with
  | nil => rfl
  | cons i rest ih =>
    simp only [queryList, DecisionTree.eval_node, extendAssign]
    cases x i <;> simp [ih]

private theorem depth_queryList_le (L : List ι) (ρ : ι → Option Bool)
    (cont : (ι → Option Bool) → DecisionTree ι Z) {d : ℕ} (hd : ∀ ρ', (cont ρ').depth ≤ d) :
    (queryList L ρ cont).depth ≤ L.length + d := by
  induction L generalizing ρ with
  | nil => simpa [queryList] using hd ρ
  | cons i rest ih =>
    simp only [queryList, DecisionTree.depth, List.length_cons]
    have h0 := ih (Function.update ρ i (some false))
    have h1 := ih (Function.update ρ i (some true))
    omega

private theorem matches_extendAssign {ρ : ι → Option Bool} {x : ι → Bool}
    (hρ : Matches ρ x) (L : List ι) :
    Matches (extendAssign ρ x L) x := by
  induction L generalizing ρ with
  | nil => exact hρ
  | cons i rest ih =>
    refine ih fun j b hj ↦ ?_
    by_cases hji : j = i
    · subst hji; rw [Function.update_self] at hj; exact Option.some.inj hj
    · rw [Function.update_of_ne hji] at hj; exact hρ j b hj

private theorem extendAssign_apply_mem (ρ : ι → Option Bool) (x : ι → Bool) (L : List ι)
    {i : ι} (hi : i ∈ L) :
    extendAssign ρ x L i = some (x i) := by
  induction L generalizing ρ with
  | nil => simp at hi
  | cons j rest ih =>
    rcases List.mem_cons.mp hi with rfl | hmem
    · simp only [extendAssign]
      -- After setting `j` to `some (x j)`, any later update to `j` also sets `some (x j)`.
      have hpres : ∀ (ρ' : ι → Option Bool) (M : List ι),
          ρ' i = some (x i) → extendAssign ρ' x M i = some (x i) := by
        intro ρ' M
        induction M generalizing ρ' with
        | nil => intro h; exact h
        | cons k tl ihtl =>
          intro h
          refine ihtl (Function.update ρ' k (some (x k))) ?_
          by_cases hik : i = k
          · subst hik; simp
          · rwa [Function.update_of_ne hik]
      exact hpres _ rest (by simp)
    · exact ih _ hmem

private theorem extendAssign_apply_of_some {ρ : ι → Option Bool} {x : ι → Bool}
    (hρ : Matches ρ x) (L : List ι) {i : ι} {b : Bool} (hi : ρ i = some b) :
    extendAssign ρ x L i = some b := by
  induction L generalizing ρ with
  | nil => exact hi
  | cons j rest ih =>
    refine ih (fun k c hk ↦ ?_) ?_
    · by_cases hkj : k = j
      · subst hkj; rw [Function.update_self] at hk; exact Option.some.inj hk
      · rw [Function.update_of_ne hkj] at hk; exact hρ k c hk
    · by_cases hij : i = j
      · subst hij
        rw [Function.update_self, hρ i b hi]
      · rwa [Function.update_of_ne hij]

private theorem extendAssign_eq_none_of_not_mem (ρ : ι → Option Bool) (x : ι → Bool) (L : List ι)
    {i : ι} (hi : ρ i = none) (hL : i ∉ L) :
    extendAssign ρ x L i = none := by
  induction L generalizing ρ with
  | nil => exact hi
  | cons j rest ih =>
    have hne : i ≠ j := fun h ↦ hL (h ▸ List.mem_cons_self ..)
    have hnot : i ∉ rest := fun h ↦ hL (List.mem_cons_of_mem j h)
    exact ih (Function.update ρ j (some (x j))) (by rwa [Function.update_of_ne hne]) hnot

end QueryListHelper

/-! ### Section 1: Distributional separation (`Fact_f_dist`, Appendix `Fact1`, Corollary) -/

section DistSeparation

/-- Parity of bits `1, ..., m - 1` of `x : Fin m → Bool`. -/
def parityExcept0 {m : ℕ} (x : Fin m → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin m ↦ i.val ≠ 0 ∧ x i = true).card)

/-- Distributional separation function `f_m(x) = if x_0 then parity(x_1, ..., x_{m-1}) else 0`. -/
def distSepFn {m : ℕ} (hm : 0 < m) (x : Fin m → Bool) : Bool :=
  if x ⟨0, hm⟩ then parityExcept0 x else false

/-- Flip coordinate `j` of a Boolean vector `x : Fin m → Bool`. -/
private def flipBit {m : ℕ} (j : Fin m) (x : Fin m → Bool) : Fin m → Bool :=
  Function.update x j (!x j)

private theorem flipBit_involutive {m : ℕ} (j : Fin m) (x : Fin m → Bool) :
    flipBit j (flipBit j x) = x := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [flipBit]
  · simp [flipBit, hij]

private theorem parityExcept0_flipBit {m : ℕ} {j : Fin m} (hj : j.val ≠ 0) (x : Fin m → Bool) :
    parityExcept0 (flipBit j x) = !parityExcept0 x := by
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ i.val ≠ 0 ∧ x i = true
  let S' : Finset (Fin m) := Finset.univ.filter fun i ↦ i.val ≠ 0 ∧ flipBit j x i = true
  cases hxj : x j
  · have hS' : S' = insert j S := by
      ext i
      dsimp only [S', S]
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      simp only [mem_univ, true_and, flipBit]
      by_cases hij : i = j
      · subst hij; simp [hj, hxj]
      · simp [hij]
    have hjnot : j ∉ S := by simp [S, hxj]
    have hcard : S'.card = S.card + 1 := by rw [hS', Finset.card_insert_of_notMem hjnot]
    simp only [parityExcept0]
    change decide (Odd S'.card) = !decide (Odd S.card)
    rw [hcard]
    cases Nat.even_or_odd S.card with
    | inl he =>
      have ho : Odd (S.card + 1) := he.add_one
      have hno : ¬ Odd S.card := Nat.not_odd_iff_even.mpr he
      simp [ho, hno]
    | inr ho =>
      have he : Even (S.card + 1) := ho.add_one
      have hno : ¬ Odd (S.card + 1) := Nat.not_odd_iff_even.mpr he
      simp [ho, hno]
  · have hS : S = insert j S' := by
      ext i
      dsimp only [S', S]
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      simp only [mem_univ, true_and, flipBit]
      by_cases hij : i = j
      · subst hij; simp [hj, hxj]
      · simp [hij]
    have hjnot : j ∉ S' := by simp [S', flipBit, hxj]
    have hcard : S.card = S'.card + 1 := by rw [hS, Finset.card_insert_of_notMem hjnot]
    simp only [parityExcept0]
    change decide (Odd S'.card) = !decide (Odd S.card)
    rw [hcard]
    cases Nat.even_or_odd S'.card with
    | inl he =>
      have ho : Odd (S'.card + 1) := he.add_one
      have hno : ¬ Odd S'.card := Nat.not_odd_iff_even.mpr he
      simp [ho, hno]
    | inr ho =>
      have he : Even (S'.card + 1) := ho.add_one
      have hno : ¬ Odd (S'.card + 1) := Nat.not_odd_iff_even.mpr he
      simp [ho, hno]

private theorem card_bit0_eq {m : ℕ} (hm : 0 < m) (b : Bool) :
    (Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, hm⟩ = b).card = 2 ^ (m - 1) := by
  let H1 := Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, hm⟩ = true
  let H0 := Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, hm⟩ = false
  have hsum : H1.card + H0.card = 2 ^ m := by
    have hdisj : Disjoint H1 H0 := by
      rw [Finset.disjoint_left]
      intro x h1 h0
      simp only [H1, H0, Finset.mem_filter, mem_univ, true_and] at h1 h0
      rw [h1] at h0; cases h0
    have hunion : H1 ∪ H0 = Finset.univ := by
      ext x
      simp only [H1, H0, Finset.mem_union, Finset.mem_filter, mem_univ, true_and, iff_true]
      cases x ⟨0, hm⟩ <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have heq : H1.card = H0.card := by
    refine Finset.card_bij (fun x _ ↦ flipBit ⟨0, hm⟩ x) ?_ ?_ ?_
    · intro x hx
      simp only [H1, H0, Finset.mem_filter, mem_univ, true_and, flipBit,
        Function.update_self] at hx ⊢
      simp [hx]
    · intro x _ y _ h
      have := congrArg (flipBit ⟨0, hm⟩) h
      rwa [flipBit_involutive, flipBit_involutive] at this
    · intro y hy
      refine ⟨flipBit ⟨0, hm⟩ y, ?_, flipBit_involutive _ _⟩
      simp only [H1, H0, Finset.mem_filter, mem_univ, true_and, flipBit,
        Function.update_self] at hy ⊢
      simp [hy]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [pow_succ, mul_comm]
  cases b <;> dsimp only [H1, H0] at heq hsum <;> omega

/-- Hard distribution `μ_m` for `Fact_f_dist`: `Pr[x_0 = true] = 1 / m`, remaining `m - 1` bits
uniform and independent (`Appendices.tex:11`). -/
noncomputable def distSepDist {m : ℕ} (hm : 2 ≤ m) : StdSimplex ℝ (Fin m → Bool) where
  weights :=
    Finsupp.equivFunOnFinite.symm fun x ↦
      (if x ⟨0, by omega⟩ then (1 / (m : ℝ)) else (1 - 1 / (m : ℝ))) / (2 : ℝ) ^ (m - 1)
  nonneg x := by
    change 0 ≤ (if x ⟨0, by omega⟩ then (1 / (m : ℝ)) else (1 - 1 / (m : ℝ))) / (2 : ℝ) ^ (m - 1)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hinv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
    split_ifs <;>
      exact div_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]) (by positivity)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    let p1 : ℝ := (1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)
    let p0 : ℝ := (1 - 1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)
    have hsplit : ∑ x : Fin m → Bool,
        (if x ⟨0, by omega⟩ then (1 / (m : ℝ)) else (1 - 1 / (m : ℝ))) / (2 : ℝ) ^ (m - 1) =
        ∑ x : Fin m → Bool, if x ⟨0, by omega⟩ = true then p1 else p0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        cases x ⟨0, by omega⟩ <;> simp [p1, p0]
    change ∑ x : Fin m → Bool,
      (if x ⟨0, by omega⟩ then (1 / (m : ℝ)) else (1 - 1 / (m : ℝ))) / (2 : ℝ) ^ (m - 1) = 1
    rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, by omega⟩ = true).card =
        2 ^ (m - 1) := card_bit0_eq (by omega) true
    have hc0 : (Finset.univ.filter fun x : Fin m → Bool ↦ ¬ x ⟨0, by omega⟩ = true).card =
        2 ^ (m - 1) := by
      have hfilt : (Finset.univ.filter fun x : Fin m → Bool ↦ ¬ x ⟨0, by omega⟩ = true) =
          Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, by omega⟩ = false := by
        ext x; simp
      rw [hfilt]
      exact card_bit0_eq (by omega) false
    rw [hc1, hc0]
    have h2 : ((2 : ℝ) ^ (m - 1)) ≠ 0 := by positivity
    dsimp only [p1, p0]
    push_cast
    field_simp [h2]
    ring

/-- Every deterministic tree of depth `< m - 1` errs on exactly half of `{x | x_0 = true}` for
`parityExcept0`. -/
private theorem card_parityExcept0_err_eq {m : ℕ} (hm : 0 < m)
    (t : DecisionTree (Fin m) Bool) :
    ∀ (S : Finset (Fin m)) (val : Fin m → Bool),
      ⟨0, hm⟩ ∉ S → S.card + t.depth < m - 1 →
      2 * (Finset.univ.filter fun x : Fin m → Bool ↦
          x ⟨0, hm⟩ = true ∧ (∀ i ∈ S, x i = val i) ∧ t.eval x ≠ parityExcept0 x).card =
        (Finset.univ.filter fun x : Fin m → Bool ↦
          x ⟨0, hm⟩ = true ∧ ∀ i ∈ S, x i = val i).card := by
  induction t with
  | leaf b =>
    intro S val h0 hlt
    have hrem : ((Finset.univ.erase ⟨0, hm⟩) \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ.erase ⟨0, hm⟩ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
      simp only [DecisionTree.depth] at hlt
      omega
    obtain ⟨j, hj⟩ := hrem
    have hj_ne0 : j ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
    have hj_val : j.val ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
    have hj_notS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    let U := Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, hm⟩ = true ∧ ∀ i ∈ S, x i = val i
    let E := Finset.univ.filter fun x : Fin m → Bool ↦
      x ⟨0, hm⟩ = true ∧ (∀ i ∈ S, x i = val i) ∧ b ≠ parityExcept0 x
    let G := Finset.univ.filter fun x : Fin m → Bool ↦
      x ⟨0, hm⟩ = true ∧ (∀ i ∈ S, x i = val i) ∧ b = parityExcept0 x
    have hdisj : Disjoint E G := by
      rw [Finset.disjoint_left]
      intro x hxE hxG
      simp only [E, G, Finset.mem_filter, mem_univ, true_and] at hxE hxG
      exact hxE.2.2 hxG.2.2
    have hunion : E ∪ G = U := by
      ext x
      simp only [E, G, U, Finset.mem_union, Finset.mem_filter, mem_univ, true_and]
      tauto
    have hbij : E.card = G.card := by
      refine Finset.card_bij (fun x _ ↦ flipBit j x) ?_ ?_ ?_
      · intro x hx
        simp only [E, G, Finset.mem_filter, mem_univ, true_and] at hx ⊢
        refine ⟨by rw [flipBit, Function.update_of_ne hj_ne0.symm]; exact hx.1, fun i hi ↦ ?_, ?_⟩
        · have hij : i ≠ j := fun h ↦ hj_notS (h ▸ hi)
          rw [flipBit, Function.update_of_ne hij]; exact hx.2.1 i hi
        · rw [parityExcept0_flipBit hj_val]
          cases hb : b <;> cases hp : parityExcept0 x <;> simp_all
      · intro x _ y _ h
        have := congrArg (flipBit j) h
        rwa [flipBit_involutive, flipBit_involutive] at this
      · intro y hy
        refine ⟨flipBit j y, ?_, flipBit_involutive j y⟩
        simp only [E, G, Finset.mem_filter, mem_univ, true_and] at hy ⊢
        refine ⟨by rw [flipBit, Function.update_of_ne hj_ne0.symm]; exact hy.1, fun i hi ↦ ?_, ?_⟩
        · have hij : i ≠ j := fun h ↦ hj_notS (h ▸ hi)
          rw [flipBit, Function.update_of_ne hij]; exact hy.2.1 i hi
        · rw [parityExcept0_flipBit hj_val]
          cases hb : b <;> cases hp : parityExcept0 y <;> simp_all
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard
    change 2 * E.card = U.card
    omega
  | node i t₀ t₁ ih₀ ih₁ =>
    intro S val h0 hlt
    simp only [DecisionTree.depth] at hlt
    by_cases hi0 : i = ⟨0, hm⟩
    · subst hi0
      have hfilt : (Finset.univ.filter fun x : Fin m → Bool ↦
            x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧
              (DecisionTree.node ⟨0, hm⟩ t₀ t₁).eval x ≠ parityExcept0 x) =
          (Finset.univ.filter fun x : Fin m → Bool ↦
            x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧ t₁.eval x ≠ parityExcept0 x) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [mem_univ, true_and, DecisionTree.eval_node]
        constructor <;> rintro ⟨hx0, hS, hne⟩ <;> exact ⟨hx0, hS, by simpa [hx0] using hne⟩
      rw [hfilt]
      exact ih₁ S val h0 (by omega)
    · by_cases hiS : i ∈ S
      · cases hvi : val i
        · have hfilt : (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧
                (DecisionTree.node i t₀ t₁).eval x ≠ parityExcept0 x) =
            (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧ t₀.eval x ≠ parityExcept0 x) := by
            ext x
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [mem_univ, true_and, DecisionTree.eval_node]
            constructor <;> rintro ⟨hx0, hS, hne⟩
            · exact ⟨hx0, hS, by simpa [hS i hiS, hvi] using hne⟩
            · exact ⟨hx0, hS, by simpa [hS i hiS, hvi] using hne⟩
          rw [hfilt]
          exact ih₀ S val h0 (by omega)
        · have hfilt : (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧
                (DecisionTree.node i t₀ t₁).eval x ≠ parityExcept0 x) =
            (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧ t₁.eval x ≠ parityExcept0 x) := by
            ext x
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [mem_univ, true_and, DecisionTree.eval_node]
            constructor <;> rintro ⟨hx0, hS, hne⟩
            · exact ⟨hx0, hS, by simpa [hS i hiS, hvi] using hne⟩
            · exact ⟨hx0, hS, by simpa [hS i hiS, hvi] using hne⟩
          rw [hfilt]
          exact ih₁ S val h0 (by omega)
      · -- Branch on `x i = false` vs `x i = true`.
        let S' := insert i S
        have h0' : ⟨0, hm⟩ ∉ S' := by simp [S', Ne.symm hi0, h0]
        have hcard' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hiS
        let val0 := Function.update val i false
        let val1 := Function.update val i true
        have hih0 := ih₀ S' val0 h0' (by omega)
        have hih1 := ih₁ S' val1 h0' (by omega)
        have hsplitE : (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S, x j = val j) ∧
                (DecisionTree.node i t₀ t₁).eval x ≠ parityExcept0 x).card =
            (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S', x j = val0 j) ∧ t₀.eval x ≠ parityExcept0 x).card +
            (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ (∀ j ∈ S', x j = val1 j) ∧ t₁.eval x ≠ parityExcept0 x).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, S', val0, val1,
              Finset.mem_insert, forall_eq_or_imp, Function.update_self, DecisionTree.eval_node]
            have hrest : ∀ b : Bool, (∀ j ∈ S, x j = Function.update val i b j) ↔
                ∀ j ∈ S, x j = val j := fun b ↦
              forall₂_congr fun j hj ↦ by
                have hji : j ≠ i := fun h ↦ hiS (h ▸ hj)
                rw [Function.update_of_ne hji]
            rw [hrest false, hrest true]
            cases hxi : x i <;> simp [hxi]
          · rw [Finset.disjoint_left]
            intro x hA hB
            simp only [Finset.mem_filter, mem_univ, true_and, S', val0, val1] at hA hB
            have h1 := hA.2.1 i (Finset.mem_insert_self i S)
            have h2 := hB.2.1 i (Finset.mem_insert_self i S)
            simp only [Function.update_self] at h1 h2
            rw [h1] at h2; cases h2
        have hsplitU : (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ ∀ j ∈ S, x j = val j).card =
            (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ ∀ j ∈ S', x j = val0 j).card +
            (Finset.univ.filter fun x : Fin m → Bool ↦
              x ⟨0, hm⟩ = true ∧ ∀ j ∈ S', x j = val1 j).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, S', val0, val1,
              Finset.mem_insert, forall_eq_or_imp, Function.update_self]
            have hrest : ∀ b : Bool, (∀ j ∈ S, x j = Function.update val i b j) ↔
                ∀ j ∈ S, x j = val j := fun b ↦
              forall₂_congr fun j hj ↦ by
                have hji : j ≠ i := fun h ↦ hiS (h ▸ hj)
                rw [Function.update_of_ne hji]
            rw [hrest false, hrest true]
            cases x i <;> simp
          · rw [Finset.disjoint_left]
            intro x hA hB
            simp only [Finset.mem_filter, mem_univ, true_and, S', val0, val1] at hA hB
            have h1 := hA.2 i (Finset.mem_insert_self i S)
            have h2 := hB.2 i (Finset.mem_insert_self i S)
            simp only [Function.update_self] at h1 h2
            rw [h1] at h2; cases h2
        omega

/-- **Fact (`Fact_f_dist`, `Introduction.tex:180-185`; Appendix `Fact1`, `Appendices.tex:3-17`):**
for every `m ≥ 3`, the function `f_m = distSepFn`, distribution `μ_m = distSepDist`, and
`ε_m = 1 / m² ∈ (0, 1)` satisfy `D̄^{μ_m}_0(f_m) ≤ 2` and `D^{μ_m}_{ε_m}(f_m) ≥ m - 1`. -/
theorem fact_f_dist {m : ℕ} (hm : 3 ≤ m) :
    ∃ (f : (Fin m → Bool) → Bool) (μ : StdSimplex ℝ (Fin m → Bool)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      expDistComplexity (fun x b ↦ b = f x) μ 0 ≤ 2 ∧
      m - 1 ≤ distWorstComplexity (fun x b ↦ b = f x) μ ε := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  let f := distSepFn hm0
  let μ := distSepDist hm2
  let ε : ℝ := ((m : ℝ) ^ 2)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]
    rw [inv_lt_one_iff₀]
    right
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  refine ⟨f, μ, ε, hε0, hε1, ?_, ?_⟩
  · -- Upper bound `D̄^{μ}_0(f) ≤ 2`: query `x 0`; if `true`, query the remaining `m - 1` bits.
    let L : List (Fin m) := (Finset.univ.erase ⟨0, hm0⟩).toList
    let tPar : DecisionTree (Fin m) Bool :=
      queryList L (Function.update (fun _ ↦ none) ⟨0, hm0⟩ (some true))
        (fun ρ ↦ .leaf (parityExcept0 fun i ↦ (ρ i).getD false))
    let t : DecisionTree (Fin m) Bool := .node ⟨0, hm0⟩ (.leaf false) tPar
    have ht_eval : ∀ x : Fin m → Bool, t.eval x = f x := by
      intro x
      simp only [t, f, distSepFn, DecisionTree.eval_node]
      cases hx0 : x ⟨0, hm0⟩
      · simp
      · simp only [Bool.cond_true, ite_true, tPar, eval_queryList, DecisionTree.eval_leaf]
        congr 1
        funext i
        have hρ0 : Matches (Function.update (fun _ ↦ none) ⟨0, hm0⟩ (some true)) x := by
          intro j b hj
          by_cases hji : j = ⟨0, hm0⟩
          · subst hji; rw [Function.update_self] at hj; rw [← Option.some.inj hj, hx0]
          · rw [Function.update_of_ne hji] at hj; cases hj
        by_cases hi0 : i = ⟨0, hm0⟩
        · subst hi0
          rw [extendAssign_apply_of_some hρ0 L (b := true) (by simp)]
          simp [hx0]
        · have hiL : i ∈ L := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hi0, mem_univ i⟩)
          rw [extendAssign_apply_mem _ x L hiL]
          rfl
    have htPar_depth : tPar.depth ≤ m - 1 := by
      have h1 := depth_queryList_le L (Function.update (fun _ ↦ none) ⟨0, hm0⟩ (some true))
        (fun ρ ↦ .leaf (parityExcept0 fun i ↦ (ρ i).getD false)) (d := 0) (fun _ ↦ le_rfl)
      simp only [add_zero, L, Finset.length_toList, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hval : ValidDist (StdSimplex.single t) (fun x b ↦ b = f x) μ 0 := by
      change distRelErrorProb (StdSimplex.single t) μ (fun x b ↦ b = f x) ≤ 0
      rw [distRelErrorProb_single, detRelErrorProb_eq_sum]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).le
      simp [ht_eval x]
    have hcost_le : distExpectedCost (StdSimplex.single t) μ ≤ 2 := by
      rw [distExpectedCost_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      have hpt : ∀ x : Fin m → Bool,
          μ.weights x * RandomizedDecisionTree.expectedCost (StdSimplex.single t) x ≤
            if x ⟨0, hm0⟩ = true then
              ((1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) * (m : ℝ)
            else ((1 - 1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) * 1 := by
        intro x
        rw [RandomizedDecisionTree.expectedCost_single]
        have hμx : μ.weights x =
            (if x ⟨0, hm0⟩ then (1 / (m : ℝ)) else (1 - 1 / (m : ℝ))) / (2 : ℝ) ^ (m - 1) := rfl
        rw [hμx]
        simp only [t, DecisionTree.cost_node]
        cases hx0 : x ⟨0, hm0⟩
        · simp only [Bool.false_eq_true, ite_false, Bool.cond_false, DecisionTree.cost_leaf,
            zero_add, Nat.cast_one]
          exact le_rfl
        · simp only [ite_true, Bool.cond_true]
          have hle : tPar.cost x + 1 ≤ m := by
            have := (tPar.cost_le_depth x).trans htPar_depth
            omega
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by positivity)
      calc ∑ x : Fin m → Bool,
              μ.weights x * RandomizedDecisionTree.expectedCost (StdSimplex.single t) x
          ≤ ∑ x : Fin m → Bool,
              if x ⟨0, hm0⟩ = true then ((1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) * (m : ℝ)
              else ((1 - 1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) * 1 :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = (2 : ℝ) ^ (m - 1) * (((1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) * (m : ℝ)) +
              (2 : ℝ) ^ (m - 1) * (((1 - 1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) * 1) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have hc1 := card_bit0_eq hm0 true
            have hc0 : (Finset.univ.filter fun x : Fin m → Bool ↦ ¬ x ⟨0, hm0⟩ = true).card =
                2 ^ (m - 1) := by
              have hfilt : (Finset.univ.filter fun x : Fin m → Bool ↦ ¬ x ⟨0, hm0⟩ = true) =
                  Finset.univ.filter fun x : Fin m → Bool ↦ x ⟨0, hm0⟩ = false := by
                ext x; simp
              rw [hfilt]; exact card_bit0_eq hm0 false
            rw [hc1, hc0]
            push_cast
            rfl
        _ = 2 - 1 / (m : ℝ) := by
            have hmR : (m : ℝ) ≠ 0 := by positivity
            have h2 : ((2 : ℝ) ^ (m - 1)) ≠ 0 := by positivity
            field_simp [hmR, h2]
            ring
        _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
    exact (expDistComplexity_le hval).trans hcost_le
  · -- Lower bound `m - 1 ≤ D^{μ}_ε(f)`.
    rw [distWorstComplexity_eq_sInf_depth]
    refine le_csInf ?_ ?_
    · obtain ⟨t, ht, hd⟩ := exists_det_exact_bool f
      exact ⟨Fintype.card (Fin m), t, by
        rw [detRelErrorProb_eq_sum]
        have h0 : (μ.weights.sum fun x w ↦ w * if t.eval x = f x then (0 : ℝ) else 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ by simp [ht x]
        linarith, hd⟩
    · rintro d ⟨t, ht_err, ht_depth⟩
      by_contra hlt
      push Not at hlt
      have htd : t.depth < m - 1 := lt_of_le_of_lt ht_depth hlt
      have herr_card := card_parityExcept0_err_eq hm0 t ∅ (fun _ ↦ false)
        (Finset.notMem_empty _) (by simpa using htd)
      simp only [Finset.notMem_empty, false_implies, implies_true, true_and, and_true] at herr_card
      rw [card_bit0_eq hm0 true] at herr_card
      let E := Finset.univ.filter fun x : Fin m → Bool ↦
        x ⟨0, hm0⟩ = true ∧ t.eval x ≠ parityExcept0 x
      have hE_card : (E.card : ℝ) = (2 : ℝ) ^ (m - 1) / 2 := by
        have hR : 2 * (E.card : ℝ) = (2 : ℝ) ^ (m - 1) := by exact_mod_cast herr_card
        linarith
      have herr_ge : (1 / (2 * (m : ℝ))) ≤ detRelErrorProb t μ (fun x b ↦ b = f x) := by
        rw [detRelErrorProb_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        calc (1 / (2 * (m : ℝ)))
            = (E.card : ℝ) * ((1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) := by
              rw [hE_card]
              have h2 : ((2 : ℝ) ^ (m - 1)) ≠ 0 := by positivity
              have hmR : (m : ℝ) ≠ 0 := by positivity
              field_simp [h2, hmR]
          _ = ∑ _x ∈ E, ((1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ x ∈ E, μ.weights x * if t.eval x = f x then (0 : ℝ) else 1 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              simp only [E, Finset.mem_filter, mem_univ, true_and] at hx
              have hμx : μ.weights x = (1 / (m : ℝ)) / (2 : ℝ) ^ (m - 1) := by
                change (if x ⟨0, hm0⟩ then (1 / (m : ℝ)) else (1 - 1 / (m : ℝ))) /
                  (2 : ℝ) ^ (m - 1) = _
                simp [hx.1]
              have hfx : f x = parityExcept0 x := by simp [f, distSepFn, hx.1]
              rw [hμx, hfx, ite_eq_right hx.2, mul_one]
          _ ≤ ∑ x : Fin m → Bool, μ.weights x * if t.eval x = f x then (0 : ℝ) else 1 :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦
                mul_nonneg (μ.weights_nonneg x) (by split_ifs <;> norm_num)
      have hcontra : ε < 1 / (2 * (m : ℝ)) := by
        dsimp only [ε]
        have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- **Corollary (`Introduction.tex:190-195`):**
for every `m ≥ 3`, there exist a total function `f : {0, 1}^m → {0, 1}`, distribution `μ`, and
`ε ∈ (0, 1)` such that `limsup D^{μ^n}_ε(f^n) / n ≤ 2` while `D^μ_ε(f) ≥ m - 1`. -/
theorem cor_dist_separation {m : ℕ} (hm : 3 ≤ m) :
    ∃ (f : (Fin m → Bool) → Bool) (μ : StdSimplex ℝ (Fin m → Bool)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      limsup (fun n : ℕ ↦ (distWorstComplexity (powRel (fun x b ↦ b = f x) n)
        (prodDist n μ) ε : ℝ) / n) atTop ≤ 2 ∧
      m - 1 ≤ distWorstComplexity (fun x b ↦ b = f x) μ ε := by
  obtain ⟨f, μ, ε, hε0, hε1, hD0, hDw⟩ := fact_f_dist hm
  have hsupp : SupportedOn μ Set.univ := fun _ _ ↦ Set.mem_univ _
  have htot : TotalOn (fun x b ↦ b = f x) Set.univ := fun x _ ↦ ⟨f x, rfl⟩
  have hasym := (distWorstComplexity_asymptotics hsupp htot hε0 hε1.le).2.2
  exact ⟨f, μ, ε, hε0, hε1, hasym.trans hD0, hDw⟩

end DistSeparation

/-! ### Section 2: Quadratic bound `R_ε(f) ≤ D(f) ≤ R̄_0(f)²` (`Fact_rand_sep`) -/

section CertificateAndQuadraticBound

variable {ι Z : Type*}

/-- `S : Finset ι` is a certificate for total function `f : (ι → Bool) → Z` at input `x` if fixing
the bits of `x` on `S` determines `f x`. -/
@[expose] def IsCertificate (f : (ι → Bool) → Z) (x : ι → Bool) (S : Finset ι) : Prop :=
  ∀ y : ι → Bool, (∀ i ∈ S, y i = x i) → f y = f x

/-- Certificate complexity `C(f, x)` of `f` at input `x`. -/
noncomputable def certComplexityAt (f : (ι → Bool) → Z) (x : ι → Bool) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ι, S.card ≤ k ∧ IsCertificate f x S}

/-- Certificate complexity `C(f) = max_x C(f, x)` for finite coordinate type `ι`. -/
noncomputable def certComplexity [Finite ι] (f : (ι → Bool) → Z) : ℕ :=
  (@Finset.univ (ι → Bool) (Fintype.ofFinite _)).sup fun x ↦ certComplexityAt f x

private theorem certComplexityAt_le_certComplexity [Finite ι] (f : (ι → Bool) → Z)
    (x : ι → Bool) : certComplexityAt f x ≤ certComplexity f :=
  Finset.le_sup (f := fun y ↦ certComplexityAt f y) (@Finset.mem_univ _ (Fintype.ofFinite _) x)

private theorem exists_eq_certComplexity [Finite ι] (f : (ι → Bool) → Z) :
    ∃ x : ι → Bool, certComplexity f = certComplexityAt f x := by
  have hne : (@Finset.univ (ι → Bool) (Fintype.ofFinite _)).Nonempty :=
    ⟨fun _ ↦ false, @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup _ hne (fun x ↦ certComplexityAt f x)
  exact ⟨x, hx⟩

/-- Finset of coordinates queried by deterministic tree `t` on input `x`. -/
def queriedCoords [DecidableEq ι] : DecisionTree ι Z → (ι → Bool) → Finset ι
  | .leaf _, _ => ∅
  | .node i t₀ t₁, x => insert i (cond (x i) (queriedCoords t₁ x) (queriedCoords t₀ x))

private theorem card_queriedCoords_le_cost [DecidableEq ι] (t : DecisionTree ι Z) (x : ι → Bool) :
    (queriedCoords t x).card ≤ t.cost x := by
  induction t with
  | leaf _ => simp [queriedCoords]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [queriedCoords, DecisionTree.cost_node]
    cases hxi : x i
    · simp only [Bool.cond_false]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih₀ 1)
    · simp only [Bool.cond_true]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih₁ 1)

private theorem eval_eq_of_eq_on_queriedCoords [DecidableEq ι] (t : DecisionTree ι Z)
    {x y : ι → Bool} (h : ∀ i ∈ queriedCoords t x, y i = x i) :
    t.eval y = t.eval x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [queriedCoords] at h
    have hi : y i = x i := h i (Finset.mem_insert_self i _)
    simp only [DecisionTree.eval_node, hi]
    cases hxi : x i
    · simp only [hxi, Bool.cond_false] at h
      simp only [Bool.cond_false]
      exact ih₀ fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    · simp only [hxi, Bool.cond_true] at h
      simp only [Bool.cond_true]
      exact ih₁ fun j hj ↦ h j (Finset.mem_insert_of_mem hj)

/-- Certificate complexity is bounded above by zero-error expected randomized query complexity:
`C(f) ≤ R̄_0(f)` for arbitrary codomain `Z`. -/
theorem certComplexity_le_expRandComplexity_zero [Finite ι] (f : (ι → Bool) → Z) :
    (certComplexity f : ℝ) ≤ expRandComplexity (fun x z ↦ z = f x) Set.univ 0 := by
  classical
  have htot : TotalOn (fun x z ↦ z = f x) Set.univ := fun x _ ↦ ⟨f x, rfl⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨A, hA, hcA⟩ := exists_validRand_cost_lt Set.univ_nonempty htot le_rfl hη
  have hA_zero : ∀ t ∈ A.weights.support, ∀ x : ι → Bool, t.eval x = f x := by
    intro t ht x
    have h0 : relErrorProb A (fun x z ↦ z = f x) x = 0 :=
      le_antisymm (hA x (Set.mem_univ x)) (relErrorProb_nonneg _ _ _)
    have hsum : ∑ s ∈ A.weights.support,
        A.weights s * (if s.eval x = f x then (0 : ℝ) else 1) = 0 := by
      rwa [relErrorProb_eq_sum] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (A.weights_nonneg s) (by split_ifs <;> norm_num)] at hsum
    have ht0 := (mul_eq_zero.mp (hsum t ht)).resolve_left (Finsupp.mem_support_iff.mp ht)
    by_contra hne
    simp [hne] at ht0
  obtain ⟨x, hx⟩ := exists_eq_certComplexity f
  rw [hx]
  have hcert_le : ∀ t ∈ A.weights.support, certComplexityAt f x ≤ t.cost x := by
    intro t ht
    refine Nat.sInf_le ⟨queriedCoords t x, card_queriedCoords_le_cost t x, fun y hy ↦ ?_⟩
    rw [← hA_zero t ht y, ← hA_zero t ht x]
    exact eval_eq_of_eq_on_queriedCoords t hy
  calc (certComplexityAt f x : ℝ)
      = A.weights.sum fun t w ↦ w * (certComplexityAt f x : ℝ) := by
        rw [← Finsupp.sum_mul, A.total, one_mul]
    _ ≤ A.weights.sum fun t w ↦ w * (t.cost x : ℝ) :=
        Finset.sum_le_sum fun t ht ↦
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcert_le t ht)) (A.weights_nonneg t)
    _ = A.expectedCost x := (RandomizedDecisionTree.expectedCost_eq_sum A x).symm
    _ ≤ expRandComplexity (fun x z ↦ z = f x) Set.univ 0 + η := hcA x (Set.mem_univ x)

/-- Local certificate under partial assignment `ρ`. -/
private def IsRelCert (f : (ι → Bool) → Z) (ρ : ι → Option Bool) (x : ι → Bool)
    (S : Finset ι) : Prop :=
  (∀ i ∈ S, ρ i = none) ∧ ∀ y : ι → Bool, Matches ρ y → (∀ i ∈ S, y i = x i) → f y = f x

/-- Key two-parameter induction proving `D(f) ≤ C(f)²` for arbitrary codomain `Z`. -/
private theorem exists_tree_of_relCert_bound (f : (ι → Bool) → Z) :
    ∀ c : ℕ, ∀ k : ℕ, k ≤ c → ∀ (ρ : ι → Option Bool) (z₀ : Z),
      (∀ x : ι → Bool, Matches ρ x → ∃ S : Finset ι, S.card ≤ c ∧ IsRelCert f ρ x S) →
      (∀ y : ι → Bool, Matches ρ y → f y ≠ z₀ → ∃ S : Finset ι, S.card ≤ k ∧ IsRelCert f ρ y S) →
      ∃ t : DecisionTree ι Z, (∀ x : ι → Bool, Matches ρ x → t.eval x = f x) ∧ t.depth ≤ c * k := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ihc =>
    intro k
    induction k with
    | zero =>
      intro _ ρ z₀ _ hdiff
      by_cases hex : ∃ y : ι → Bool, Matches ρ y ∧ f y ≠ z₀
      · obtain ⟨y, hy, hfy⟩ := hex
        obtain ⟨S, hScard, _, hScert⟩ := hdiff y hy hfy
        have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
        refine ⟨.leaf (f y), fun x hx ↦ ?_, by simp⟩
        exact (hScert x hx (by simp [hSempty])).symm
      · push Not at hex
        refine ⟨.leaf z₀, fun x hx ↦ (hex x hx).symm, by simp⟩
    | succ k' ihk =>
      intro hkle ρ z₀ hall hdiff
      -- Shared step: given `x₀` matching `ρ` with `f x₀ = z₁` where every `y` with `f y ≠ z₁`
      -- has a `ρ`-certificate of size `≤ k' + 1`, querying `x₀`'s certificate drops the bound.
      have hstep : ∀ (z₁ : Z) (x₀ : ι → Bool), Matches ρ x₀ → f x₀ = z₁ →
          (∀ y : ι → Bool, Matches ρ y → f y ≠ z₁ →
            ∃ T : Finset ι, T.card ≤ k' + 1 ∧ IsRelCert f ρ y T) →
          ∃ t : DecisionTree ι Z,
            (∀ x : ι → Bool, Matches ρ x → t.eval x = f x) ∧ t.depth ≤ c * (k' + 1) := by
        intro z₁ x₀ hx₀ hfx₀ hdiff₁
        obtain ⟨S, hScard, hSnone, hScert⟩ := hall x₀ hx₀
        -- For every refined assignment `ρ'` obtained by querying `S`, build a tree
        -- of depth `≤ c * k'`.
        have hbranch : ∀ ρ' : ι → Option Bool,
            ((∀ i b, ρ i = some b → ρ' i = some b) ∧ (∀ i ∈ S, ∃ b, ρ' i = some b)) →
            ∃ t' : DecisionTree ι Z,
              (∀ x : ι → Bool, Matches ρ' x → t'.eval x = f x) ∧ t'.depth ≤ c * k' := by
          intro ρ' ⟨hext, hSdet⟩
          have hmatch_up : ∀ x : ι → Bool, Matches ρ' x → Matches ρ x := fun x hx i b hi ↦
            hx i b (hext i b hi)
          refine ihk (Nat.le_of_succ_le hkle) ρ' z₁ ?_ ?_
          · intro x hx
            obtain ⟨U, hUcard, _, hUcert⟩ := hall x (hmatch_up x hx)
            refine ⟨U.filter fun i ↦ ρ' i = none,
              (Finset.card_le_card (Finset.filter_subset _ _)).trans hUcard,
              fun i hi ↦ (Finset.mem_filter.mp hi).2, fun y hy hagree ↦ ?_⟩
            refine hUcert y (hmatch_up y hy) fun i hiU ↦ ?_
            cases hρ'i : ρ' i with
            | none => exact hagree i (Finset.mem_filter.mpr ⟨hiU, hρ'i⟩)
            | some b => rw [hy i b hρ'i, hx i b hρ'i]
          · intro y hy hfy
            obtain ⟨T, hTcard, hTnone, hTcert⟩ := hdiff₁ y (hmatch_up y hy) hfy
            -- `T` must meet `S`; else combining `x₀` on `S` and `y` on `T` clashes with `f y ≠ z₁`.
            have hinter : (T ∩ S).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              let w : ι → Bool := fun i ↦ if i ∈ S then x₀ i else y i
              have hwρ : Matches ρ w := fun i b hi ↦ by
                dsimp only [w]
                by_cases hiS : i ∈ S
                · rw [hSnone i hiS] at hi; cases hi
                · simp only [hiS, ite_false]; exact hmatch_up y hy i b hi
              have hwS : ∀ i ∈ S, w i = x₀ i := fun i hi ↦ by simp [w, hi]
              have hwT : ∀ i ∈ T, w i = y i := fun i hi ↦ by
                have hnotS : i ∉ S := fun hiS ↦ by
                  have : i ∈ T ∩ S := Finset.mem_inter.mpr ⟨hi, hiS⟩
                  rw [hemp] at this; exact Finset.notMem_empty i this
                simp [w, hnotS]
              have h1 : f w = z₁ := (hScert w hwρ hwS).trans hfx₀
              have h2 : f w = f y := hTcert w hwρ hwT
              exact hfy (h2.symm.trans h1)
            obtain ⟨i₀, hi₀⟩ := hinter
            have hi₀T : i₀ ∈ T := (Finset.mem_inter.mp hi₀).1
            have hi₀S : i₀ ∈ S := (Finset.mem_inter.mp hi₀).2
            let T' := T.filter fun i ↦ ρ' i = none
            have hi₀not : i₀ ∉ T' := by
              simp only [T', Finset.mem_filter, not_and]
              intro _ hnone
              obtain ⟨b, hb⟩ := hSdet i₀ hi₀S
              rw [hb] at hnone; cases hnone
            have hT'sub : T' ⊆ T.erase i₀ := by
              intro i hi
              exact Finset.mem_erase.mpr ⟨fun h ↦ hi₀not (h ▸ hi), (Finset.mem_filter.mp hi).1⟩
            have hT'card : T'.card ≤ k' := by
              have h1 := Finset.card_le_card hT'sub
              rw [Finset.card_erase_of_mem hi₀T] at h1
              omega
            refine ⟨T', hT'card, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun w hw hagree ↦ ?_⟩
            refine hTcert w (hmatch_up w hw) fun i hiT ↦ ?_
            cases hρ'i : ρ' i with
            | none => exact hagree i (Finset.mem_filter.mpr ⟨hiT, hρ'i⟩)
            | some b => rw [hw i b hρ'i, hy i b hρ'i]
        -- Assemble the query tree on `S.toList`.
        let cont : (ι → Option Bool) → DecisionTree ι Z := fun ρ' ↦
          if h : (∀ i b, ρ i = some b → ρ' i = some b) ∧ (∀ i ∈ S, ∃ b, ρ' i = some b) then
            (hbranch ρ' h).choose
          else .leaf z₁
        refine ⟨queryList S.toList ρ cont, fun x hx ↦ ?_, ?_⟩
        · rw [eval_queryList]
          let ρ' := extendAssign ρ x S.toList
          have hcond :
              (∀ i b, ρ i = some b → ρ' i = some b) ∧ (∀ i ∈ S, ∃ b, ρ' i = some b) :=
            ⟨fun i b hi ↦ extendAssign_apply_of_some hx S.toList hi,
              fun i hi ↦ ⟨x i, extendAssign_apply_mem ρ x S.toList (Finset.mem_toList.mpr hi)⟩⟩
          change (cont ρ').eval x = f x
          dsimp only [cont]
          split_ifs
          exact (hbranch ρ' hcond).choose_spec.1 x (matches_extendAssign hx S.toList)
        · have hd : ∀ ρ', (cont ρ').depth ≤ c * k' := fun ρ' ↦ by
            dsimp only [cont]
            split_ifs with h
            · exact (hbranch ρ' h).choose_spec.2
            · simp
          have hq := depth_queryList_le S.toList ρ cont hd
          rw [Finset.length_toList] at hq
          calc (queryList S.toList ρ cont).depth ≤ S.card + c * k' := hq
            _ ≤ c + c * k' := Nat.add_le_add_right hScard _
            _ = c * (k' + 1) := by ring
      by_cases hex0 : ∃ x₀ : ι → Bool, Matches ρ x₀ ∧ f x₀ = z₀
      · obtain ⟨x₀, hx₀, hfx₀⟩ := hex0
        exact hstep z₀ x₀ hx₀ hfx₀ hdiff
      · push Not at hex0
        rcases lt_or_eq_of_le hkle with hlt | heq
        · -- `k' + 1 < c`, and every `x` matching `ρ` has a `ρ`-certificate of size `≤ k' + 1`.
          obtain ⟨t, ht_eval, ht_depth⟩ :=
            ihc (k' + 1) hlt (k' + 1) le_rfl ρ z₀ (fun x hx ↦ hdiff x hx (hex0 x hx)) hdiff
          exact ⟨t, ht_eval, ht_depth.trans (Nat.mul_le_mul_right (k' + 1) hlt.le)⟩
        · -- `k' + 1 = c`: pick any `x₁` matching `ρ` (if any) and apply `hstep` with `z₁ = f x₁`.
          by_cases hex1 : ∃ x₁ : ι → Bool, Matches ρ x₁
          · obtain ⟨x₁, hx₁⟩ := hex1
            exact hstep (f x₁) x₁ hx₁ rfl fun y hy _ ↦ heq ▸ hall y hy
          · push Not at hex1
            exact ⟨.leaf z₀, fun x hx ↦ absurd hx (hex1 x), by simp⟩

/-- Deterministic query complexity is at most certificate complexity squared (`D(f) ≤ C(f)²`)
for any total function `f : (ι → Bool) → Z` with arbitrary codomain `Z`. -/
theorem detRelComplexity_le_certComplexity_sq [Finite ι] (f : (ι → Bool) → Z) :
    detRelComplexity (fun x z ↦ z = f x) Set.univ ≤ (certComplexity f) ^ 2 := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty Z := ⟨f fun _ ↦ false⟩
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hcert : ∀ x : ι → Bool,
      ∃ S : Finset ι, S.card ≤ certComplexity f ∧ IsCertificate f x S := by
    intro x
    have hne : {k : ℕ | ∃ S : Finset ι, S.card ≤ k ∧ IsCertificate f x S}.Nonempty :=
      ⟨Fintype.card ι, Finset.univ, by simp, fun y hy ↦ by
        have : y = x := funext fun i ↦ hy i (mem_univ i)
        rw [this]⟩
    obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
    exact ⟨S, hScard.trans (certComplexityAt_le_certComplexity f x), hS⟩
  have hrel : ∀ x : ι → Bool, Matches (fun _ : ι ↦ (none : Option Bool)) x →
      ∃ S : Finset ι, S.card ≤ certComplexity f ∧
        IsRelCert f (fun _ ↦ none) x S := fun x _ ↦ by
    obtain ⟨S, hScard, hS⟩ := hcert x
    exact ⟨S, hScard, fun _ _ ↦ rfl, fun y _ hy ↦ hS y hy⟩
  obtain ⟨t, ht_eval, ht_depth⟩ :=
    exists_tree_of_relCert_bound f (certComplexity f) (certComplexity f) le_rfl (fun _ ↦ none) z₀
      hrel (fun y hy _ ↦ hrel y hy)
  rw [detRelComplexity_eq_sInf_depth]
  refine Nat.sInf_le ⟨t, fun x _ ↦ ht_eval x (fun _ _ h ↦ by cases h), ?_⟩
  simpa [sq] using ht_depth

/-- **Fact (`Fact_rand_sep`, `Introduction.tex:200-205`, `[BI87, HH86, Tar89]`):**
for any total function `f : (ι → Bool) → Z` and `0 ≤ ε`,
`R_ε(f) ≤ D(f) ≤ R̄_0(f)²`. -/
theorem fact_rand_sep [Finite ι] (f : (ι → Bool) → Z) {ε : ℝ} (hε : 0 ≤ ε) :
    randWorstComplexity (fun x z ↦ z = f x) Set.univ ε ≤
      detRelComplexity (fun x z ↦ z = f x) Set.univ ∧
    (detRelComplexity (fun x z ↦ z = f x) Set.univ : ℝ) ≤
      (expRandComplexity (fun x z ↦ z = f x) Set.univ 0) ^ 2 := by
  have htot : TotalOn (fun x z ↦ z = f x) Set.univ := fun x _ ↦ ⟨f x, rfl⟩
  refine ⟨randWorstComplexity_le_detRelComplexity Set.univ_nonempty htot hε, ?_⟩
  have h1 : (detRelComplexity (fun x z ↦ z = f x) Set.univ : ℝ) ≤ ((certComplexity f : ℝ)) ^ 2 := by
    exact_mod_cast detRelComplexity_le_certComplexity_sq f
  have h2 : (certComplexity f : ℝ) ≤ expRandComplexity (fun x z ↦ z = f x) Set.univ 0 :=
    certComplexity_le_expRandComplexity_zero f
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)

/-- Equivalent `Cslib.QueryComplexity` form of `Fact_rand_sep`:
`randomizedComplexity ε f ≤ complexity f ≤ zeroErrorComplexity f ^ 2`. -/
theorem fact_rand_sep_cslib [Finite ι] (f : (ι → Bool) → Z) (ε : NNReal) :
    QueryComplexity.randomizedComplexity ε f ≤ DecisionTree.complexity f ∧
    (DecisionTree.complexity f : ℝ) ≤ (QueryComplexity.zeroErrorComplexity f) ^ 2 := by
  rw [← randWorstComplexity_eq_randomizedComplexity, ← detRelComplexity_eq_complexity,
    ← expRandComplexity_zero_eq_zeroErrorComplexity]
  exact fact_rand_sep f ε.coe_nonneg

/-- **Corollary (`Cor_rand_square`, `Introduction.tex:209-214`):**
for any total function `f : (ι → Bool) → Z` (finite `ι, Z`) and `0 ≤ ε < 1`,
`(1 - ε) √D(f) ≤ liminf_{n → ∞} R_ε(f^n) / n`. -/
theorem cor_rand_square [Finite ι] [Finite Z] (f : (ι → Bool) → Z) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (1 - ε) * Real.sqrt (detRelComplexity (fun x z ↦ z = f x) Set.univ : ℝ) ≤
      liminf (fun n : ℕ ↦ (randWorstComplexity (powRel (fun x z ↦ z = f x) n)
        (powDomain Set.univ n) ε : ℝ) / n) atTop := by
  have htot : TotalOn (fun x z ↦ z = f x) Set.univ := fun x _ ↦ ⟨f x, rfl⟩
  have hlow := one_sub_mul_expRandComplexity_le_liminf_randWorst Set.univ_nonempty htot hε0 hε1.le
  have hsq := (fact_rand_sep f hε0).2
  have hR0_nonneg : 0 ≤ expRandComplexity (fun x z ↦ z = f x) Set.univ 0 :=
    expRandComplexity_nonneg Set.univ_nonempty htot le_rfl
  have hsqrt : Real.sqrt (detRelComplexity (fun x z ↦ z = f x) Set.univ : ℝ) ≤
      expRandComplexity (fun x z ↦ z = f x) Set.univ 0 := by
    calc Real.sqrt (detRelComplexity (fun x z ↦ z = f x) Set.univ : ℝ)
        ≤ Real.sqrt ((expRandComplexity (fun x z ↦ z = f x) Set.univ 0) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = expRandComplexity (fun x z ↦ z = f x) Set.univ 0 := Real.sqrt_sq hR0_nonneg
  exact (mul_le_mul_of_nonneg_left hsqrt (sub_nonneg.mpr hε1.le)).trans hlow

end CertificateAndQuadraticBound

/-! ### Section 3: Small-error Fact2 and relation separation (`Fact_f_rand`, `Cor_sep_relation`) -/

section RelationSeparation

/-- **Appendix `Fact2` (`Appendices.tex:32-59`):**
for any total relation `f` on nonempty `X ⊆ {0, 1}^m` and error `0 ≤ ε < 1 / |X|`,
`R_ε(f) = D(f)`. -/
theorem randWorstComplexity_eq_detRelComplexity_of_lt_inv_card {ι Z : Type*} [Finite ι]
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} [Fintype {x // x ∈ X}]
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεlt : ε < ((Fintype.card {x // x ∈ X} : ℝ))⁻¹) :
    randWorstComplexity f X ε = detRelComplexity f X := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (randWorstComplexity_le_detRelComplexity hX hf hε0) ?_
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨z₀, _⟩ := hf x₀ hx₀
  have : Nonempty Z := ⟨z₀⟩
  rw [randWorstComplexity_eq_sInf_depth, detRelComplexity_eq_sInf_depth]
  have hne : {d : ℕ | ∃ A : RandomizedDecisionTree ι Z,
      ValidRand A f X ε ∧ A.depth ≤ d}.Nonempty := by
    obtain ⟨t, ht, hd⟩ := exists_det_zero_error ⟨x₀, hx₀⟩ hf
    refine ⟨Fintype.card ι, StdSimplex.single t,
      fun x hx ↦ (relErrorProb_single_of_pos (ht x hx)).le.trans hε0, ?_⟩
    rw [RandomizedDecisionTree.depth_le_iff]
    intro s hs
    rw [support_weights_single, Finset.mem_singleton] at hs
    exact hs ▸ hd
  obtain ⟨A, hA, hAdepth⟩ := Nat.sInf_mem hne
  have hex_good : ∃ t ∈ A.weights.support, ∀ x ∈ X, f x (t.eval x) := by
    by_contra hall
    push Not at hall
    have h1 : ∀ t ∈ A.weights.support,
        (1 : ℝ) ≤ ∑ x : {x // x ∈ X}, if f x.1 (t.eval x.1) then (0 : ℝ) else 1 := by
      intro t ht
      obtain ⟨x, hx, hnf⟩ := hall t ht
      calc (1 : ℝ) = (if f x (t.eval x) then (0 : ℝ) else 1) := by simp [hnf]
        _ ≤ ∑ y : {y // y ∈ X}, if f y.1 (t.eval y.1) then (0 : ℝ) else 1 :=
            Finset.single_le_sum
              (f := fun y : {y // y ∈ X} ↦ if f y.1 (t.eval y.1) then (0 : ℝ) else 1)
              (fun y _ ↦ by split_ifs <;> norm_num) (mem_univ (⟨x, hx⟩ : {y // y ∈ X}))
    have hsum1 : (1 : ℝ) ≤ ∑ x : {x // x ∈ X}, relErrorProb A f x.1 := by
      calc (1 : ℝ) = ∑ t ∈ A.weights.support, A.weights t * 1 := by
              rw [← Finset.sum_mul, show ∑ t ∈ A.weights.support, A.weights t = 1 from A.total,
                one_mul]
        _ ≤ ∑ t ∈ A.weights.support, A.weights t *
              ∑ x : {x // x ∈ X}, if f x.1 (t.eval x.1) then (0 : ℝ) else 1 :=
            Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (h1 t ht) (A.weights_nonneg t)
        _ = ∑ x : {x // x ∈ X}, relErrorProb A f x.1 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [relErrorProb_eq_sum, Finsupp.sum]
    have hsum2 : ∑ x : {x // x ∈ X}, relErrorProb A f x.1 ≤
        (Fintype.card {x // x ∈ X} : ℝ) * ε := by
      calc ∑ x : {x // x ∈ X}, relErrorProb A f x.1
          ≤ ∑ _x : {x // x ∈ X}, ε := Finset.sum_le_sum fun x _ ↦ hA x.1 x.2
        _ = (Fintype.card {x // x ∈ X} : ℝ) * ε := by simp
    have hcard_pos : (0 : ℝ) < (Fintype.card {x // x ∈ X} : ℝ) := by
      have : Nonempty {x // x ∈ X} := ⟨⟨x₀, hx₀⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hmul_lt : (Fintype.card {x // x ∈ X} : ℝ) * ε < 1 := by
      have := mul_lt_mul_of_pos_left hεlt hcard_pos
      rwa [mul_inv_cancel₀ hcard_pos.ne'] at this
    linarith
  obtain ⟨t, ht_supp, ht_ok⟩ := hex_good
  exact Nat.sInf_le ⟨t, ht_ok, (RandomizedDecisionTree.depth_le_depth ht_supp).trans hAdepth⟩

/-- Majority-ones input domain `B_m = {x ∈ {0, 1}^m | m ≤ 2 * #{i | x_i = 1}}`
(`Appendices.tex:26`). -/
@[expose] def majDomain (m : ℕ) : Set (Fin m → Bool) :=
  {x | m ≤ 2 * (Finset.univ.filter fun i : Fin m ↦ x i = true).card}

/-- Relation `f_m(x) = {i ∈ [m] | x_i = 1}` (`Appendices.tex:26`). -/
@[expose] def relFindOne (m : ℕ) (x : Fin m → Bool) (i : Fin m) : Prop :=
  x i = true

/-- Query coordinates `σ ⟨k, _⟩, σ ⟨k + 1, _⟩, ...` sequentially, returning the first `i`
with `x i = true`. -/
private def searchFrom {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    DecisionTree (Fin m) (Fin m) :=
  if h : k < m then
    .node (σ ⟨k, h⟩) (searchFrom hm σ (k + 1)) (.leaf (σ ⟨k, h⟩))
  else .leaf (σ ⟨0, hm⟩)
termination_by m - k

private theorem eval_and_cost_searchFrom {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m))
    {x : Fin m → Bool} {k₀ : Fin m} (hk₀ : x (σ k₀) = true)
    (hbefore : ∀ j : Fin m, j < k₀ → x (σ j) = false) :
    ∀ k : ℕ, k ≤ k₀.val →
      (searchFrom hm σ k).eval x = σ k₀ ∧
      (searchFrom hm σ k).cost x = k₀.val - k + 1 := by
  intro k hk
  have hd : ∀ d : ℕ, ∀ k' : ℕ, k' ≤ k₀.val → k₀.val - k' = d →
      (searchFrom hm σ k').eval x = σ k₀ ∧ (searchFrom hm σ k').cost x = d + 1 := by
    intro d
    induction d with
    | zero =>
      intro k' hk' hsub
      have heq : k' = k₀.val := by omega
      subst heq
      have hlt : k₀.val < m := k₀.isLt
      rw [searchFrom]
      simp only [hlt, ↓reduceDIte]
      simp [hk₀]
    | succ d' ih =>
      intro k' hk' hsub
      have hlt_k₀ : k' < k₀.val := by omega
      have hlt : k' < m := lt_trans hlt_k₀ k₀.isLt
      have hx0 : x (σ ⟨k', hlt⟩) = false := hbefore ⟨k', hlt⟩ hlt_k₀
      obtain ⟨heval, hcost⟩ := ih (k' + 1) (by omega) (by omega)
      rw [searchFrom]
      simp only [hlt, ↓reduceDIte, DecisionTree.eval_node, DecisionTree.cost_node, hx0,
        Bool.cond_false]
      rw [heval, hcost]
      exact ⟨rfl, rfl⟩
  exact hd (k₀.val - k) k hk rfl

/-- Walk down the all-`false` branch of a deterministic tree, returning `(queried, leafOutput)`. -/
private def followFalse {m : ℕ} : DecisionTree (Fin m) (Fin m) → Finset (Fin m) × Fin m
  | .leaf i => (∅, i)
  | .node i t₀ _ =>
    let p := followFalse t₀
    (insert i p.1, p.2)

private theorem followFalse_card_le {m : ℕ} (t : DecisionTree (Fin m) (Fin m)) :
    (followFalse t).1.card ≤ t.depth := by
  induction t with
  | leaf _ => simp [followFalse]
  | node i t₀ t₁ ih₀ _ =>
    simp only [followFalse, DecisionTree.depth]
    exact (Finset.card_insert_le _ _).trans (by omega)

private theorem eval_eq_followFalse {m : ℕ} (t : DecisionTree (Fin m) (Fin m))
    {x : Fin m → Bool} (hx : ∀ i ∈ (followFalse t).1, x i = false) :
    t.eval x = (followFalse t).2 := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ _ =>
    simp only [followFalse] at hx ⊢
    have hi : x i = false := hx i (Finset.mem_insert_self i _)
    simp only [DecisionTree.eval_node, hi, Bool.cond_false]
    exact ih₀ fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)

/-- Uniform permutation probability: for a fixed `j ∉ S` (with `S` nonempty), the fraction of
permutations `σ : Equiv.Perm (Fin m)` placing `j` before every `i ∈ S` is `1 / (S.card + 1)`. -/
private theorem card_perm_first {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S) :
    (S.card + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
        ∀ i ∈ S, σ.symm j < σ.symm i).card =
      Fintype.card (Equiv.Perm (Fin m)) := by
  let T := insert j S
  have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hj
  let F : Fin m → Finset (Equiv.Perm (Fin m)) := fun u ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ ∀ i ∈ T, σ.symm u ≤ σ.symm i
  have hFj : F j = Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      ∀ i ∈ S, σ.symm j < σ.symm i := by
    ext σ
    simp only [F, T, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp,
      le_refl, true_and]
    refine forall₂_congr fun i hi ↦ ?_
    have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
    exact (lt_iff_le_and_ne.trans (and_iff_left (σ.symm.injective.ne hne))).symm
  have hcard_eq : ∀ u ∈ T, (F u).card = (F j).card := by
    intro u hu
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap j u * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [F, Finset.mem_filter, mem_univ, true_and] at hσ ⊢
      intro i hi
      have hsymm : ∀ a : Fin m, (Equiv.swap j u * σ).symm a = σ.symm (Equiv.swap j u a) :=
        fun a ↦ (Equiv.swap j u * σ).injective (by simp [Equiv.Perm.mul_apply])
      rw [hsymm, hsymm, Equiv.swap_apply_left]
      have hswap_mem : Equiv.swap j u i ∈ T := by
        by_cases hij : i = j
        · subst hij; rwa [Equiv.swap_apply_left]
        · by_cases hiu : i = u
          · subst hiu; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self j S
          · rwa [Equiv.swap_apply_of_ne_of_ne hij hiu]
      exact hσ _ hswap_mem
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨Equiv.swap j u * τ, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
      simp only [F, Finset.mem_filter, mem_univ, true_and] at hτ ⊢
      intro i hi
      have hsymm : ∀ a : Fin m, (Equiv.swap j u * τ).symm a = τ.symm (Equiv.swap j u a) :=
        fun a ↦ (Equiv.swap j u * τ).injective (by simp [Equiv.Perm.mul_apply])
      rw [hsymm, hsymm, Equiv.swap_apply_right]
      have hswap_mem : Equiv.swap j u i ∈ T := by
        by_cases hij : i = j
        · subst hij; rwa [Equiv.swap_apply_left]
        · by_cases hiu : i = u
          · subst hiu; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self j S
          · rwa [Equiv.swap_apply_of_ne_of_ne hij hiu]
      exact hτ _ hswap_mem
  have hdisj : (T : Set (Fin m)).PairwiseDisjoint F := by
    intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hu hv
    simp only [F, Finset.mem_filter, mem_univ, true_and] at hu hv
    have h1 := hu v (by assumption)
    have h2 := hv u (by assumption)
    exact huv (σ.symm.injective (le_antisymm h1 h2))
  have hbiUnion : T.biUnion F = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, F, Finset.mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨u, huT, humin⟩ := Finset.exists_min_image T (fun a ↦ σ.symm a)
      ⟨j, Finset.mem_insert_self j S⟩
    exact ⟨u, huT, humin⟩
  have htot : (T.biUnion F).card = ∑ u ∈ T, (F u).card := Finset.card_biUnion hdisj
  rw [hbiUnion, Finset.card_univ] at htot
  rw [← hFj, ← hTcard, htot, Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]

/-- **Fact (`Fact_f_rand`, `Introduction.tex:219-224`; `Fact_appendix_cont`,
`Appendices.tex:19-30`):**
for every `m ≥ 2`, the majority-ones relation `relFindOne m` on `majDomain m` satisfies
`1 ≤ R̄_0(f) ≤ 2` (`Θ(1)`) and `R_{ε}(f) ≥ m / 2` (`Ω(m)`) for `ε = (2^m + 1)⁻¹ ∈ (0, 1)`. -/
theorem fact_f_rand {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      1 ≤ expRandComplexity (relFindOne m) (majDomain m) 0 ∧
      expRandComplexity (relFindOne m) (majDomain m) 0 ≤ 2 ∧
      m / 2 ≤ randWorstComplexity (relFindOne m) (majDomain m) ε := by
  classical
  have hm0 : 0 < m := by omega
  let B := majDomain m
  let f := relFindOne m
  have hB_ne : B.Nonempty := ⟨fun _ ↦ true, by simp [B, majDomain]; omega⟩
  have hf_tot : TotalOn f B := by
    intro x hx
    have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ x i = true).card := by
      simp only [B, majDomain, Set.mem_ofPred_eq] at hx
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  let ε : ℝ := ((2 : ℝ) ^ m + 1)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]
    rw [inv_lt_one_iff₀]
    right
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨ε, hε0, hε1, ?_, ?_, ?_⟩
  · -- Lower bound `1 ≤ R̄_0(f)`: no 0-query leaf tree can be correct on all of `B`.
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨A, hA, hcA⟩ := exists_validRand_cost_lt hB_ne hf_tot le_rfl hη
    have hA_zero : ∀ t ∈ A.weights.support, ∀ x ∈ B, x (t.eval x) = true := by
      intro t ht x hx
      have h0 : relErrorProb A f x = 0 := le_antisymm (hA x hx) (relErrorProb_nonneg _ _ _)
      have hsum : ∑ s ∈ A.weights.support,
          A.weights s * (if f x (s.eval x) then (0 : ℝ) else 1) = 0 := by
        rwa [relErrorProb_eq_sum] at h0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        mul_nonneg (A.weights_nonneg s) (by split_ifs <;> norm_num)] at hsum
      have ht0 := (mul_eq_zero.mp (hsum t ht)).resolve_left (Finsupp.mem_support_iff.mp ht)
      by_contra hne
      simp [f, relFindOne, hne] at ht0
    have hcost_ge1 : ∀ t ∈ A.weights.support, 1 ≤ t.cost (fun _ ↦ true) := by
      intro t ht
      cases t with
      | leaf i₀ =>
        let x₀ : Fin m → Bool := fun j ↦ decide (j ≠ i₀)
        have hx₀B : x₀ ∈ B := by
          have hfilt : (Finset.univ.filter fun j : Fin m ↦ x₀ j = true) =
              Finset.univ.erase i₀ := by
            ext j; simp [x₀]
          simp only [B, majDomain, Set.mem_ofPred_eq, hfilt,
            Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
          omega
        have hok := hA_zero (.leaf i₀) ht x₀ hx₀B
        simp [x₀] at hok
      | node _ _ _ => simp
    have h1 : (1 : ℝ) ≤ A.expectedCost (fun _ ↦ true) := by
      rw [RandomizedDecisionTree.expectedCost_eq_sum]
      calc (1 : ℝ) = A.weights.sum fun t w ↦ w * 1 := by rw [← Finsupp.sum_mul, A.total, one_mul]
        _ ≤ A.weights.sum fun t w ↦ w * (t.cost (fun _ ↦ true) : ℝ) :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcost_ge1 t ht) (A.weights_nonneg t)
    exact h1.trans (hcA (fun _ ↦ true) (by simp [B, majDomain]; omega))
  · -- Upper bound `R̄_0(f) ≤ 2`: uniform mixture over all permutations `σ : Equiv.Perm (Fin m)`.
    let permTree : Equiv.Perm (Fin m) → DecisionTree (Fin m) (Fin m) :=
      fun σ ↦ searchFrom hm0 σ 0
    let U : StdSimplex ℝ (Equiv.Perm (Fin m)) := uniformFinset Finset.univ Finset.univ_nonempty
    let A : RandomizedDecisionTree (Fin m) (Fin m) := U.map permTree
    have hperm_eval_cost : ∀ (x : Fin m → Bool) (S : Finset (Fin m))
        (hS : S = Finset.univ.filter fun i ↦ x i = true) (hS_ne : S.Nonempty)
        (σ : Equiv.Perm (Fin m)),
        x ((permTree σ).eval x) = true ∧
        (permTree σ).cost x =
          1 + (Sᶜ.filter fun j ↦ ∀ i ∈ S, σ.symm j < σ.symm i).card := by
      intro x S hS hS_ne σ
      let k₀ : Fin m := (S.image σ.symm).min' (hS_ne.image _)
      have hk₀_mem : k₀ ∈ S.image σ.symm := Finset.min'_mem _ _
      have hσk₀S : σ k₀ ∈ S := by
        obtain ⟨i, hiS, hi⟩ := Finset.mem_image.mp hk₀_mem
        simpa [← hi] using hiS
      have hk₀ : x (σ k₀) = true := by
        rw [hS] at hσk₀S
        exact (Finset.mem_filter.mp hσk₀S).2
      have hbefore : ∀ j : Fin m, j < k₀ → x (σ j) = false := by
        intro j hj
        by_contra hne
        have h1 : x (σ j) = true := Bool.eq_true_of_not_eq_false hne
        have hmem : j ∈ S.image σ.symm :=
          Finset.mem_image.mpr ⟨σ j, by rw [hS]; exact Finset.mem_filter.mpr ⟨mem_univ _, h1⟩,
            Equiv.symm_apply_apply σ j⟩
        exact not_le_of_gt hj (Finset.min'_le _ _ hmem)
      obtain ⟨heval, hcost⟩ := eval_and_cost_searchFrom hm0 σ hk₀ hbefore 0 (Nat.zero_le _)
      refine ⟨by rw [heval, hk₀], ?_⟩
      have hcard : (Sᶜ.filter fun j ↦ ∀ i ∈ S, σ.symm j < σ.symm i).card = k₀.val := by
        rw [← Finset.card_range k₀.val]
        refine Finset.card_bij (fun j _ ↦ (σ.symm j).val) ?_ ?_ ?_
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2 (σ k₀) hσk₀S
          rw [Equiv.symm_apply_apply] at hlt
          exact Finset.mem_range.mpr hlt
        · intro j₁ _ j₂ _ heq
          exact σ.symm.injective (Fin.ext heq)
        · intro a ha
          have ha_lt : a < k₀.val := Finset.mem_range.mp ha
          let b : Fin m := ⟨a, lt_trans ha_lt k₀.isLt⟩
          refine ⟨σ b, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hmem ↦ ?_, fun i hi ↦ ?_⟩,
            by simp [b]⟩
          · have hb_mem : b ∈ S.image σ.symm :=
              Finset.mem_image.mpr ⟨σ b, hmem, Equiv.symm_apply_apply σ b⟩
            exact not_le_of_gt ha_lt (Finset.min'_le _ _ hb_mem)
          · rw [Equiv.symm_apply_apply]
            exact lt_of_lt_of_le ha_lt (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi))
      dsimp only [permTree]
      rw [hcost, Nat.sub_zero, hcard, add_comm]
    have hA_val : ValidRand A f B 0 := by
      intro x hx
      obtain ⟨i₁, hi₁⟩ := hf_tot x hx
      let S : Finset (Fin m) := Finset.univ.filter fun i ↦ x i = true
      have hS_ne : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨mem_univ i₁, hi₁⟩⟩
      rw [relErrorProb_eq_sum]
      dsimp only [A]
      rw [sum_weights_map, Finsupp.sum]
      refine (Finset.sum_eq_zero fun σ _ ↦ ?_).le
      have hok : f x ((permTree σ).eval x) := (hperm_eval_cost x S rfl hS_ne σ).1
      simp [hok]
    refine expRandComplexity_le hB_ne hA_val fun x hx ↦ ?_
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ x i = true
    have hS_ne : S.Nonempty := by
      obtain ⟨i₁, hi₁⟩ := hf_tot x hx
      exact ⟨i₁, Finset.mem_filter.mpr ⟨mem_univ i₁, hi₁⟩⟩
    have hcost_pt : ∀ σ : Equiv.Perm (Fin m),
        ((permTree σ).cost x : ℝ) =
          1 + ∑ j ∈ Sᶜ, if ∀ i ∈ S, σ.symm j < σ.symm i then (1 : ℝ) else 0 := by
      intro σ
      rw [(hperm_eval_cost x S rfl hS_ne σ).2, Nat.cast_add, Nat.cast_one]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [RandomizedDecisionTree.expectedCost_eq_sum]
    dsimp only [A]
    rw [sum_weights_map, sum_weights_uniformFinset, Finset.card_univ]
    simp_rw [hcost_pt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Sᶜ,
        (∑ σ : Equiv.Perm (Fin m), if ∀ i ∈ S, σ.symm j < σ.symm i then (1 : ℝ) else 0) =
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) / ((S.card : ℝ) + 1) := by
      intro j hj
      have hjnot : j ∉ S := Finset.mem_compl.mp hj
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard := card_perm_first hjnot
      have hR : ((S.card : ℝ) + 1) *
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
            ∀ i ∈ S, σ.symm j < σ.symm i).card : ℝ) =
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by exact_mod_cast hcard
      have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
      rw [eq_div_iff hpos.ne', mul_comm]
      exact hR
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hPpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hSpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
    have hScard_compl : (Sᶜ.card : ℝ) = (m : ℝ) - (S.card : ℝ) := by
      have h1 : Sᶜ.card + S.card = m := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ S)
      have h2 : (Sᶜ.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by exact_mod_cast h1
      linarith
    have hmaj : (m : ℝ) ≤ 2 * (S.card : ℝ) := by
      simp only [B, majDomain, Set.mem_ofPred_eq] at hx
      exact_mod_cast hx
    rw [hScard_compl]
    have hsimp : ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) +
        ((m : ℝ) - (S.card : ℝ)) *
          ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) / ((S.card : ℝ) + 1))) /
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
        ((m : ℝ) + 1) / ((S.card : ℝ) + 1) := by
      field_simp [hPpos.ne', hSpos.ne']
      ring
    rw [hsimp, div_le_iff₀ hSpos]
    linarith
  · -- Lower bound `m / 2 ≤ R_ε(f)`: combine Appendix `Fact2` with deterministic adversary.
    have hcard_le : Fintype.card {x // x ∈ B} ≤ 2 ^ m := by
      have h1 := Fintype.card_subtype_le (fun x : Fin m → Bool ↦ x ∈ B)
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
    have hεlt : ε < ((Fintype.card {x // x ∈ B} : ℝ))⁻¹ := by
      dsimp only [ε]
      have hcard_pos : (0 : ℝ) < (Fintype.card {x // x ∈ B} : ℝ) := by
        have : Nonempty {x // x ∈ B} := hB_ne.to_subtype
        exact Nat.cast_pos.mpr Fintype.card_pos
      rw [inv_lt_inv₀ (by positivity) hcard_pos]
      have hR : (Fintype.card {x // x ∈ B} : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hcard_le
      linarith
    rw [randWorstComplexity_eq_detRelComplexity_of_lt_inv_card hB_ne hf_tot hε0.le hεlt]
    have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
    rw [detRelComplexity_eq_sInf_depth]
    refine le_csInf ?_ ?_
    · obtain ⟨t, ht, hd⟩ := exists_det_zero_error hB_ne hf_tot
      exact ⟨Fintype.card (Fin m), t, ht, hd⟩
    · rintro d ⟨t, ht_ok, ht_depth⟩
      by_contra hlt
      push Not at hlt
      let Q := (followFalse t).1
      let i₀ := (followFalse t).2
      let bad := insert i₀ Q
      have hbad_card : bad.card ≤ d + 1 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((followFalse_card_le t).trans ht_depth) 1)
      let xAdv : Fin m → Bool := fun j ↦ decide (j ∉ bad)
      have hxAdv_B : xAdv ∈ B := by
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ xAdv j = true) = badᶜ := by
          ext j; simp [xAdv]
        simp only [B, majDomain, Set.mem_ofPred_eq, hfilt, Finset.card_compl, Fintype.card_fin]
        omega
      have hxAdv_Q : ∀ j ∈ Q, xAdv j = false := fun j hj ↦ by
        simp [xAdv, bad, hj]
      have heval : t.eval xAdv = i₀ := eval_eq_followFalse t hxAdv_Q
      have hok := ht_ok xAdv hxAdv_B
      rw [heval] at hok
      simp [f, relFindOne, xAdv, bad] at hok

/-- **Corollary (`Cor_sep_relation`, `Introduction.tex:228-233`):**
for every `m ≥ 2`, there exist a total relation `f` on `B_m ⊆ {0, 1}^m` and `ε ∈ (0, 1)` such
that `limsup R_ε(f^n) / n ≤ 2` while `R_ε(f) ≥ m / 2`. -/
theorem cor_sep_relation {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      limsup (fun n : ℕ ↦ (randWorstComplexity (powRel (relFindOne m) n)
        (powDomain (majDomain m) n) ε : ℝ) / n) atTop ≤ 2 ∧
      m / 2 ≤ randWorstComplexity (relFindOne m) (majDomain m) ε := by
  have hm0 : 0 < m := by omega
  have hB_ne : (majDomain m).Nonempty := ⟨fun _ ↦ true, by simp [majDomain]; omega⟩
  have hf_tot : TotalOn (relFindOne m) (majDomain m) := by
    intro x hx
    have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ x i = true).card := by
      simp only [majDomain, Set.mem_ofPred_eq] at hx
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨ε, hε0, hε1, _, hR0_le, hRw⟩ := fact_f_rand hm
  have hasym := (randWorstComplexity_asymptotics hB_ne hf_tot hε0 hε1.le).2.2
  exact ⟨ε, hε0, hε1, hasym.trans hR0_le, hRw⟩

end RelationSeparation

/-! ### Section 4: Joint non-vacuity witnesses for headline theorems -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint witness for Theorem 1 (`thm_asymptotics`) on `Fin 3 → Bool`
with `distSepFn`, full-support `distSepDist`, and `ε = 1 / 3`. -/
theorem witness_thm_asymptotics :
    ∃ (f : (Fin 3 → Bool) → Bool → Prop) (X : Set (Fin 3 → Bool))
      (μ : StdSimplex ℝ (Fin 3 → Bool)),
      SupportedOn μ X ∧ TotalOn f X ∧
      Tendsto (fun n : ℕ ↦ expRandComplexity (powRel f n) (powDomain X n) (1 / 3) / n) atTop
        (𝓝 ((1 - 1 / 3) * expRandComplexity f X 0)) := by
  let f : (Fin 3 → Bool) → Bool → Prop := fun x b ↦ b = distSepFn (by decide : 0 < 3) x
  let μ : StdSimplex ℝ (Fin 3 → Bool) := distSepDist (by decide : 2 ≤ 3)
  have hsupp : SupportedOn μ Set.univ := fun _ _ ↦ Set.mem_univ _
  have htot : TotalOn f Set.univ := fun x _ ↦ ⟨distSepFn (by decide : 0 < 3) x, rfl⟩
  exact ⟨f, Set.univ, μ, hsupp, htot,
    ((thm_asymptotics hsupp htot).1 (1 / 3) (by norm_num) (by norm_num)).2⟩

/-- Unconditional non-degenerate joint witness for Theorem 2 (`thm_or_composition`) on the
2-bit AND function `f(x) = x_0 ∧ x_1` (having both zero-inputs and one-inputs) at `ε = 1 / 3`. -/
theorem witness_thm_or_composition :
    ∃ (f : (Fin 2 → Bool) → Bool) (X : Set (Fin 2 → Bool)),
      (zeroInputs f X).Nonempty ∧ (oneInputs f X).Nonempty ∧
      Tendsto (fun n : ℕ ↦ expOneSidedComplexity (orComp f n) (powDomain X n) (1 / 3) / n) atTop
        (𝓝 (zeroInputComplexity f X (1 / 3))) ∧
      Tendsto (fun n : ℕ ↦ (worstOneSidedComplexity (orComp f n) (powDomain X n) (1 / 3) : ℝ) / n)
        atTop (𝓝 (zeroInputComplexity f X (1 / 3))) := by
  let f : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1
  have hX0 : (zeroInputs f Set.univ).Nonempty := ⟨fun _ ↦ false, Set.mem_univ _, rfl⟩
  have hX1 : (oneInputs f Set.univ).Nonempty := ⟨fun _ ↦ true, Set.mem_univ _, rfl⟩
  have h := thm_or_composition hX0
  exact ⟨f, Set.univ, hX0, hX1, h.1 (1 / 3) (by norm_num) (by norm_num),
    h.2 (1 / 3) (by norm_num) (by norm_num)⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_04152
