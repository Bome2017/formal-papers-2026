module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.BallotStats

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stopping Weights Base Infrastructure: Simple Cycles, Suffix Absorption, and Splitting Rules

Foundational infrastructure supporting Proposition `P:increase_stop_weights` and Theorem
`thm:stopping-weights` in `Papers.arxiv_2610_33035.StoppingWeights`: reachability from `none`,
duplicate-free candidate paths and cycles, suffix absorption and `RawWalk` length-weight
summability under general `∑' w, rawWalkWeight M w = 1`, and the stopping-weight inequalities for
`terminate` and `keepFirst`.

## Main declarations

- `CanReachFromStar`, `exists_simple_candidateCycleThrough`, `exists_simple_path_from_star`:
  duplicate-free positive candidate cycles and candidate-only paths from `none`.
- `getLast?_ofFn_succ`, `summable_ite_of_nonneg`, `appendRawWalk`: walk-splitting and
  conditional-summability helpers shared with `StoppingWeights` and `IterationLimits`.
- `summable_suffixWeight_sigma_of_reach`, `tsum_suffixWeight_sigma_eq_one_of_reach`,
  `summable_rawWalk_length_mul_weight_of_tsum_eq_one`: suffix absorption and length-moment
  summability for any row-stochastic matrix with total raw-walk weight `1`.
- `exists_validBallot_pos_of_tsum_eq_one`, `sarwAux_pos_of_pos`,
  `canReachFromStar_of_distMentionFreq_pos`: positivity and reachability lemmas without
  `IsTwoSided`.
- `stoppingWeight_terminate_le_and_lt`, `stoppingWeight_keepFirst_le_and_lt`: weak and strict
  stopping-weight inequalities for `terminate` and `keepFirst`.

## Source correspondence

- Appendix B (`P:increase_stop_weights`) and Appendix D (`prop:reject-limits` reachability).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

variable {C : Type*}

-- ## Simple cycles and paths

/-- Candidate `i` is reachable from `none` (`⋆`) by a positive-weight directed path in `M`. -/
def CanReachFromStar (M : Matrix (Option C) (Option C) ℝ) (i : C) : Prop :=
  Relation.TransGen (fun x y : Option C ↦ 0 < M x y) none (some i)

@[simp]
lemma canReachFromStar_iff (M : Matrix (Option C) (Option C) ℝ) (i : C) :
    CanReachFromStar M i ↔ Relation.TransGen (fun x y : Option C ↦ 0 < M x y) none (some i) :=
  Iff.rfl

private lemma shortcut_fin_walk (M : Matrix (Option C) (Option C) ℝ) {k : ℕ}
    (γ : Fin (k + 1) → C)
    (hstep : ∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ)))
    {u v : Fin (k + 1)} (huv : u < v) (huv_eq : γ u = γ v) :
    ∃ (k' : ℕ) (γ' : Fin (k' + 1) → C), k' < k ∧ γ' 0 = γ 0 ∧
      γ' ⟨k', Nat.lt_succ_self k'⟩ = γ ⟨k, Nat.lt_succ_self k⟩ ∧
      (∀ t : Fin k', 0 < M (some (γ' t.castSucc)) (some (γ' t.succ))) := by
  let d : ℕ := v.1 - u.1; let k' : ℕ := k - d
  have huv' : u.1 < v.1 := huv; have hv_le : v.1 ≤ k := Nat.lt_succ_iff.mp v.isLt
  let idx : Fin (k' + 1) → Fin (k + 1) :=
    fun t ↦ if t.1 ≤ u.1 then ⟨t.1, by omega⟩ else ⟨t.1 + d, by omega⟩
  refine ⟨k', γ ∘ idx, by omega, congrArg γ (Fin.ext (by simp [idx])), ?_, fun t ↦ ?_⟩
  · simp only [Function.comp_apply, idx]; split_ifs with hle
    · dsimp only [k', d] at hle
      rw [show (⟨k', by omega⟩ : Fin (k + 1)) = u from Fin.ext (by dsimp [k', d]; omega), huv_eq,
        show v = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp [k', d]; omega)]
    · exact congrArg γ (Fin.ext (by dsimp [k', d]; omega))
  · simp only [Function.comp_apply, idx]
    by_cases h0 : t.castSucc.1 ≤ u.1 <;> by_cases h1 : t.succ.1 ≤ u.1 <;>
      simp only [h0, h1, ↓reduceIte]
    · exact hstep ⟨t.1, by omega⟩
    · have h2 : t.1 = u.1 := by dsimp [Fin.succ] at h1; dsimp [Fin.castSucc] at h0; omega
      have hv_lt : v.1 < k := by omega
      rw [show (⟨t.castSucc.1, by omega⟩ : Fin (k + 1)) = u from Fin.ext h2,
        show (⟨t.succ.1 + d, by omega⟩ : Fin (k + 1)) = (⟨v.1, hv_lt⟩ : Fin k).succ from
          Fin.ext (by simp [Fin.succ, d]; omega), huv_eq]; exact hstep ⟨v.1, hv_lt⟩
    · exfalso; dsimp [Fin.succ] at h1; dsimp [Fin.castSucc] at h0; omega
    · rw [show (⟨t.castSucc.1 + d, by omega⟩ : Fin (k + 1)) =
          (⟨t.1 + d, by omega⟩ : Fin k).castSucc from Fin.ext rfl,
        show (⟨t.succ.1 + d, by omega⟩ : Fin (k + 1)) = (⟨t.1 + d, by omega⟩ : Fin k).succ from
          Fin.ext (by simp [Fin.succ]; omega)]; exact hstep ⟨t.1 + d, by omega⟩

private lemma nodup_ofFn_of_no_dup {k : ℕ} (g : Fin (k + 1) → C)
    (hshort : ∀ {u v : Fin (k + 1)}, u < v → g u = g v → False) : (List.ofFn g).Nodup := by
  rw [List.nodup_ofFn]; intro a b hab; by_contra hne
  rcases lt_trichotomy a b with h | rfl | h <;>
    [exact hshort h hab; exact hne rfl; exact hshort h hab.symm]

/-- Any positive-weight candidate cycle through `i` contains a duplicate-free (`Nodup`)
positive-weight candidate cycle through `i`. -/
theorem exists_simple_candidateCycleThrough {M : Matrix (Option C) (Option C) ℝ} {i : C}
    (hcyc : HasCandidateCycleThrough M i) :
    ∃ (k : ℕ) (γ : Fin (k + 1) → C), γ 0 = i ∧ (List.ofFn γ).Nodup ∧
      (∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ))) ∧
      0 < M (some (γ ⟨k, Nat.lt_succ_self k⟩)) (some (γ 0)) := by
  classical
  have hex := (hasCandidateCycleThrough_iff M i).mp hcyc
  let k := Nat.find hex; obtain ⟨γ, hγ0, hγstep, hγclose⟩ := Nat.find_spec hex
  refine ⟨k, γ, hγ0, nodup_ofFn_of_no_dup γ fun huv heq ↦ ?_, hγstep, hγclose⟩
  obtain ⟨_, _, hk', h0, hlast, hst⟩ := shortcut_fin_walk M γ hγstep huv heq
  exact Nat.find_min hex hk' ⟨_, h0.trans hγ0, hst, by rwa [h0, hlast]⟩

/-- If `i` is reachable from `none` (`⋆`) along positive-weight edges in `M`, then there exists
a duplicate-free (`Nodup`) candidate-only walk from `none` ending at `i` with every transition
strictly positive. -/
theorem exists_simple_path_from_star {M : Matrix (Option C) (Option C) ℝ} {i : C}
    (hreach : CanReachFromStar M i) :
    ∃ (r : ℕ) (f : Fin (r + 1) → C), f ⟨r, Nat.lt_succ_self r⟩ = i ∧ (List.ofFn f).Nodup ∧
      0 < M none (some (f 0)) ∧
      (∀ t : Fin r, 0 < M (some (f t.castSucc)) (some (f t.succ))) ∧
      0 < openWalkWeight M r f := by
  classical
  have hwalk_any : ∀ {y : Option C}, Relation.TransGen (fun a b : Option C ↦ 0 < M a b) none y →
      y = none ∨ ∃ (r : ℕ) (f : Fin (r + 1) → C), y = some (f ⟨r, Nat.lt_succ_self r⟩) ∧
        0 < M none (some (f 0)) ∧
        (∀ t : Fin r, 0 < M (some (f t.castSucc)) (some (f t.succ))) := by
    intro y hy; induction hy with
    | @single b hb =>
      rcases b with _ | j <;>
        [exact Or.inl rfl; exact Or.inr ⟨0, fun _ ↦ j, rfl, hb, Fin.elim0⟩]
    | @tail b c _ hbc ih =>
      rcases c with _ | j; · exact Or.inl rfl
      rcases ih with rfl | ⟨r, f, rfl, hf0, hfstep⟩
      · exact Or.inr ⟨0, fun _ ↦ j, rfl, hbc, Fin.elim0⟩
      · refine Or.inr ⟨r + 1, Fin.snoc f j,
          by change some j = some (Fin.snoc (α := fun _ ↦ C) f j (Fin.last _)); simp,
          by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact hf0, Fin.lastCases (by
            rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]; exact hbc) fun s ↦ by
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hfstep s⟩
  obtain ⟨r₀, f₀, hsome, hf₀, hfstep₀⟩ :=
    (hwalk_any ((canReachFromStar_iff M i).mp hreach)).resolve_left (by simp)
  have hex : ∃ r : ℕ, ∃ f : Fin (r + 1) → C, f ⟨r, Nat.lt_succ_self r⟩ = i ∧
      0 < M none (some (f 0)) ∧ (∀ t : Fin r, 0 < M (some (f t.castSucc)) (some (f t.succ))) :=
    ⟨r₀, f₀, Option.some.inj hsome.symm, hf₀, hfstep₀⟩
  let r := Nat.find hex; obtain ⟨f, hflast, hf0, hfstep⟩ := Nat.find_spec hex
  refine ⟨r, f, hflast, nodup_ofFn_of_no_dup f fun huv heq ↦ ?_, hf0, hfstep,
    by rw [openWalkWeight_def]; exact mul_pos hf0 (Finset.prod_pos fun t _ ↦ hfstep t)⟩
  obtain ⟨_, _, hr', h0, hlast, hst⟩ := shortcut_fin_walk M f hfstep huv heq
  exact Nat.find_min hex hr' ⟨_, hlast.trans hflast, by rwa [h0], hst⟩

-- ## Walk splitting and summability helpers

lemma sigma_fin_eq {n₁ n₂ : ℕ} {f₁ : Fin n₁ → C} {f₂ : Fin n₂ → C}
    (hn : n₁ = n₂) (hf : ∀ i (h1 : i < n₁) (h2 : i < n₂), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩) :
    (⟨n₁, f₁⟩ : Σ n : ℕ, Fin n → C) = ⟨n₂, f₂⟩ := by subst hn; congr 1; ext t; exact hf _ _ _

lemma rawWalk_ext {k₁ k₂ : ℕ} {f₁ : Fin (k₁ + 1) → C} {f₂ : Fin (k₂ + 1) → C}
    (hk : k₁ = k₂) (hf : ∀ i (h1 : i < k₁ + 1) (h2 : i < k₂ + 1), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩) :
    (⟨k₁, f₁⟩ : RawWalk C) = ⟨k₂, f₂⟩ := by subst hk; congr 1; ext t; exact hf _ _ _

lemma rawWalk_eq_of_toList_eq {w₁ w₂ : RawWalk C} (h : w₁.toList = w₂.toList) : w₁ = w₂ := by
  rcases w₁ with ⟨k₁, f₁⟩; rcases w₂ with ⟨k₂, f₂⟩
  obtain rfl : k₁ = k₂ := by simpa [RawWalk.length_toList] using congrArg List.length h
  congr 1; ext n; have hg := congrArg (·[n.1]?) h
  rw [RawWalk.toList_def, RawWalk.toList_def, List.getElem?_eq_getElem (by simpa using n.isLt),
    List.getElem?_eq_getElem (by simpa using n.isLt), List.getElem_ofFn, List.getElem_ofFn,
    Option.some.injEq] at hg; exact hg

private def listToRawWalk (l : List C) (hl : l ≠ []) : RawWalk C :=
  ⟨l.length - 1, fun t ↦ l[t.1]'(by have := List.length_pos_iff.mpr hl; omega)⟩

private lemma toList_listToRawWalk (l : List C) (hl : l ≠ []) :
    (listToRawWalk l hl).toList = l := by
  have hpos := List.length_pos_iff.mpr hl; rw [RawWalk.toList_def]
  exact List.ext_getElem (by simp [listToRawWalk]; omega) fun _ _ _ ↦
    by rw [List.getElem_ofFn]; rfl

lemma getLast?_ofFn_succ {k : ℕ} (f : Fin (k + 1) → C) :
    (List.ofFn f).getLast? = some (f ⟨k, Nat.lt_succ_self k⟩) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; simp

lemma toList_getLast?_eq_some {p : RawWalk C} {i : C}
    (hp : p.2 ⟨p.1, Nat.lt_succ_self p.1⟩ = i) : p.toList.getLast? = some i := by
  rw [RawWalk.toList_def, getLast?_ofFn_succ]; exact congrArg some hp

lemma rawWalkOfBallot_last {q : NonemptyBallot C} {i : C} (hq : q.1.getLast? = some i) :
    (rawWalkOfBallot q).2
      ⟨(rawWalkOfBallot q).1, Nat.lt_succ_self (rawWalkOfBallot q).1⟩ = i := by
  have hpos := List.length_pos_iff.mpr q.2.2; rw [rawWalkOfBallot_snd]
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hq
  simpa [rawWalkOfBallot_fst] using hq.2

/-- Index function obtained by concatenating a length-`r + 1` prefix with a length-`s` suffix. -/
@[expose]
def appendRawWalkFun (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C) :
    Fin (r + s + 1) → C :=
  fun j ↦ Fin.append f g (j.cast (Nat.add_right_comm r 1 s).symm)

/-- Concatenate a raw walk prefix `(r, f)` with a length-`s` candidate suffix `g`. -/
@[expose]
def appendRawWalk (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C) : RawWalk C :=
  ⟨r + s, appendRawWalkFun r s f g⟩

@[simp]
lemma appendRawWalk_fst (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C) :
    (appendRawWalk r s f g).1 = r + s := rfl

lemma appendRawWalkFun_apply_left (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C)
    {n : ℕ} (hn : n < r + 1) (hn' : n < r + s + 1) :
    appendRawWalkFun r s f g ⟨n, hn'⟩ = f ⟨n, hn⟩ := Fin.append_left f g ⟨n, hn⟩

lemma appendRawWalkFun_apply_right (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C)
    {n : ℕ} (hn : r + 1 ≤ n) (hn' : n < r + s + 1) :
    appendRawWalkFun r s f g ⟨n, hn'⟩ = g ⟨n - (r + 1), by omega⟩ := by
  dsimp only [appendRawWalkFun]
  rw [show (⟨n, hn'⟩ : Fin _).cast (Nat.add_right_comm r 1 s).symm =
    Fin.natAdd (r + 1) ⟨n - (r + 1), by omega⟩ from Fin.ext (by simp; omega), Fin.append_right]

lemma appendRawWalk_apply_left (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C)
    {n : ℕ} (hn : n < r + 1) (hn' : n < r + s + 1) :
    (appendRawWalk r s f g).2 ⟨n, hn'⟩ = f ⟨n, hn⟩ :=
  appendRawWalkFun_apply_left r s f g hn hn'

lemma appendRawWalk_apply_right (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C)
    {n : ℕ} (hn : r + 1 ≤ n) (hn' : n < r + s + 1) :
    (appendRawWalk r s f g).2 ⟨n, hn'⟩ = g ⟨n - (r + 1), by omega⟩ :=
  appendRawWalkFun_apply_right r s f g hn hn'

lemma appendRawWalk_toList (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C) :
    (appendRawWalk r s f g).toList = List.ofFn f ++ List.ofFn g := by
  rw [RawWalk.toList_def]; refine List.ext_getElem (by simp [appendRawWalk]) fun n h1 _ ↦ ?_
  rw [List.getElem_ofFn]; have hn' : n < r + s + 1 := by simpa [appendRawWalk] using h1
  by_cases hn : n < r + 1
  · rw [appendRawWalk_apply_left r s f g hn hn', List.getElem_append_left (by simp [hn]),
      List.getElem_ofFn]
  · rw [appendRawWalk_apply_right r s f g (by omega) hn',
      List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp

lemma rawWalkWeight_appendRawWalk (M : Matrix (Option C) (Option C) ℝ)
    (r s : ℕ) (f : Fin (r + 1) → C) (g : Fin s → C) :
    rawWalkWeight M (appendRawWalk r s f g) =
      openWalkWeight M r f * suffixWeight M s (f ⟨r, Nat.lt_succ_self r⟩) g :=
  rawWalkWeight_split M r s f g

lemma summable_ite_of_nonneg {α : Type*} {f : α → ℝ} (hf : Summable f)
    (hnn : ∀ x, 0 ≤ f x) (P : α → Prop) [DecidablePred P] :
    Summable fun x ↦ if P x then f x else 0 :=
  Summable.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact hnn x; exact le_rfl])
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact hnn x]) hf

private lemma tsum_ite_eq_subtype_of_imp {α : Type*} {P Q : α → Prop} [DecidablePred P]
    (himp : ∀ x, P x → Q x) (f : α → ℝ) :
    (∑' x : α, if P x then f x else 0) = ∑' x : {x : α // Q x}, if P x.1 then f x.1 else 0 := by
  classical
  have h : (fun x ↦ if P x then f x else 0) =
      {x : α | Q x}.indicator (fun x ↦ if P x then f x else 0) := by
    ext x; by_cases hQ : Q x <;>
      simp [Set.indicator, hQ, show ¬ Q x → ¬ P x from fun hnq hp ↦ hnq (himp x hp)]
  rw [h, ← tsum_subtype {x : α | Q x}]; rfl

private lemma tsum_ite_eq_subtype {α : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑' x : α, if P x then f x else 0) = ∑' x : {x : α // P x}, f x.1 := by
  rw [tsum_ite_eq_subtype_of_imp (fun _ (h : P _) ↦ h) f]; exact tsum_congr fun x ↦ by simp [x.2]

private def splitAtFirst [DecidableEq C] (i : C) : List C → List C × List C
  | [] => ([], [])
  | x :: xs => if x = i then ([], xs) else let p := splitAtFirst i xs; (x :: p.1, p.2)

private lemma splitAtFirst_spec [DecidableEq C] (i : C) : ∀ l : List C, i ∈ l →
    l = (splitAtFirst i l).1 ++ i :: (splitAtFirst i l).2 ∧ i ∉ (splitAtFirst i l).1
  | [], hi => by simp at hi
  | x :: xs, hi => by
    simp only [splitAtFirst]; by_cases hx : x = i; · subst hx; simp
    simp only [hx, ↓reduceIte]
    obtain ⟨h1, h2⟩ := splitAtFirst_spec i xs ((List.mem_cons.mp hi).resolve_left (Ne.symm hx))
    exact ⟨by simpa [List.cons_append] using congrArg (x :: ·) h1, by simp [Ne.symm hx, h2]⟩

private lemma list_first_split_unique {α : Type*} {i : α} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, i ∉ l₁ → i ∉ l₂ → l₁ ++ i :: r₁ = l₂ ++ i :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, heq => by simpa using heq
  | [], _ :: _, _, _, _, h₂, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact absurd heq.1.symm fun h ↦ h₂ (h ▸ List.mem_cons_self ..)
  | _ :: _, [], _, _, h₁, _, heq => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    exact absurd heq.1 fun h ↦ h₁ (h ▸ List.mem_cons_self ..)
  | a :: _, _ :: _, _, _, h₁, h₂, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htail⟩
    obtain ⟨hl, hr⟩ := list_first_split_unique (fun hm ↦ h₁ (List.mem_cons_of_mem a hm))
      (fun hm ↦ h₂ (List.mem_cons_of_mem a hm)) htail; exact ⟨congrArg (a :: ·) hl, hr⟩

private lemma nodup_getLast?_eq_split {α : Type*} {q : List α} {i : α}
    (hnd : q.Nodup) (hq : q.getLast? = some i) : ∃ l, q = l ++ [i] ∧ i ∉ l ∧ q ≠ [] := by
  have hne : q ≠ [] := fun h ↦ by simp [h] at hq
  obtain ⟨l, a, hl⟩ := (List.eq_nil_or_concat q).resolve_left hne
  rw [List.concat_eq_append] at hl
  have hlast : q.getLast? = some a := by
    rw [hl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])]; simp
  rw [hq, Option.some.injEq] at hlast; subst hlast; rw [hl, List.nodup_append] at hnd
  exact ⟨l, hl, fun hm ↦ hnd.2.2 i hm i (List.mem_singleton_self i) rfl, hne⟩

private lemma canReachFromStar_of_openWalkWeight_pos {M : Matrix (Option C) (Option C) ℝ}
    (hnn : ∀ x y, 0 ≤ M x y) {r : ℕ} {f : Fin (r + 1) → C} (hf : 0 < openWalkWeight M r f) :
    ∀ (t : ℕ) (ht : t < r + 1), CanReachFromStar M (f ⟨t, ht⟩) := by
  have h0 : 0 < M none (some (f 0)) := by
    by_contra! hle
    rw [openWalkWeight_def, le_antisymm hle (hnn _ _), zero_mul] at hf; exact lt_irrefl 0 hf
  have hstep (s : Fin r) : 0 < M (some (f s.castSucc)) (some (f s.succ)) := by
    by_contra! hle
    rw [openWalkWeight_def, Finset.prod_eq_zero (Finset.mem_univ s) (le_antisymm hle (hnn _ _)),
      mul_zero] at hf; exact lt_irrefl 0 hf
  intro t; induction t with
  | zero => intro _; exact Relation.TransGen.single h0
  | succ t ih => intro ht; exact Relation.TransGen.tail (ih (by omega)) (hstep ⟨t, by omega⟩)

private lemma appendRawWalkFun_inj (r s : ℕ) (f : Fin (r + 1) → C) :
    Function.Injective (appendRawWalkFun r s f) := fun g₁ g₂ h ↦ by
  ext t
  have h1 := congrFun h ⟨r + 1 + t.1, by omega⟩
  rw [appendRawWalkFun_apply_right r s f g₁ (by omega) (by omega),
    appendRawWalkFun_apply_right r s f g₂ (by omega) (by omega)] at h1
  simpa using h1

private lemma openSuffixWeight_sum_antitone [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (c : C) : Antitone fun s : ℕ ↦ ∑ g : Fin s → C, openSuffixWeight M s c g :=
  antitone_nat_of_succ_le fun s ↦ by
    rw [sum_openSuffixWeight_succ hstoch s c]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (g : Fin s → C) _ ↦ suffixWeight_nonneg hstoch.1 s c g]

private lemma tendsto_openSuffixWeight_of_reach [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1)
    {c : C} (hc : CanReachFromStar M c) :
    Filter.Tendsto (fun s : ℕ ↦ ∑ g : Fin s → C, openSuffixWeight M s c g)
      Filter.atTop (nhds 0) := by
  classical
  obtain ⟨r, f, hflast, _, _, _, hopen_pos⟩ := exists_simple_path_from_star hc
  have hle (s : ℕ) : (∑ g : Fin s → C, openSuffixWeight M s c g) ≤
      (∑ h : Fin (r + s + 1) → C, openWalkWeight M (r + s) h) / openWalkWeight M r f := by
    refine (le_div_iff₀' hopen_pos).mpr ?_
    have hrew : openWalkWeight M r f * (∑ g : Fin s → C, openSuffixWeight M s c g) =
        ∑ h ∈ Finset.univ.image (appendRawWalkFun r s f),
          openWalkWeight M (r + s) h := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ appendRawWalkFun_inj r s f h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [← hflast]; exact (openWalkWeight_append M r s f g).symm
    rw [hrew]
    exact Finset.sum_le_univ_sum_of_nonneg fun h ↦ openWalkWeight_nonneg hstoch.1 (r + s) h
  have hS_shift : Filter.Tendsto (fun s : ℕ ↦ ∑ h : Fin (r + s + 1) → C, openWalkWeight M (r + s) h)
      Filter.atTop (nhds 0) :=
    (tendsto_sum_openWalkWeight_of_tsum_eq_one hstoch hstar htot).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun s hs ↦ hs.trans (Nat.le_add_left s r)⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [zero_div] using hS_shift.div_const (openWalkWeight M r f))
    (fun s ↦ Finset.sum_nonneg fun g _ ↦ openSuffixWeight_nonneg hstoch.1 s c g) hle

lemma summable_suffixWeight_sigma_of_reach [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1)
    {c : C} (hc : CanReachFromStar M c) :
    Summable fun sg : Σ s : ℕ, Fin s → C ↦ suffixWeight M sg.1 c sg.2 := by
  have h1 := tsum_sum_suffixWeight_eq_one_of_tendsto hstoch
    (tendsto_openSuffixWeight_of_reach hstoch hstar htot hc)
  have hsum_s : Summable fun s : ℕ ↦ ∑ g : Fin s → C, suffixWeight M s c g := by
    by_contra hnot; rw [tsum_eq_zero_of_not_summable hnot] at h1; norm_num at h1
  refine (summable_sigma_of_nonneg (f := fun sg : Σ s : ℕ, Fin s → C ↦
    suffixWeight M sg.1 c sg.2) fun sg ↦ suffixWeight_nonneg hstoch.1 sg.1 c sg.2).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hsum_s⟩

lemma tsum_suffixWeight_sigma_eq_one_of_reach [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1)
    {c : C} (hc : CanReachFromStar M c) :
    (∑' sg : Σ s : ℕ, Fin s → C, suffixWeight M sg.1 c sg.2) = 1 := by
  rw [(summable_suffixWeight_sigma_of_reach hstoch hstar htot hc).tsum_sigma'
    fun _ ↦ (hasSum_fintype _).summable]
  simp only [tsum_fintype]
  exact tsum_sum_suffixWeight_eq_one_of_tendsto hstoch
    (tendsto_openSuffixWeight_of_reach hstoch hstar htot hc)

private lemma openWalkWeight_sum_split [Fintype C] (M : Matrix (Option C) (Option C) ℝ) (k m : ℕ) :
    (∑ h : Fin (k + m + 1) → C, openWalkWeight M (k + m) h) =
      ∑ f : Fin (k + 1) → C, openWalkWeight M k f *
        ∑ g : Fin m → C, openSuffixWeight M m (f ⟨k, Nat.lt_succ_self k⟩) g := by
  let e : (Fin (k + 1) → C) × (Fin m → C) ≃ (Fin (k + m + 1) → C) :=
    { toFun := fun p ↦ appendRawWalkFun k m p.1 p.2
      invFun := fun h ↦ (fun t ↦ h ⟨t.1, by omega⟩, fun t ↦ h ⟨k + 1 + t.1, by omega⟩)
      left_inv := fun ⟨f, g⟩ ↦ Prod.ext
        (funext fun t ↦ appendRawWalkFun_apply_left k m f g t.isLt (by omega))
        (funext fun t ↦ by
          have hr := appendRawWalkFun_apply_right k m f g (by omega : k + 1 ≤ k + 1 + t.1)
            (by omega : k + 1 + t.1 < k + m + 1)
          simpa using hr)
      right_inv := fun h ↦ funext fun j ↦ by
        dsimp only
        by_cases hj : j.1 < k + 1
        · have hl := appendRawWalkFun_apply_left k m (fun t : Fin (k + 1) ↦ h ⟨t.1, by omega⟩)
            (fun t : Fin m ↦ h ⟨k + 1 + t.1, by omega⟩) hj j.isLt
          exact hl.trans (congrArg h (Fin.ext rfl))
        · have hr := appendRawWalkFun_apply_right k m (fun t : Fin (k + 1) ↦ h ⟨t.1, by omega⟩)
            (fun t : Fin m ↦ h ⟨k + 1 + t.1, by omega⟩) (by omega : k + 1 ≤ j.1) j.isLt
          exact (congrArg (appendRawWalkFun k m _ _) (Fin.ext rfl)).trans
            (hr.trans (congrArg h (Fin.ext (by dsimp; omega)))) }
  rw [← Equiv.sum_comp e (openWalkWeight M (k + m)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ openWalkWeight_append M k m f g

lemma summable_rawWalk_length_mul_weight_of_tsum_eq_one [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) :
    Summable fun w : RawWalk C ↦ ((w.1 + 1 : ℕ) : ℝ) * rawWalkWeight M w := by
  classical
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
  have hex_m (c : C) : ∃ m : ℕ, 0 < m ∧
      (CanReachFromStar M c → ∑ g : Fin m → C, openSuffixWeight M m c g ≤ 1 / 2) := by
    by_cases hc : CanReachFromStar M c
    · obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_openSuffixWeight_of_reach hstoch hstar htot hc).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      exact ⟨max 1 m₀, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
        fun _ ↦ hm₀ _ (le_max_right _ _)⟩
    · exact ⟨1, Nat.one_pos, fun h ↦ absurd h hc⟩
  choose mf _ hmf_le using hex_m
  let m : ℕ := Finset.univ.sup mf + 1
  have hT_le (c : C) (hc : CanReachFromStar M c) :
      ∑ g : Fin m → C, openSuffixWeight M m c g ≤ 1 / 2 :=
    (openSuffixWeight_sum_antitone hstoch c
      (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ c)))).trans (hmf_le c hc)
  have hstep (k : ℕ) : S (k + m) ≤ S k * (1 / 2) := by
    dsimp only [S]; rw [openWalkWeight_sum_split M k m, Finset.sum_mul]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rcases (openWalkWeight_nonneg hstoch.1 k f).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hT_le _
        (canReachFromStar_of_openWalkWeight_pos hstoch.1 hpos k (Nat.lt_succ_self k))) hpos.le
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [S]; rw [sum_openWalkWeight_succ hstoch k]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (f : Fin (k + 1) → C) _ ↦ rawWalkWeight_nonneg hstoch.1 ⟨k, f⟩]
  have hS_q (q : ℕ) : S (q * m) ≤ (1 / 2 : ℝ) ^ q := by
    induction q with
    | zero =>
      have hrow := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow
      have hS0 : S 0 = ∑ c : C, M none (some c) := by
        dsimp only [S]
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm (openWalkWeight M 0)]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [openWalkWeight_def]
      simp [hS0, hrow]
    | succ q ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (hstep (q * m)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hS_sum : Summable S := Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 k f)
    (fun k ↦ ((hS_anti (Nat.div_mul_le_self k m)).trans (hS_q (k / m))).trans
      (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))))
    (summable_block_mul_pow (Nat.succ_pos _) (by norm_num) (by norm_num))
  have hpart (N : ℕ) : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * W k) =
      (∑ k ∈ Finset.range N, S k) - (N : ℝ) * S N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hWN : W N = S N - S (N + 1) := by linarith [sum_openWalkWeight_succ hstoch N]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hWN, Nat.cast_succ]; ring
  have hW_sum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * W k := by
    refine summable_of_sum_range_le (c := ∑' k : ℕ, S k)
      (fun k ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ rawWalkWeight_nonneg hstoch.1 _)) fun N ↦ ?_
    rw [hpart N]
    have hS_nn (k : ℕ) : 0 ≤ S k :=
      Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 k f
    linarith [hS_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hS_nn k,
      mul_nonneg (Nat.cast_nonneg N) (hS_nn N)]
  have heq : (fun k : ℕ ↦ ∑' f : Fin (k + 1) → C, ((k + 1 : ℕ) : ℝ) * rawWalkWeight M ⟨k, f⟩) =
      fun k ↦ ((k + 1 : ℕ) : ℝ) * W k := funext fun k ↦ by rw [tsum_fintype, ← Finset.mul_sum]
  exact (summable_sigma_of_nonneg (f := fun w : RawWalk C ↦ ((w.1 + 1 : ℕ) : ℝ) *
    rawWalkWeight M w) fun w ↦ mul_nonneg (Nat.cast_nonneg _)
      (rawWalkWeight_nonneg hstoch.1 w)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, heq ▸ hW_sum⟩

lemma openWalkWeight_pos_of_steps {M : Matrix (Option C) (Option C) ℝ}
    (q : NonemptyBallot C) (hhead : 0 < M none (some (q.1.head q.2.2)))
    (hsteps : ∀ t : ℕ, (ht : t + 1 < q.1.length) →
      0 < M (some (q.1[t]'(by omega))) (some (q.1[t + 1]'ht))) :
    0 < openWalkWeight M (rawWalkOfBallot q).1 (rawWalkOfBallot q).2 := by
  rw [openWalkWeight_def]
  have hfst : (rawWalkOfBallot q).1 + 1 = q.1.length := by
    have hp := List.length_pos_iff.mpr q.2.2; rw [rawWalkOfBallot_fst]; omega
  exact mul_pos (by simpa [rawWalkOfBallot_snd, List.head_eq_getElem q.2.2] using hhead)
    (Finset.prod_pos fun t _ ↦ by simpa [rawWalkOfBallot_snd] using hsteps t.1 (by omega))

lemma exists_validBallot_pos_of_tsum_eq_one [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) :
    0 < ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ) := by
  classical
  have hex : ∃ w : RawWalk C, rawWalkWeight M w ≠ 0 := by
    by_contra hall; push Not at hall; simp only [hall, tsum_zero] at htot; norm_num at htot
  obtain ⟨w, hwne⟩ := hex
  have hw_pos : 0 < rawWalkWeight M w := lt_of_le_of_ne (rawWalkWeight_nonneg hstoch.1 w) hwne.symm
  have hstep : w.toList.IsChain (fun a b ↦ 0 < M (some a) (some b)) := by
    rw [List.isChain_iff_getElem]; intro j hj
    have hj' : j < w.1 := by simpa [RawWalk.length_toList] using hj
    have hget1 : w.toList[j]'(by omega) = w.2 ⟨j, by omega⟩ := by
      simp only [RawWalk.toList_def, List.getElem_ofFn]
    have hget2 : w.toList[j + 1]'hj = w.2 ⟨j + 1, by omega⟩ := by
      simp only [RawWalk.toList_def, List.getElem_ofFn]
    have hw_j : M (some (w.2 ⟨j, by omega⟩)) (some (w.2 ⟨j + 1, by omega⟩)) ≠ 0 := fun h0 ↦ by
      have hp : (∏ t : Fin w.1, M (some (w.2 t.castSucc)) (some (w.2 t.succ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj'⟩ : Fin w.1)) h0
      rw [rawWalkWeight_def, hp, mul_zero, zero_mul] at hw_pos; exact lt_irrefl 0 hw_pos
    rw [hget1, hget2]
    exact lt_of_le_of_ne (hstoch.1 _ _) hw_j.symm
  let σ : NonemptyBallot C := lerwWalk w
  have hchain : σ.1.IsChain (fun a b ↦ 0 < M (some a) (some b)) := by
    rw [coe_lerwWalk]; exact List.isChain_loopErase hstep
  have h0_pos : 0 < M none (some (σ.1.head σ.2.2)) := by
    have h0 : 0 < M none (some (w.2 0)) := by
      by_contra! hle
      rw [rawWalkWeight_def, le_antisymm hle (hstoch.1 _ _), zero_mul, zero_mul] at hw_pos
      exact lt_irrefl 0 hw_pos
    have hh : σ.1.head? = some (w.2 0) := by
      rw [coe_lerwWalk, List.head?_loopErase, RawWalk.toList_def, List.head?_eq_getElem?,
        List.getElem?_ofFn]; simp
    have hh' : σ.1.head? = some (σ.1.head σ.2.2) := by
      rw [List.head_eq_getElem, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (List.length_pos_iff.mpr σ.2.2)]
    exact Option.some.inj (hh'.symm.trans hh) ▸ h0
  have hlast_pos : 0 < M (some ((rawWalkOfBallot σ).2
      ⟨(rawWalkOfBallot σ).1, Nat.lt_succ_self _⟩)) none := by
    have hl : 0 < M (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none := by
      by_contra! hle
      rw [rawWalkWeight_def, le_antisymm hle (hstoch.1 _ _), mul_zero] at hw_pos
      exact lt_irrefl 0 hw_pos
    have hgl : σ.1.getLast? = some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩) := by
      rw [coe_lerwWalk, List.getLast?_loopErase, RawWalk.toList_def, getLast?_ofFn_succ]
    rwa [rawWalkOfBallot_last hgl]
  have hσ_pos : 0 < rawWalkWeight M (rawWalkOfBallot σ) := by
    rw [rawWalkWeight_eq_open_mul_stop]
    exact mul_pos (openWalkWeight_pos_of_steps σ h0_pos (List.isChain_iff_getElem.mp hchain))
      hlast_pos
  exact lt_of_lt_of_le hσ_pos (Finset.single_le_sum
    (fun τ _ ↦ rawWalkWeight_nonneg hstoch.1 (rawWalkOfBallot τ)) (Finset.mem_univ σ))

lemma sarwAux_pos_of_pos [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) :
    ∀ (l : List C) (x : Option C) (V : Finset C), l.Nodup → (∀ z ∈ l, z ∉ V) →
      (l = [] → 0 < M x none) → (∀ a t, l = a :: t → 0 < M x (some a)) →
      (∀ t : ℕ, (ht : t + 1 < l.length) →
        0 < M (some (l[t]'(by omega))) (some (l[t + 1]'ht))) →
      (∀ z, l.getLast? = some z → 0 < M (some z) none) → 0 < sarwAux M x V l
  | [], x, V, _, _, hnil, _, _, _ => by
    have hstop := hnil rfl
    have hm : 0 < sarwAvailMass M x V := by
      rw [sarwAvailMass_def]
      linarith [Finset.sum_nonneg (s := Finset.univ \ V) fun y _ ↦ hM x (some y)]
    simp only [sarwAux_nil, hm.ne', ↓reduceIte]; exact div_pos hstop hm
  | a :: t, x, V, hnd, hdisj, _, hhead, hsteps, hlast => by
    have hnd' := List.nodup_cons.mp hnd
    have haV := hdisj a (List.mem_cons_self ..)
    have hxa := hhead a t rfl
    have hm : 0 < sarwAvailMass M x V := by
      rw [sarwAvailMass_def]
      have hle : M x (some a) ≤ ∑ c ∈ Finset.univ \ V, M x (some c) := Finset.single_le_sum
        (fun c _ ↦ hM x (some c)) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haV⟩)
      linarith [hM x none]
    simp only [sarwAux_cons, haV, ↓reduceIte]
    refine mul_pos (div_pos hxa hm) (sarwAux_pos_of_pos hM t (some a) (insert a V) hnd'.2
      (fun z hz ↦ Finset.mem_insert.not.mpr
        (not_or.mpr ⟨fun hza ↦ hnd'.1 (hza ▸ hz), hdisj z (List.mem_cons_of_mem a hz)⟩))
      (fun ht0 ↦ hlast a (by simp [ht0])) (fun b t' hbt ↦ by
        simpa [hbt] using hsteps 0 (by simp [hbt]))
      (fun u hu ↦ hsteps (u + 1) (by simpa using hu))
      (fun z hz ↦ hlast z (by cases t <;> simp_all)))

private lemma terminatePrefixAux_isPrefix [DecidableEq C] (seen : List C) :
    ∀ l : List C, ∃ tail : List C, l = terminatePrefixAux seen l ++ tail
  | [] => ⟨[], by simp⟩
  | x :: xs => by
    simp only [terminatePrefixAux_cons]; split_ifs
    · exact ⟨x :: xs, by simp⟩
    · exact (terminatePrefixAux_isPrefix (x :: seen) xs).imp fun _ h ↦ by
        simpa [List.cons_append] using congrArg (x :: ·) h

lemma canReachFromStar_of_distMentionFreq_pos [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R ≠ .maxEntropy) (hR_rej : R ≠ .reject) (hR_sarw : R ≠ .sarw)
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) {i : C}
    (hment : 0 < distMentionFreq (genBallotDist R M) i) : CanReachFromStar M i := by
  have hof_map (φ : RawWalk C → NonemptyBallot C) (hsub : ∀ w, (φ w).1 ⊆ w.toList)
      (hprob : ∀ σ, (genBallotDist R M σ).toReal =
        ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) : CanReachFromStar M i := by
    have hex : ∃ σ ∈ (Finset.univ : Finset (NonemptyBallot C)),
        0 < (if i ∈ σ.1 then (genBallotDist R M σ).toReal else 0) := by
      by_contra hall; push Not at hall
      have hle : distMentionFreq (genBallotDist R M) i ≤ 0 := by
        rw [distMentionFreq_def]; exact Finset.sum_nonpos fun σ hσ ↦ hall σ hσ
      linarith
    obtain ⟨σ, _, hσ⟩ := hex
    split_ifs at hσ with hi_σ; swap; · exact absurd rfl hσ.ne'
    rw [hprob σ] at hσ
    by_contra hno
    have hz : ∀ w : RawWalk C, (if φ w = σ then rawWalkWeight M w else 0) = 0 := fun w ↦ by
      split_ifs with hw
      · by_contra hne
        have hw_pos : 0 < rawWalkWeight M w :=
          lt_of_le_of_ne (rawWalkWeight_nonneg hstoch.1 w) (Ne.symm hne)
        have hopen_pos : 0 < openWalkWeight M w.1 w.2 := by
          by_contra! hle
          rw [rawWalkWeight_eq_open_mul_stop] at hw_pos
          linarith [mul_nonpos_of_nonpos_of_nonneg hle
            (hstoch.1 (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none)]
        have hi_w : i ∈ w.toList := hsub w (hw ▸ hi_σ)
        rw [RawWalk.toList_def, List.mem_ofFn] at hi_w
        obtain ⟨t, rfl⟩ := hi_w
        exact hno (canReachFromStar_of_openWalkWeight_pos hstoch.1 hopen_pos t.1 t.isLt)
      · rfl
    simp_rw [hz, tsum_zero] at hσ; exact lt_irrefl 0 hσ
  cases R with
  | reject => exact absurd rfl hR_rej
  | maxEntropy => exact absurd rfl hR
  | sarw => exact absurd rfl hR_sarw
  | terminate =>
    exact hof_map terminateWalk (fun w x hx ↦ by
      obtain ⟨tl, htl⟩ := terminatePrefixAux_isPrefix [] w.toList
      rw [coe_terminateWalk, terminatePrefix_def] at hx; rw [htl]; exact List.mem_append_left tl hx)
      (fun σ ↦ by rw [genBallotDist_terminate_toReal_of_sum_eq_one hstoch.1
        (sum_terminateBallotProb_eq_one_of_tsum_eq_one hstoch htot), terminateBallotProb_def])
  | keepFirst =>
    exact hof_map keepFirstWalk (fun w x hx ↦
      (mem_keepFirstList_iff w.toList x).mp (by simpa [coe_keepFirstWalk] using hx))
      (fun σ ↦ by rw [genBallotDist_keepFirst_toReal_of_sum_eq_one hstoch.1
        (sum_keepFirstBallotProb_eq_one_of_tsum_eq_one hstoch htot), keepFirstBallotProb_def])
  | lerw =>
    exact hof_map lerwWalk (fun w x hx ↦
      List.loopErase_subset w.toList (by simpa [coe_lerwWalk] using hx))
      (fun σ ↦ by rw [genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1
        (sum_lerwBallotProb_eq_one_of_tsum_eq_one hstoch htot), lerwBallotProb_def])

lemma sum_ballots_mem_eq_sum_split [Fintype C] [DecidableEq C] (i : C) (F : List C → ℝ) :
    (∑ σ : NonemptyBallot C, if i ∈ σ.1 then F σ.1 else 0) =
      ∑ q : NonemptyBallot C, if q.1.getLast? = some i then
        ∑ s : Ballot C, if ∀ c ∈ s.1, c ∉ q.1 then F (q.1 ++ s.1) else 0 else 0 := by
  let P := Finset.univ.filter fun p : NonemptyBallot C × Ballot C ↦
    p.1.1.getLast? = some i ∧ ∀ c ∈ p.2.1, c ∉ p.1.1
  have hbij : ∑ p ∈ P, F (p.1.1 ++ p.2.1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : NonemptyBallot C ↦ i ∈ σ.1), F σ.1 := by
    refine Finset.sum_bij (fun p hp ↦ ⟨p.1.1 ++ p.2.1, List.nodup_append.mpr ⟨p.1.2.1, p.2.2,
      fun _ ha _ hb heq ↦ (Finset.mem_filter.mp hp).2.2 _ hb (heq ▸ ha)⟩,
      List.append_ne_nil_of_left_ne_nil p.1.2.2 _⟩) (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, List.mem_append_left _ (List.mem_of_getLast?
          (Finset.mem_filter.mp hp).2.1)⟩) (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        obtain ⟨l₁, hl₁, hi₁, _⟩ :=
          nodup_getLast?_eq_split p₁.1.2.1 (Finset.mem_filter.mp hp₁).2.1
        obtain ⟨l₂, hl₂, hi₂, _⟩ :=
          nodup_getLast?_eq_split p₂.1.2.1 (Finset.mem_filter.mp hp₂).2.1
        obtain ⟨hll, hrr⟩ := list_first_split_unique hi₁ hi₂
          (by simpa [hl₁, hl₂, List.append_assoc] using congrArg Subtype.val heq)
        exact Prod.ext (Subtype.ext (by rw [hl₁, hl₂, hll])) (Subtype.ext hrr)) (fun σ hσ ↦ by
        obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem (Finset.mem_filter.mp hσ).2
        have hnd := σ.2.1; rw [h_eq, List.nodup_append] at hnd
        let q : NonemptyBallot C := ⟨l₁ ++ [i], List.nodup_append.mpr ⟨hnd.1,
          List.nodup_singleton i, fun _ ha _ hb heq ↦
            hnd.2.2 _ ha _ (by rw [List.mem_singleton.mp hb]; simp) heq⟩, by simp⟩
        refine ⟨(q, ⟨l₂, (List.nodup_cons.mp hnd.2.1).2⟩), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [q], fun c hc hcq ↦ (List.mem_append.mp hcq).elim
            (fun h1 ↦ hnd.2.2 c h1 c (List.mem_cons_of_mem i hc) rfl) fun h2 ↦
            (List.nodup_cons.mp hnd.2.1).1 (List.mem_singleton.mp h2 ▸ hc)⟩,
          Subtype.ext (by simp [q, h_eq])⟩) (fun _ _ ↦ rfl)
  rw [← Finset.sum_filter, ← hbij]; simp only [P, Finset.sum_filter]; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q.1.getLast? = some i <;> simp [hq]

lemma sum_fiber_tsum_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (φ : RawWalk C → NonemptyBallot C) (P : NonemptyBallot C → Prop) [DecidablePred P] :
    (∑ σ : NonemptyBallot C, if P σ then
        ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0 else 0) =
      ∑' w : RawWalk C, if P (φ w) then rawWalkWeight M w else 0 := by
  simp_rw [show ∀ σ : NonemptyBallot C, (if P σ then ∑' w : RawWalk C, if φ w = σ then
      rawWalkWeight M w else 0 else 0) = ∑' w : RawWalk C, if P σ ∧ φ w = σ then
      rawWalkWeight M w else 0 from fun σ ↦ by by_cases hP : P σ <;> simp [hP]]
  rw [← Summable.tsum_finsetSum fun σ _ ↦ summable_ite_of_nonneg
    (summable_rawWalkWeight_of_stochastic hstoch) (rawWalkWeight_nonneg hstoch.1) _]
  refine tsum_congr fun w ↦ ?_
  rw [Finset.sum_eq_single_of_mem (φ w) (Finset.mem_univ _) fun _ _ hne ↦ by simp [Ne.symm hne]]
  by_cases hPw : P (φ w) <;> simp [hPw]

lemma cyclePrefix_of_simple {M : Matrix (Option C) (Option C) ℝ} {i : C} {k : ℕ}
    {γ : Fin (k + 1) → C} (hγ0 : γ 0 = i) (hγnd : (List.ofFn γ).Nodup)
    (hγstep : ∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ)))
    (hγclose : 0 < M (some (γ ⟨k, Nat.lt_succ_self k⟩)) (some (γ 0))) :
    ∃ (q₀ : NonemptyBallot C) (y₀ : C), q₀.1.length = k + 1 ∧ q₀.1.getLast? = some i ∧
      y₀ ∈ q₀.1 ∧ q₀.1.head q₀.2.2 = y₀ ∧ 0 < M (some i) (some y₀) ∧
      (∀ t : ℕ, (ht : t + 1 < q₀.1.length) →
        0 < M (some (q₀.1[t]'(by omega))) (some (q₀.1[t + 1]'ht))) := by
  let idx : Fin (k + 1) → Fin (k + 1) := fun t ↦ if h : t.1 < k then ⟨t.1 + 1, by omega⟩ else 0
  let qf : Fin (k + 1) → C := fun t ↦ γ (idx t)
  have hq_nd : (List.ofFn qf).Nodup := List.nodup_ofFn.mpr fun a b hab ↦ by
    have hid := (List.nodup_ofFn.mp hγnd) hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;>
      simp only [idx, ha, hb, ↓reduceDIte, Fin.ext_iff, Fin.val_zero] at hid ⊢ <;> omega
  let q₀ : NonemptyBallot C := ⟨List.ofFn qf, hq_nd, by simp⟩
  refine ⟨q₀, q₀.1.head q₀.2.2, by simp [q₀],
    by dsimp [q₀]; rw [getLast?_ofFn_succ]; simp [qf, idx, hγ0], List.head_mem q₀.2.2, rfl, ?_,
    fun t ht ↦ ?_⟩
  · rw [List.head_eq_getElem q₀.2.2]; simp only [q₀, List.getElem_ofFn, qf, idx]
    split_ifs with hk0
    · simpa [hγ0] using hγstep ⟨0, hk0⟩
    · simpa [show k = 0 by omega, hγ0] using hγclose
  · have htk : t < k := by simpa [q₀] using ht
    simp only [q₀, List.getElem_ofFn, qf, idx, htk, ↓reduceDIte]; split_ifs with ht1
    · exact hγstep ⟨t + 1, ht1⟩
    · simpa [show t + 1 = k by omega] using hγclose

-- ## Terminate and keep-first stopping-weight inequalities

private lemma terminatePrefixAux_seen_congr [DecidableEq C] {s₁ s₂ : List C}
    (hs : ∀ x : C, x ∈ s₁ ↔ x ∈ s₂) : ∀ l, terminatePrefixAux s₁ l = terminatePrefixAux s₂ l
  | [] => by simp
  | a :: t => by simp only [terminatePrefixAux_cons, hs a]; split_ifs <;>
      [rfl; exact congrArg (a :: ·) (terminatePrefixAux_seen_congr (fun x ↦ by simp [hs x]) t)]

private lemma terminatePrefixAux_append_of_nodup [DecidableEq C] :
    ∀ {q rest : List C}, q.Nodup → ∀ seen : List C, (∀ c ∈ q, c ∉ seen) →
      terminatePrefixAux seen (q ++ rest) = q ++ terminatePrefixAux (q ++ seen) rest
  | [], _, _, _, _ => by simp
  | x :: xs, rest, hq, seen, hdisj => by
    have hnd := List.nodup_cons.mp hq
    simp only [List.cons_append, terminatePrefixAux_cons, hdisj x (List.mem_cons_self ..),
      ↓reduceIte]
    rw [terminatePrefixAux_append_of_nodup hnd.2 (x :: seen) fun c hc hm ↦
      (List.mem_cons.mp hm).elim (fun h ↦ hnd.1 (h ▸ hc)) (hdisj c (List.mem_cons_of_mem x hc))]
    exact congrArg (x :: xs ++ ·) (terminatePrefixAux_seen_congr
      (fun y ↦ by simp only [List.mem_append, List.mem_cons]; tauto) rest)

private lemma mem_terminatePrefixAux_disjoint [DecidableEq C] (seen : List C) :
    ∀ (l : List C) {y : C}, y ∈ terminatePrefixAux seen l → y ∉ seen
  | [], _, hy => by simp at hy
  | x :: xs, y, hy => by
    simp only [terminatePrefixAux_cons] at hy; split_ifs at hy with hx; · simp at hy
    exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hx) fun hy' ↦
      (not_or.mp (List.mem_cons.not.mp (mem_terminatePrefixAux_disjoint (x :: seen) xs hy'))).2

private lemma keepFirstAux_seen_congr [DecidableEq C] {s₁ s₂ : List C}
    (hs : ∀ x : C, x ∈ s₁ ↔ x ∈ s₂) : ∀ l : List C, keepFirstAux s₁ l = keepFirstAux s₂ l
  | [] => by simp
  | a :: t => by simp only [keepFirstAux_cons, hs a]; split_ifs <;>
      [exact keepFirstAux_seen_congr hs t;
        exact congrArg (a :: ·) (keepFirstAux_seen_congr (fun x ↦ by simp [hs x]) t)]

private lemma keepFirstAux_append [DecidableEq C] :
    ∀ (q rest seen : List C),
      keepFirstAux seen (q ++ rest) = keepFirstAux seen q ++ keepFirstAux (q ++ seen) rest
  | [], _, _ => by simp
  | x :: xs, rest, seen => by
    simp only [List.cons_append, keepFirstAux_cons]; split_ifs with hx
    · rw [keepFirstAux_append xs rest seen]; congr 1
      exact keepFirstAux_seen_congr (fun y ↦ by
        simp only [List.mem_append, List.mem_cons]
        exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ Or.inr (he ▸ hx)) id⟩) rest
    · rw [keepFirstAux_append xs rest (x :: seen), List.cons_append]; congr 2
      exact keepFirstAux_seen_congr (fun y ↦ by simp only [List.mem_append, List.mem_cons]; tauto)
        rest

private lemma mem_keepFirstAux_disjoint [DecidableEq C] (seen : List C) :
    ∀ (l : List C) {y : C}, y ∈ keepFirstAux seen l → y ∉ seen
  | [], _, hy => by simp at hy
  | x :: xs, y, hy => by
    simp only [keepFirstAux_cons] at hy; split_ifs at hy with hx
    · exact mem_keepFirstAux_disjoint seen xs hy
    · exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hx) fun hy' ↦
        (not_or.mp (List.mem_cons.not.mp (mem_keepFirstAux_disjoint (x :: seen) xs hy'))).2

private def splitRawWalkEquiv [DecidableEq C] (i : C) (φ : RawWalk C → NonemptyBallot C)
    (P : RawWalk C → Prop)
    (hp_split : ∀ p : RawWalk C, P p → ∃ pl, p.toList = pl ++ [i] ∧ i ∉ pl)
    (hp_mem : ∀ (p : RawWalk C) (sg : Σ s : ℕ, Fin s → C), P p →
      i ∈ (φ (appendRawWalk p.1 sg.1 p.2 sg.2)).1)
    (hw_inv : ∀ w : RawWalk C, i ∈ (φ w).1 →
      i ∈ w.toList ∧ P (listToRawWalk ((splitAtFirst i w.toList).1 ++ [i]) (by simp))) :
    {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ≃ {w : RawWalk C // i ∈ (φ w).1} :=
  { toFun := fun ⟨p, sg⟩ ↦ ⟨appendRawWalk p.1.1 sg.1 p.1.2 sg.2, hp_mem p.1 sg p.2⟩
    invFun := fun ⟨w, hw⟩ ↦ let sp := splitAtFirst i w.toList
      (⟨listToRawWalk (sp.1 ++ [i]) (by simp), (hw_inv w hw).2⟩, ⟨sp.2.length, fun t ↦ sp.2[t.1]⟩)
    left_inv := fun ⟨⟨p, hp⟩, ⟨s, g⟩⟩ ↦ by
      obtain ⟨pl, hpl, hpi⟩ := hp_split p hp
      have hw0 : (appendRawWalk p.1 s p.2 g).toList = pl ++ i :: List.ofFn g := by
        rw [appendRawWalk_toList, ← RawWalk.toList_def, hpl, List.append_assoc]; rfl
      have hsp := splitAtFirst_spec i (appendRawWalk p.1 s p.2 g).toList (by rw [hw0]; simp)
      obtain ⟨h1, h2⟩ := list_first_split_unique hsp.2 hpi (hsp.1.symm.trans hw0)
      refine Prod.ext (Subtype.ext (rawWalk_eq_of_toList_eq (by rw [toList_listToRawWalk, h1,
        ← hpl]))) (sigma_fin_eq (by rw [h2, List.length_ofFn]) fun n hn1 hn2 ↦ ?_)
      have hg := congrArg (·[n]?) h2
      rw [List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem (by simpa using hn2),
        List.getElem_ofFn, Option.some.injEq] at hg; exact hg
    right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (rawWalk_eq_of_toList_eq (by
      have hsp := splitAtFirst_spec i w.toList (hw_inv w hw).1
      rw [appendRawWalk_toList, ← RawWalk.toList_def, toList_listToRawWalk,
        show List.ofFn (fun t : Fin _ ↦ (splitAtFirst i w.toList).2[t.1]) =
          (splitAtFirst i w.toList).2 from List.ext_getElem (by simp) fun _ _ _ ↦ by simp,
        List.append_assoc, List.singleton_append, ← hsp.1])) }

private lemma stoppingWeight_split_rule_le_and_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) (i : C)
    (R : GenerationRule) (φ : RawWalk C → NonemptyBallot C)
    (hment_pos : 0 < distMentionFreq (genBallotDist R M) i)
    (hstop_pos : 0 < M (some i) none) (hreach : CanReachFromStar M i)
    (hprob : ∀ σ : NonemptyBallot C, (genBallotDist R M σ).toReal =
      ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0)
    (P : RawWalk C → Prop) (cond : List C → List C → Prop)
    (e : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ≃ {w : RawWalk C // i ∈ (φ w).1})
    (he_app : ∀ p sg, (e (p, sg)).1 = appendRawWalk p.1.1 sg.1 p.1.2 sg.2)
    (hp_last : ∀ p : RawWalk C, P p → p.2 ⟨p.1, Nat.lt_succ_self p.1⟩ = i)
    (hcond_iff : ∀ (p : {p : RawWalk C // P p}) sg,
      (φ (e (p, sg)).1).1.getLast? = some i ↔ cond p.1.toList (List.ofFn sg.2))
    (hcond_nil : ∀ p : RawWalk C, P p → cond p.toList [])
    (hcyc_P : ∀ q₀ : NonemptyBallot C, q₀.1.Nodup → q₀.1.getLast? = some i →
      P (rawWalkOfBallot q₀))
    (hcyc_cond : ∀ q₀ : NonemptyBallot C, ∀ y₀ ∈ q₀.1, cond q₀.1 [y₀]) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession R M) i ∧
      (IsTwoSided M → HasCandidateCycleThrough M i →
        stoppingWeight M i < stoppingWeight (iterateSuccession R M) i) := by
  classical
  let ν := genBallotDist R M; let sg0 : Σ s : ℕ, Fin s → C := ⟨0, Fin.elim0⟩
  have hsum_w := summable_rawWalkWeight_of_stochastic hstoch
  have hsuff_sum := summable_suffixWeight_sigma_of_reach hstoch hstar htot hreach
  have hsuff_one := tsum_suffixWeight_sigma_eq_one_of_reach hstoch hstar htot hreach
  have hsuff_nn (sg : Σ s : ℕ, Fin s → C) := suffixWeight_nonneg hstoch.1 sg.1 i sg.2
  let term (p : {p : RawWalk C // P p}) (sg : Σ s : ℕ, Fin s → C) : ℝ :=
    if cond p.1.toList (List.ofFn sg.2) then suffixWeight M sg.1 i sg.2 else 0
  have hcond_nn (p) (sg) : 0 ≤ term p sg := by
    dsimp only [term]; split_ifs <;> [exact hsuff_nn sg; exact le_rfl]
  have he_w (x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C)) : rawWalkWeight M (e x).1 =
      openWalkWeight M x.1.1.1 x.1.1.2 * suffixWeight M x.2.1 i x.2.2 := by
    rw [he_app x.1 x.2, rawWalkWeight_appendRawWalk, hp_last x.1.1 x.1.2]
  have hsum_prod : Summable fun x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ↦
      openWalkWeight M x.1.1.1 x.1.1.2 * suffixWeight M x.2.1 i x.2.2 := by
    simp_rw [← he_w]
    exact (Equiv.summable_iff e).mpr (hsum_w.comp_injective Subtype.val_injective)
  have hsum_open : Summable fun p : {p : RawWalk C // P p} ↦ openWalkWeight M p.1.1 p.1.2 := by
    simpa [Function.comp_def, sg0, suffixWeight_def, openSuffixWeight_def, hstop_pos.ne'] using
      (hsum_prod.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1 :
        Function.Injective (·, sg0))).mul_right (M (some i) none)⁻¹
  have hden_eq : distMentionFreq ν i =
      ∑' p : {p : RawWalk C // P p}, openWalkWeight M p.1.1 p.1.2 := by
    rw [distMentionFreq_def]; dsimp only [ν]; simp_rw [hprob]
    rw [sum_fiber_tsum_eq hstoch φ (fun σ ↦ i ∈ σ.1), tsum_ite_eq_subtype
      (fun w : RawWalk C ↦ i ∈ (φ w).1), ← Equiv.tsum_eq e _]
    simp_rw [he_w]; rw [hsum_prod.tsum_prod]
    exact tsum_congr fun _ ↦ by dsimp only; rw [hsuff_sum.tsum_mul_left, hsuff_one, mul_one]
  let innerNum (p : {p : RawWalk C // P p}) : ℝ := ∑' sg : Σ s : ℕ, Fin s → C, term p sg
  have hinner_sum (p : {p : RawWalk C // P p}) : Summable (term p) :=
    summable_ite_of_nonneg hsuff_sum hsuff_nn (fun sg ↦ cond p.1.toList (List.ofFn sg.2))
  have hval0 (p : {p : RawWalk C // P p}) : term p sg0 = M (some i) none := by
    simp [term, sg0, hcond_nil p.1 p.2, suffixWeight_def, openSuffixWeight_def]
  have hnum_eq : distPairFreq ν (some i) none =
      ∑' p : {p : RawWalk C // P p}, openWalkWeight M p.1.1 p.1.2 * innerNum p := by
    rw [distPairFreq_def]; dsimp only [ν]; simp_rw [hasAdj_some_none_iff, hprob]
    rw [sum_fiber_tsum_eq hstoch φ (fun σ ↦ σ.1.getLast? = some i),
      tsum_ite_eq_subtype_of_imp (fun _ hgl ↦ List.mem_of_getLast? hgl), ← Equiv.tsum_eq e _]
    have hsum_num : Summable fun x : {p : RawWalk C // P p} × (Σ s : ℕ, Fin s → C) ↦
        if (φ (e x).1).1.getLast? = some i then rawWalkWeight M (e x).1 else 0 := by
      simp_rw [he_w]; exact summable_ite_of_nonneg hsum_prod
        (fun x ↦ mul_nonneg (openWalkWeight_nonneg hstoch.1 _ _) (hsuff_nn x.2)) _
    rw [hsum_num.tsum_prod]; refine tsum_congr fun p ↦ ?_
    rw [show (fun sg : Σ s : ℕ, Fin s → C ↦ if (φ (e (p, sg)).1).1.getLast? = some i then
          rawWalkWeight M (e (p, sg)).1 else 0) = fun sg ↦ openWalkWeight M p.1.1 p.1.2 *
        term p sg from by
          ext sg; simp only [he_w (p, sg), hcond_iff p sg, term]; split_ifs <;> simp,
      (hinner_sum p).tsum_mul_left]
  have hsum_rhs : Summable fun p : {p : RawWalk C // P p} ↦
      openWalkWeight M p.1.1 p.1.2 * innerNum p :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (openWalkWeight_nonneg hstoch.1 _ _)
      (tsum_nonneg (hcond_nn p))) (fun p ↦ mul_le_of_le_one_right
      (openWalkWeight_nonneg hstoch.1 _ _) (((hinner_sum p).tsum_le_tsum (fun sg ↦ by
        dsimp only [term]; split_ifs <;> [exact le_rfl; exact hsuff_nn sg])
        hsuff_sum).trans_eq hsuff_one)) hsum_open
  have hle_pt (p : {p : RawWalk C // P p}) : M (some i) none * openWalkWeight M p.1.1 p.1.2 ≤
      openWalkWeight M p.1.1 p.1.2 * innerNum p := by
    rw [mul_comm (M (some i) none)]; exact mul_le_mul_of_nonneg_left ((hval0 p).symm.trans_le
      ((hinner_sum p).le_tsum sg0 fun sg _ ↦ hcond_nn p sg)) (openWalkWeight_nonneg hstoch.1 _ _)
  rw [stoppingWeight_eq, stoppingWeight_eq, iterateSuccession_def, distSuccessionMatrix_apply,
    distExtMentionFreq_some, le_div_iff₀ hment_pos, lt_div_iff₀ hment_pos, hden_eq, hnum_eq,
    ← hsum_open.tsum_mul_left]
  refine ⟨(hsum_open.mul_left _).tsum_le_tsum hle_pt hsum_rhs, fun htwo hcyc ↦ ?_⟩
  have htwo' := (isTwoSided_iff M).mp htwo
  obtain ⟨k, γ, hγ0, hγnd, hγstep, hγclose⟩ := exists_simple_candidateCycleThrough hcyc
  obtain ⟨q₀, y₀, _, hq_last, hy₀_mem, hq_head, hy₀_step, hsteps⟩ :=
    cyclePrefix_of_simple hγ0 hγnd hγstep hγclose
  let p₀ : {p : RawWalk C // P p} := ⟨rawWalkOfBallot q₀, hcyc_P q₀ q₀.2.1 hq_last⟩
  have hstrict_p₀ : M (some i) none * openWalkWeight M p₀.1.1 p₀.1.2 <
      openWalkWeight M p₀.1.1 p₀.1.2 * innerNum p₀ := by
    let sg1 : Σ s : ℕ, Fin s → C := ⟨1, fun _ ↦ y₀⟩
    have hle := (hinner_sum p₀).sum_le_tsum ({sg0, sg1} : Finset (Σ s : ℕ, Fin s → C))
      fun sg _ ↦ hcond_nn p₀ sg
    rw [Finset.sum_pair fun h ↦ by simpa [sg0, sg1] using congrArg Sigma.fst h, hval0 p₀,
      show term p₀ sg1 = M (some i) (some y₀) * M (some y₀) none by simp [term, sg1, p₀,
        toList_rawWalkOfBallot, hcyc_cond q₀ y₀ hy₀_mem, suffixWeight_def, openSuffixWeight_def]]
      at hle
    rw [mul_comm (M (some i) none)]; exact mul_lt_mul_of_pos_left
      (by linarith [mul_pos hy₀_step (htwo'.2 y₀)])
      (openWalkWeight_pos_of_steps q₀ (hq_head ▸ htwo'.1 y₀) hsteps)
  exact (hsum_open.mul_left _).tsum_lt_tsum hle_pt hstrict_p₀ hsum_rhs

private lemma getLast?_append_eq_self_iff {α : Type*} {l₁ l₂ : List α} {i : α}
    (hlast : l₁.getLast? = some i) (hdisj : i ∉ l₂) :
    (l₁ ++ l₂).getLast? = some i ↔ l₂ = [] := by
  cases l₂ with
  | nil => simp [hlast]
  | cons b u =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b u)]
    exact ⟨fun hgl ↦ absurd (List.mem_of_getLast? hgl) hdisj, fun h ↦ by simp at h⟩

lemma stoppingWeight_terminate_le_and_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) {i : C}
    (hment_pos : 0 < distMentionFreq (genBallotDist .terminate M) i)
    (hstop_pos : 0 < M (some i) none) (hreach : CanReachFromStar M i) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession .terminate M) i ∧
      (IsTwoSided M → HasCandidateCycleThrough M i →
        stoppingWeight M i < stoppingWeight (iterateSuccession .terminate M) i) := by
  let P : RawWalk C → Prop := fun p ↦ p.toList.Nodup ∧ p.2 ⟨p.1, Nat.lt_succ_self p.1⟩ = i
  let e := splitRawWalkEquiv i terminateWalk P
    (fun p hp ↦ (nodup_getLast?_eq_split hp.1 (toList_getLast?_eq_some hp.2)).imp fun _ h ↦
      ⟨h.1, h.2.1⟩) (fun p sg hp ↦ by
      rw [coe_terminateWalk, appendRawWalk_toList, terminatePrefix_def, ← RawWalk.toList_def,
        terminatePrefixAux_append_of_nodup hp.1 [] (by simp)]
      exact List.mem_append_left _ (List.mem_of_getLast? (toList_getLast?_eq_some hp.2)))
    (fun w hw ↦ by
      obtain ⟨tl, htl⟩ := terminatePrefixAux_isPrefix [] w.toList
      have hi_w : i ∈ w.toList := by
        rw [htl, ← terminatePrefix_def, ← coe_terminateWalk w]; exact List.mem_append_left _ hw
      let sp := splitAtFirst i w.toList; have hsp := splitAtFirst_spec i w.toList hi_w
      have hnd := (terminateWalk w).2.1; rw [coe_terminateWalk, terminatePrefix_def] at hnd
      obtain ⟨a, b, hab⟩ := List.append_of_mem
        (by simpa [coe_terminateWalk, terminatePrefix_def] using hw)
      obtain ⟨ha, _⟩ := list_first_split_unique (fun hm ↦ (List.nodup_append.mp
          (hab ▸ hnd)).2.2 i hm i (List.mem_cons_self ..) rfl) hsp.2
        (show a ++ i :: (b ++ tl) = sp.1 ++ i :: sp.2 from by
          rw [← List.cons_append, ← List.append_assoc, ← hab, ← htl]; exact hsp.1)
      rw [hab, ha, ← List.singleton_append, ← List.append_assoc] at hnd
      exact ⟨hi_w, by simpa [toList_listToRawWalk] using (List.nodup_append.mp hnd).1,
        by simp [listToRawWalk]⟩)
  refine stoppingWeight_split_rule_le_and_lt hstoch hstar htot i .terminate terminateWalk
    hment_pos hstop_pos hreach (fun σ ↦ by
      rw [genBallotDist_terminate_toReal_of_sum_eq_one hstoch.1
        (sum_terminateBallotProb_eq_one_of_tsum_eq_one hstoch htot), terminateBallotProb_def])
    P (fun p₁ g₁ ↦ terminatePrefixAux p₁ g₁ = []) e (fun _ _ ↦ rfl) (fun _ h ↦ h.2)
    (fun p sg ↦ by
      change (terminateWalk (appendRawWalk p.1.1 sg.1 p.1.2 sg.2)).1.getLast? = some i ↔ _
      rw [coe_terminateWalk, appendRawWalk_toList, terminatePrefix_def, ← RawWalk.toList_def,
        terminatePrefixAux_append_of_nodup p.2.1 [] (by simp), List.append_nil]
      have hlast := toList_getLast?_eq_some p.2.2
      exact getLast?_append_eq_self_iff hlast fun hm ↦ mem_terminatePrefixAux_disjoint _ _ hm
        (List.mem_of_getLast? hlast))
    (fun _ _ ↦ by simp)
    (fun q₀ hnd hlast ↦ ⟨by simpa [toList_rawWalkOfBallot] using hnd, rawWalkOfBallot_last hlast⟩)
    (fun _ y₀ hy₀ ↦ by simp [hy₀])

lemma stoppingWeight_keepFirst_le_and_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) {i : C}
    (hment_pos : 0 < distMentionFreq (genBallotDist .keepFirst M) i)
    (hstop_pos : 0 < M (some i) none) (hreach : CanReachFromStar M i) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession .keepFirst M) i ∧
      (IsTwoSided M → HasCandidateCycleThrough M i →
        stoppingWeight M i < stoppingWeight (iterateSuccession .keepFirst M) i) := by
  let P : RawWalk C → Prop := fun p ↦
    (∀ t : Fin p.1, p.2 t.castSucc ≠ i) ∧ p.2 ⟨p.1, Nat.lt_succ_self p.1⟩ = i
  have hp_split : ∀ p : RawWalk C, P p → ∃ pl, p.toList = pl ++ [i] ∧ i ∉ pl := fun p hp ↦
    ⟨List.ofFn (fun t : Fin p.1 ↦ p.2 t.castSucc), by
      rw [RawWalk.toList_def, List.ofFn_succ']; simpa [Fin.last] using hp.2,
      fun hm ↦ by obtain ⟨t, ht⟩ := List.mem_ofFn.mp hm; exact hp.1 t ht⟩
  let e := splitRawWalkEquiv i keepFirstWalk P hp_split (fun p sg hp ↦ by
      rw [coe_keepFirstWalk, mem_keepFirstList_iff, appendRawWalk_toList, ← RawWalk.toList_def]
      exact List.mem_append_left _ (List.mem_of_getLast? (toList_getLast?_eq_some hp.2)))
    (fun w hw ↦ by
      have hi_w : i ∈ w.toList := (mem_keepFirstList_iff w.toList i).mp (by simpa using hw)
      let sp := splitAtFirst i w.toList; have hsp := splitAtFirst_spec i w.toList hi_w
      let qraw := listToRawWalk (sp.1 ++ [i]) (by simp)
      refine ⟨hi_w, fun t heq ↦ ?_, by simp [listToRawWalk]⟩
      have ht_lt : t.1 < sp.1.length := by
        have := t.isLt; dsimp [qraw, listToRawWalk] at this; simp at this; omega
      have hq : qraw.2 t.castSucc = sp.1[t.1]'ht_lt := List.getElem_append_left ht_lt
      exact hsp.2 ((congrArg (· ∈ sp.1) (hq.symm.trans heq)).mp (List.getElem_mem ht_lt)))
  refine stoppingWeight_split_rule_le_and_lt hstoch hstar htot i .keepFirst keepFirstWalk
    hment_pos hstop_pos hreach (fun σ ↦ by
      rw [genBallotDist_keepFirst_toReal_of_sum_eq_one hstoch.1
        (sum_keepFirstBallotProb_eq_one_of_tsum_eq_one hstoch htot), keepFirstBallotProb_def])
    P (fun p₁ g₁ ↦ keepFirstAux p₁ g₁ = []) e (fun _ _ ↦ rfl) (fun _ h ↦ h.2)
    (fun p sg ↦ by
      change (keepFirstWalk (appendRawWalk p.1.1 sg.1 p.1.2 sg.2)).1.getLast? = some i ↔ _
      rw [coe_keepFirstWalk, appendRawWalk_toList, keepFirstList_def, ← RawWalk.toList_def,
        keepFirstAux_append, List.append_nil]
      obtain ⟨pl, hpl, hpi⟩ := hp_split p.1 p.2
      have hlast_kf : (keepFirstAux [] p.1.toList).getLast? = some i := by
        rw [hpl, keepFirstAux_append, List.append_nil,
          show keepFirstAux _ [i] = [i] by simp [hpi],
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil i [])]; simp
      exact getLast?_append_eq_self_iff hlast_kf fun hm ↦ mem_keepFirstAux_disjoint _ _ hm
        (List.mem_of_getLast? (toList_getLast?_eq_some p.2.2)))
    (fun _ _ ↦ by simp)
    (fun q₀ hnd hlast ↦ ⟨fun t heq ↦ by
      have hp := List.length_pos_iff.mpr q₀.2.2
      have h1 : (rawWalkOfBallot q₀).1 + 1 = q₀.1.length := by rw [rawWalkOfBallot_fst]; omega
      have hlast' := rawWalkOfBallot_last hlast; rw [rawWalkOfBallot_snd] at heq hlast'
      have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨t.1, by omega⟩)
        (a₂ := ⟨(rawWalkOfBallot q₀).1, by omega⟩) (heq.trans hlast'.symm)
      have := congrArg Fin.val this; dsimp at this; omega, rawWalkOfBallot_last hlast⟩)
    (fun _ y₀ hy₀ ↦ by simp [hy₀])

end Papers.arxiv_2610_33035

end
