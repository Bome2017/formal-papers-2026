module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03351.SubstringComplexity

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Collage Systems and Size Bounds

This module formalizes collage systems and the minimum collage-system size `c(S)` from
Section 2.2 of Shibata and Fujie (`arXiv:2608.03351`), together with the three key properties
used in Section 4.1:

* Symmetry: `c(S^R) = c(S)`.
* Lower bound by substring complexity: `δ(S) ≤ c(S)`.
* Upper bound by LZ factorization size: `c(S) ≤ 5 * z(S)`.

## Main definitions

* `Papers.arxiv_2608_03351.CollageRule`: the four production-rule forms (terminal,
  concatenation, exponent, truncation).
* `Papers.arxiv_2608_03351.CollageSystem`: a valid nonempty collage system.
* `Papers.arxiv_2608_03351.collageSize`: minimum size `c(S)` of a collage system deriving `S`.

## Main results

* `Papers.arxiv_2608_03351.collageSize_reverse`: `c(S^R) = c(S)`.
* `Papers.arxiv_2608_03351.substringComplexity_le_collageSize`: `δ(S) ≤ c(S)`.
* `Papers.arxiv_2608_03351.collageSize_le_five_mul_lzSize`: `c(S) ≤ 5 * z(S)`.
* `Papers.arxiv_2608_03351.collageSize_map_injective`: invariance under injective renaming.
-/

public section

namespace Papers.arxiv_2608_03351

/-- Production rules of a collage system (Section 2.2 of `arXiv:2608.03351`):
1. `terminal c`: `X_i → c`,
2. `concat j k`: `X_i → X_j X_k` (`j, k < i`),
3. `exponent j r`: `X_i → (X_j)^r` (`j < i`, `r ≥ 2`),
4. `truncate j b e`: `X_i → X_j[b..e]` (`j < i`, `0 ≤ b ≤ e < |exp(X_j)|`). -/
inductive CollageRule (α : Type*) where
  | terminal (c : α) : CollageRule α
  | concat (j k : ℕ) : CollageRule α
  | exponent (j r : ℕ) : CollageRule α
  | truncate (j b e : ℕ) : CollageRule α

variable {α : Type*}

/-- Validity of a single collage rule given the previously evaluated expansions `prev`. -/
def CollageRule.Valid (prev : List (List α)) : CollageRule α → Prop
  | .terminal _ => True
  | .concat j k => j < prev.length ∧ k < prev.length
  | .exponent j r => j < prev.length ∧ 2 ≤ r
  | .truncate j b e => ∃ hj : j < prev.length, b ≤ e ∧ e < prev[j].length

/-- Evaluate a single collage rule against previously evaluated expansions `prev`. -/
def CollageRule.eval (prev : List (List α)) : CollageRule α → List α
  | .terminal c => [c]
  | .concat j k => prev.getD j [] ++ prev.getD k []
  | .exponent j r => (List.replicate r (prev.getD j [])).flatten
  | .truncate j b e => ((prev.getD j []).drop b).take (e + 1 - b)

/-- Sequential validity of a list of collage rules extending `prev`. -/
def ValidCollageRules : List (List α) → List (CollageRule α) → Prop
  | _, [] => True
  | prev, r :: rs => r.Valid prev ∧ ValidCollageRules (prev ++ [r.eval prev]) rs

/-- Sequential evaluation of a list of collage rules extending `prev`. -/
def evalCollageRules : List (List α) → List (CollageRule α) → List (List α)
  | prev, [] => prev
  | prev, r :: rs => evalCollageRules (prev ++ [r.eval prev]) rs

theorem length_evalCollageRules (prev : List (List α)) (rs : List (CollageRule α)) :
    (evalCollageRules prev rs).length = prev.length + rs.length := by
  induction rs generalizing prev with
  | nil => simp [evalCollageRules]
  | cons r rs ih =>
    simp only [evalCollageRules, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem validCollageRules_append {prev : List (List α)} {rs₁ rs₂ : List (CollageRule α)}
    (h₁ : ValidCollageRules prev rs₁)
    (h₂ : ValidCollageRules (evalCollageRules prev rs₁) rs₂) :
    ValidCollageRules prev (rs₁ ++ rs₂) := by
  induction rs₁ generalizing prev with
  | nil => simpa [evalCollageRules] using h₂
  | cons r rs₁ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem evalCollageRules_append (prev : List (List α)) (rs₁ rs₂ : List (CollageRule α)) :
    evalCollageRules prev (rs₁ ++ rs₂) = evalCollageRules (evalCollageRules prev rs₁) rs₂ := by
  induction rs₁ generalizing prev with
  | nil => rfl
  | cons r rs₁ ih => exact ih (prev ++ [r.eval prev])

private theorem evalCollageRules_getElem_prefix (L : List (List α)) (rs : List (CollageRule α))
    (t : ℕ) (ht : t < L.length) :
    (evalCollageRules L rs)[t]'(by rw [length_evalCollageRules]; omega) = L[t]'ht := by
  induction rs generalizing L with
  | nil => rfl
  | cons r rs ih =>
    simp only [evalCollageRules]
    rw [ih (L ++ [r.eval L]) (by simp; omega), List.getElem_append_left ht]

/-- A collage system (Section 2.2 of `arXiv:2608.03351`): a nonempty valid sequence of
production rules. -/
@[ext]
structure CollageSystem (α : Type*) where
  /-- The sequence of production rules `X_1, ..., X_m`. -/
  rules : List (CollageRule α)
  /-- A collage system has at least one nonterminal. -/
  nonempty : rules ≠ []
  /-- Every rule refers only to strictly earlier nonterminals with valid parameters. -/
  valid : ValidCollageRules [] rules

/-- The size `m` of a collage system is its number of nonterminals. -/
def CollageSystem.size (G : CollageSystem α) : ℕ := G.rules.length

/-- The string derived by a collage system is the expansion of its last nonterminal `exp(X_m)`. -/
def CollageSystem.output (G : CollageSystem α) : List α :=
  (evalCollageRules [] G.rules).getLastD []

private theorem getLastD_eq_getLast_of_ne_nil {l : List (List α)} (hl : l ≠ []) :
    l.getLastD [] = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [List.getLastD_cons, List.getLast_eq_getLastD]

private theorem getLastD_append_singleton (l : List (List α)) (a : List α) :
    (l ++ [a]).getLastD [] = a := by
  rw [getLastD_eq_getLast_of_ne_nil (by simp), List.getLast_append_singleton]

/-- Every valid collage rule evaluated on nonempty previous expansions produces a nonempty
string. -/
private theorem eval_ne_nil_of_valid {prev : List (List α)} {r : CollageRule α}
    (hprev : ∀ w ∈ prev, w ≠ []) (hr : r.Valid prev) : r.eval prev ≠ [] := by
  cases r with
  | terminal c => simp [CollageRule.eval]
  | concat j k =>
    obtain ⟨hj, _⟩ := hr
    have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hne : prev[j] ≠ [] := hprev _ (List.getElem_mem hj)
    rw [CollageRule.eval, h1]
    exact List.append_ne_nil_of_left_ne_nil hne _
  | exponent j r =>
    obtain ⟨hj, hr2⟩ := hr
    have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hne : prev[j] ≠ [] := hprev _ (List.getElem_mem hj)
    rw [CollageRule.eval, h1]
    cases r with
    | zero => omega
    | succ r => simp [List.replicate_succ, hne]
  | truncate j b e =>
    obtain ⟨hj, hbe, he⟩ := hr
    have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
    rw [CollageRule.eval, h1]
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega

/-- Every nonempty string `S` is derived by some collage system (of size at most `2 * |S|`). -/
theorem exists_collageSystem_output {S : List α} (hS : S ≠ []) :
    ∃ G : CollageSystem α, G.output = S := by
  have hbuild : ∀ (L : List α), L ≠ [] →
      ∃ rs : List (CollageRule α), rs ≠ [] ∧ ValidCollageRules [] rs ∧
        (evalCollageRules [] rs).getLastD [] = L := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro h; exact absurd rfl h
    | append_singleton L c ih =>
      intro _
      rcases eq_or_ne L [] with rfl | hL
      · refine ⟨[.terminal c], by simp, ⟨trivial, trivial⟩, ?_⟩
        simp [evalCollageRules, CollageRule.eval]
      · obtain ⟨rs, hrs_ne, hrs_val, hrs_out⟩ := ih hL
        set prev := evalCollageRules [] rs
        have hprev_pos : 0 < prev.length := by
          rw [length_evalCollageRules, List.length_nil, Nat.zero_add]
          exact List.length_pos_of_ne_nil hrs_ne
        set ext : List (CollageRule α) := [.terminal c, .concat (prev.length - 1) prev.length]
        have hext_val : ValidCollageRules prev ext := by
          refine ⟨trivial, ⟨?_, ?_⟩, trivial⟩
          · simp; omega
          · simp
        refine ⟨rs ++ ext, by simp [ext], validCollageRules_append hrs_val hext_val, ?_⟩
        rw [evalCollageRules_append]
        simp only [ext, evalCollageRules, CollageRule.eval, getLastD_append_singleton]
        have hlast_eq : (prev ++ [[c]]).getD (prev.length - 1) [] = prev.getLastD [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, List.getElem_append_left (by omega),
            getLastD_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos hprev_pos),
            List.getLast_eq_getElem]
        have hc_eq : (prev ++ [[c]]).getD prev.length [] = [c] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
            Option.getD_some, List.getElem_append_right le_rfl]
          simp
        rw [hlast_eq, hc_eq, hrs_out]
  obtain ⟨rs, hne, hval, hout⟩ := hbuild S hS
  exact ⟨⟨rs, hne, hval⟩, hout⟩

/-- The minimum size `c(S)` of a collage system deriving `S` (`0` for the empty string). -/
noncomputable def collageSize (S : List α) : ℕ := by
  classical
  exact if h : S ≠ [] then
    Nat.find (⟨(exists_collageSystem_output h).choose.size,
      (exists_collageSystem_output h).choose, rfl,
      (exists_collageSystem_output h).choose_spec⟩ :
      ∃ m, ∃ G : CollageSystem α, G.size = m ∧ G.output = S)
  else 0

@[simp] theorem collageSize_nil : collageSize ([] : List α) = 0 := by
  unfold collageSize
  simp

theorem collageSize_le_of_output {S : List α} (G : CollageSystem α) (hG : G.output = S) :
    collageSize S ≤ G.size := by
  classical
  have hne_eval : evalCollageRules [] G.rules ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    rw [length_evalCollageRules, List.length_nil, Nat.zero_add] at hlen
    exact G.nonempty (List.eq_nil_of_length_eq_zero hlen)
  have hS : S ≠ [] := by
    rw [← hG, CollageSystem.output, getLastD_eq_getLast_of_ne_nil hne_eval]
    have hall : ∀ (prev : List (List α)) (rs : List (CollageRule α)),
        (∀ w ∈ prev, w ≠ []) → ValidCollageRules prev rs →
        ∀ w ∈ evalCollageRules prev rs, w ≠ [] := by
      intro prev rs
      induction rs generalizing prev with
      | nil => intro hp _ w hw; exact hp w hw
      | cons r rs ih =>
        intro hp ⟨hr, hrest⟩ w hw
        refine ih (prev ++ [r.eval prev]) ?_ hrest w hw
        intro u hu
        rcases List.mem_append.mp hu with hu' | hu'
        · exact hp u hu'
        · rw [List.mem_singleton] at hu'
          exact hu' ▸ eval_ne_nil_of_valid hp hr
    exact hall [] G.rules (by simp) G.valid _ (List.getLast_mem hne_eval)
  unfold collageSize
  split_ifs
  exact Nat.find_min' _ ⟨G, rfl, hG⟩

theorem exists_collageSystem_of_ne_nil {S : List α} (hS : S ≠ []) :
    ∃ G : CollageSystem α, G.size = collageSize S ∧ G.output = S := by
  classical
  unfold collageSize
  split_ifs
  exact Nat.find_spec (p := fun m => ∃ G : CollageSystem α, G.size = m ∧ G.output = S) _

theorem collageSize_pos {S : List α} (hS : S ≠ []) : 0 < collageSize S := by
  obtain ⟨G, hsz, _⟩ := exists_collageSystem_of_ne_nil hS
  rw [← hsz, CollageSystem.size]
  exact List.length_pos_of_ne_nil G.nonempty

/-! ## Symmetry of Collage Systems: `c(S^R) = c(S)` -/

private theorem reverse_take_drop {u : List α} {b e : ℕ} (hbe : b ≤ e) (he : e < u.length) :
    ((u.drop b).take (e + 1 - b)).reverse =
      (u.reverse.drop (u.length - 1 - e)).take (e + 1 - b) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    simp only [List.length_reverse, List.length_take, List.length_drop] at hi
    rw [List.getElem_reverse, List.getElem_take, List.getElem_drop,
      List.getElem_take, List.getElem_drop, List.getElem_reverse]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega

private theorem reverse_flatten_replicate (r : ℕ) (u : List α) :
    (List.replicate r u).flatten.reverse = (List.replicate r u.reverse).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
      List.replicate_succ', List.flatten_append, List.flatten_singleton]

private theorem exists_reverse_collageRules :
    ∀ (prev : List (List α)) (rs : List (CollageRule α)),
      ValidCollageRules prev rs →
      ∃ rs' : List (CollageRule α),
        rs'.length = rs.length ∧
        ValidCollageRules (prev.map List.reverse) rs' ∧
        evalCollageRules (prev.map List.reverse) rs' = (evalCollageRules prev rs).map List.reverse
  | _, [], _ => ⟨[], rfl, trivial, rfl⟩
  | prev, r :: rs, ⟨hr, hrest⟩ => by
    let r' : CollageRule α := match r with
      | .terminal c => .terminal c
      | .concat j k => .concat k j
      | .exponent j m => .exponent j m
      | .truncate j b e => .truncate j ((prev.getD j []).length - 1 - e)
          ((prev.getD j []).length - 1 - b)
    have hr'_val : r'.Valid (prev.map List.reverse) := by
      cases r with
      | terminal c => trivial
      | concat j k => exact ⟨by simpa using hr.2, by simpa using hr.1⟩
      | exponent j m => exact ⟨by simpa using hr.1, hr.2⟩
      | truncate j b e =>
        obtain ⟨hj, hbe, he⟩ := hr
        have hj' : j < (prev.map List.reverse).length := by simpa using hj
        have hget : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
        refine ⟨hj', ?_, ?_⟩
        · rw [hget]; omega
        · simp only [List.getElem_map, List.length_reverse, hget]; omega
    have hr'_eval : r'.eval (prev.map List.reverse) = (r.eval prev).reverse := by
      cases r with
      | terminal c => simp [r', CollageRule.eval]
      | concat j k =>
        obtain ⟨hj, hk⟩ := hr
        have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
        have h2 : prev.getD k [] = prev[k] := by simp [List.getD_eq_getElem?_getD, hk]
        have h1' : (prev.map List.reverse).getD j [] = prev[j].reverse := by
          simp [List.getD_eq_getElem?_getD, hj]
        have h2' : (prev.map List.reverse).getD k [] = prev[k].reverse := by
          simp [List.getD_eq_getElem?_getD, hk]
        simp only [r', CollageRule.eval]
        rw [h1, h2, h1', h2', List.reverse_append]
      | exponent j m =>
        obtain ⟨hj, _⟩ := hr
        have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
        have h1' : (prev.map List.reverse).getD j [] = prev[j].reverse := by
          simp [List.getD_eq_getElem?_getD, hj]
        simp only [r', CollageRule.eval]
        rw [h1, h1', reverse_flatten_replicate]
      | truncate j b e =>
        obtain ⟨hj, hbe, he⟩ := hr
        have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
        have h1' : (prev.map List.reverse).getD j [] = prev[j].reverse := by
          simp [List.getD_eq_getElem?_getD, hj]
        simp only [r', CollageRule.eval, h1, h1']
        have hlen_eq : prev[j].length - 1 - b + 1 - (prev[j].length - 1 - e) = e + 1 - b := by
          omega
        rw [hlen_eq, reverse_take_drop hbe he]
    obtain ⟨rs', hlen', hval', heval'⟩ :=
      exists_reverse_collageRules (prev ++ [r.eval prev]) rs hrest
    refine ⟨r' :: rs', by simp [hlen'], ⟨hr'_val, ?_⟩, ?_⟩
    · rw [hr'_eval, ← List.map_singleton, ← List.map_append]; exact hval'
    · rw [evalCollageRules, hr'_eval, ← List.map_singleton, ← List.map_append]
      exact heval'

/-- Symmetry of collage systems: `c(S^R) = c(S)` (Section 2.2 of `arXiv:2608.03351`). -/
theorem collageSize_reverse (S : List α) : collageSize S.reverse = collageSize S := by
  have hle : ∀ T : List α, collageSize T.reverse ≤ collageSize T := by
    intro T
    rcases eq_or_ne T [] with rfl | hT
    · simp
    · obtain ⟨G, hsz, hout⟩ := exists_collageSystem_of_ne_nil hT
      obtain ⟨rs', hlen', hval', heval'⟩ := exists_reverse_collageRules [] G.rules G.valid
      have hne' : rs' ≠ [] := by
        intro h0; rw [h0] at hlen'; exact G.nonempty (List.eq_nil_of_length_eq_zero hlen'.symm)
      let G' : CollageSystem α := ⟨rs', hne', by simpa using hval'⟩
      have hout' : G'.output = T.reverse := by
        rw [← hout]
        simp only [CollageSystem.output, G']
        have hmap : evalCollageRules [] rs' = (evalCollageRules [] G.rules).map List.reverse := by
          simpa using heval'
        have hne_eval : evalCollageRules [] G.rules ≠ [] := by
          intro h0; have hlen := congrArg List.length h0
          rw [length_evalCollageRules, List.length_nil, Nat.zero_add] at hlen
          exact G.nonempty (List.eq_nil_of_length_eq_zero hlen)
        rw [hmap, getLastD_eq_getLast_of_ne_nil (by simpa using hne_eval),
          getLastD_eq_getLast_of_ne_nil hne_eval, List.getLast_map]
      calc
        collageSize T.reverse ≤ G'.size := collageSize_le_of_output G' hout'
        _ = G.size := hlen'
        _ = collageSize T := hsz
  exact le_antisymm (hle S) (by simpa using hle S.reverse)

/-- Invariance of `collageSize` under injective character renaming. -/
theorem collageSize_map_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    (S : List α) : collageSize (S.map f) = collageSize S := by
  -- Forward: map rules along `f`.
  let mapRule : CollageRule α → CollageRule β
    | .terminal c => .terminal (f c)
    | .concat j k => .concat j k
    | .exponent j r => .exponent j r
    | .truncate j b e => .truncate j b e
  have hmap_rules : ∀ (prev : List (List α)) (rs : List (CollageRule α)),
      ValidCollageRules prev rs →
      ValidCollageRules (prev.map (List.map f)) (rs.map mapRule) ∧
        evalCollageRules (prev.map (List.map f)) (rs.map mapRule) =
          (evalCollageRules prev rs).map (List.map f) := by
    intro prev rs
    induction rs generalizing prev with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons r rs ih =>
      intro ⟨hr, hrest⟩
      have hval : (mapRule r).Valid (prev.map (List.map f)) := by
        cases r with
        | terminal _ => trivial
        | concat _ _ => exact ⟨by simpa using hr.1, by simpa using hr.2⟩
        | exponent _ _ => exact ⟨by simpa using hr.1, hr.2⟩
        | truncate j b e =>
          obtain ⟨hj, hbe, he⟩ := hr
          exact ⟨by simpa using hj, hbe, by simpa using he⟩
      have heval : (mapRule r).eval (prev.map (List.map f)) = (r.eval prev).map f := by
        cases r with
        | terminal c => simp [mapRule, CollageRule.eval]
        | concat j k =>
          obtain ⟨hj, hk⟩ := hr
          simp [mapRule, CollageRule.eval, List.getD_eq_getElem?_getD, hj, hk]
        | exponent j m =>
          obtain ⟨hj, _⟩ := hr
          simp [mapRule, CollageRule.eval, List.getD_eq_getElem?_getD, hj, List.map_flatten,
            List.map_replicate]
        | truncate j b e =>
          obtain ⟨hj, _, _⟩ := hr
          simp [mapRule, CollageRule.eval, List.getD_eq_getElem?_getD, hj, List.map_take,
            List.map_drop]
      obtain ⟨hrest_v, hrest_e⟩ := ih (prev ++ [r.eval prev]) hrest
      refine ⟨⟨hval, ?_⟩, ?_⟩
      · rw [heval, ← List.map_singleton, ← List.map_append]; exact hrest_v
      · rw [List.map_cons, evalCollageRules, heval, ← List.map_singleton, ← List.map_append]
        exact hrest_e
  have hle1 : collageSize (S.map f) ≤ collageSize S := by
    rcases eq_or_ne S [] with rfl | hS
    · simp
    · obtain ⟨G, hsz, hout⟩ := exists_collageSystem_of_ne_nil hS
      obtain ⟨hval, heval⟩ := hmap_rules [] G.rules G.valid
      let G' : CollageSystem β :=
        ⟨G.rules.map mapRule, by simpa using G.nonempty, by simpa using hval⟩
      have hout' : G'.output = S.map f := by
        rw [← hout]
        simp only [CollageSystem.output, G']
        have hm : evalCollageRules [] (G.rules.map mapRule) =
            (evalCollageRules [] G.rules).map (List.map f) := by simpa using heval
        have hne_eval : evalCollageRules [] G.rules ≠ [] := by
          intro h0; have hlen := congrArg List.length h0
          rw [length_evalCollageRules, List.length_nil, Nat.zero_add] at hlen
          exact G.nonempty (List.eq_nil_of_length_eq_zero hlen)
        rw [hm, getLastD_eq_getLast_of_ne_nil (by simpa using hne_eval),
          getLastD_eq_getLast_of_ne_nil hne_eval, List.getLast_map]
      calc
        collageSize (S.map f) ≤ G'.size := collageSize_le_of_output G' hout'
        _ = G.size := by simp [CollageSystem.size, G']
        _ = collageSize S := hsz
  -- Reverse: replace any terminal `c` not in range `f` with a dummy element from `S`.
  have hle2 : collageSize S ≤ collageSize (S.map f) := by
    classical
    rcases eq_or_ne S [] with rfl | hS
    · simp
    · obtain ⟨a₀, _⟩ := List.exists_mem_of_ne_nil S hS
      let g : β → α := fun b => if h : ∃ a, f a = b then h.choose else a₀
      have hgf : ∀ a, g (f a) = a := fun a => by
        have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
        simp only [g, hex, ↓reduceDIte]
        exact hf hex.choose_spec
      let unmapRule : CollageRule β → CollageRule α
        | .terminal c => .terminal (g c)
        | .concat j k => .concat j k
        | .exponent j r => .exponent j r
        | .truncate j b e => .truncate j b e
      have hunmap : ∀ (prev : List (List β)) (rs : List (CollageRule β)),
          ValidCollageRules prev rs →
          ValidCollageRules (prev.map (List.map g)) (rs.map unmapRule) ∧
            evalCollageRules (prev.map (List.map g)) (rs.map unmapRule) =
              (evalCollageRules prev rs).map (List.map g) := by
        intro prev rs
        induction rs generalizing prev with
        | nil => intro _; exact ⟨trivial, rfl⟩
        | cons r rs ih =>
          intro ⟨hr, hrest⟩
          have hval : (unmapRule r).Valid (prev.map (List.map g)) := by
            cases r with
            | terminal _ => trivial
            | concat _ _ => exact ⟨by simpa using hr.1, by simpa using hr.2⟩
            | exponent _ _ => exact ⟨by simpa using hr.1, hr.2⟩
            | truncate j b e =>
              obtain ⟨hj, hbe, he⟩ := hr
              exact ⟨by simpa using hj, hbe, by simpa using he⟩
          have heval : (unmapRule r).eval (prev.map (List.map g)) = (r.eval prev).map g := by
            cases r with
            | terminal c => simp [unmapRule, CollageRule.eval]
            | concat j k =>
              obtain ⟨hj, hk⟩ := hr
              simp [unmapRule, CollageRule.eval, List.getD_eq_getElem?_getD, hj, hk]
            | exponent j m =>
              obtain ⟨hj, _⟩ := hr
              simp [unmapRule, CollageRule.eval, List.getD_eq_getElem?_getD, hj, List.map_flatten,
                List.map_replicate]
            | truncate j b e =>
              obtain ⟨hj, _, _⟩ := hr
              simp [unmapRule, CollageRule.eval, List.getD_eq_getElem?_getD, hj, List.map_take,
                List.map_drop]
          obtain ⟨hrest_v, hrest_e⟩ := ih (prev ++ [r.eval prev]) hrest
          refine ⟨⟨hval, ?_⟩, ?_⟩
          · rw [heval, ← List.map_singleton, ← List.map_append]; exact hrest_v
          · rw [List.map_cons, evalCollageRules, heval, ← List.map_singleton, ← List.map_append]
            exact hrest_e
      have hSmap_ne : S.map f ≠ [] := by simpa using hS
      obtain ⟨G, hsz, hout⟩ := exists_collageSystem_of_ne_nil hSmap_ne
      obtain ⟨hval, heval⟩ := hunmap [] G.rules G.valid
      let G' : CollageSystem α :=
        ⟨G.rules.map unmapRule, by simpa using G.nonempty, by simpa using hval⟩
      have hout' : G'.output = S := by
        have hm : evalCollageRules [] (G.rules.map unmapRule) =
            (evalCollageRules [] G.rules).map (List.map g) := by simpa using heval
        have hne_eval : evalCollageRules [] G.rules ≠ [] := by
          intro h0; have hlen := congrArg List.length h0
          rw [length_evalCollageRules, List.length_nil, Nat.zero_add] at hlen
          exact G.nonempty (List.eq_nil_of_length_eq_zero hlen)
        have h1 : G'.output = G.output.map g := by
          simp only [CollageSystem.output, G']
          rw [hm, getLastD_eq_getLast_of_ne_nil (by simpa using hne_eval),
            getLastD_eq_getLast_of_ne_nil hne_eval, List.getLast_map]
        rw [h1, hout, List.map_map]
        simp [Function.comp_def, hgf]
      calc
        collageSize S ≤ G'.size := collageSize_le_of_output G' hout'
        _ = G.size := by simp [CollageSystem.size, G']
        _ = collageSize (S.map f) := hsz
  exact le_antisymm hle1 hle2

/-! ## Lower Bound: `δ(S) ≤ c(S)` -/

/-- Periodicity of `u^r`: accessing character `i` depends only on `i % u.length`. -/
private theorem getElem_flatten_replicate {u : List α} (hu : 0 < u.length) (r : ℕ)
    {i : ℕ} (hi : i < (List.replicate r u).flatten.length) :
    (List.replicate r u).flatten[i]'hi = u[i % u.length]'(Nat.mod_lt i hu) := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    have hcons : (List.replicate (r + 1) u).flatten = u ++ (List.replicate r u).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    simp only [hcons] at hi ⊢
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]
      congr 1
      exact (Nat.mod_eq_of_lt hiu).symm
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - u.length < (List.replicate r u).flatten.length := by
        rw [List.length_append] at hi; omega
      rw [ih hi']
      congr 1
      have : i = (i - u.length) + u.length := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mod_right]

/-- An exponent rule `u^r` adds at most `k - 1` new length-`k` substrings beyond those of `u`. -/
private theorem card_sdiff_substrings_exponent [DecidableEq α] {u : List α} (hu : u ≠ [])
    (r k : ℕ) (hk : 1 ≤ k) :
    (substringsOfLength (List.replicate r u).flatten k \ substringsOfLength u k).card ≤ k - 1 := by
  set U := (List.replicate r u).flatten
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  by_cases hle : k ≤ U.length
  · set idxSet := (Finset.Ico (u.length + 1 - k) u.length).filter (fun s => s + k ≤ U.length)
    set newSet := idxSet.image (fun s => (U.drop s).take k)
    have hsub : substringsOfLength U k \ substringsOfLength u k ⊆ newSet := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      rcases hw with ⟨hwU, hwu⟩
      rw [substringsOfLength_eq_image hk hle, Finset.mem_image] at hwU
      obtain ⟨p, hp, rfl⟩ := hwU
      rw [Finset.mem_range] at hp
      set s := p % u.length
      have hs_lt : s < u.length := Nat.mod_lt p hu_pos
      have hs_le_p : s ≤ p := Nat.mod_le p u.length
      have hshift : (U.drop p).take k = (U.drop s).take k := by
        apply List.ext_getElem (by simp; omega)
        intro j hj _
        simp only [List.length_take, List.length_drop] at hj
        simp only [List.getElem_take, List.getElem_drop]
        rw [getElem_flatten_replicate hu_pos r, getElem_flatten_replicate hu_pos r]
        congr 1
        simp [s, Nat.add_mod]
      have hs_ge : u.length + 1 - k ≤ s := by
        by_contra hlt
        have hsk : s + k ≤ u.length := by omega
        have heq_u : (U.drop s).take k = (u.drop s).take k := by
          apply List.ext_getElem (by simp; omega)
          intro j hj _
          simp only [List.length_take, List.length_drop] at hj
          simp only [List.getElem_take, List.getElem_drop]
          rw [getElem_flatten_replicate hu_pos r]
          congr 1
          exact Nat.mod_eq_of_lt (by omega)
        have hmem_u : (U.drop p).take k ∈ substringsOfLength u k := by
          rw [hshift, heq_u, mem_substringsOfLength_iff hk]
          exact ⟨by rw [List.length_take, List.length_drop]; omega,
            (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
        exact hwu hmem_u
      rw [hshift]
      refine Finset.mem_image.mpr ⟨s, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hs_ge, hs_lt⟩, by omega⟩
    calc
      (substringsOfLength U k \ substringsOfLength u k).card
        ≤ newSet.card := Finset.card_le_card hsub
      _ ≤ idxSet.card := Finset.card_image_le
      _ ≤ (Finset.Ico (u.length + 1 - k) u.length).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = u.length - (u.length + 1 - k) := Nat.card_Ico _ _
      _ ≤ k - 1 := by omega
  · rw [substringsOfLength_eq_empty_of_gt (by omega)]
    simp

/-- Every collage system deriving `S` has at least `d_k(S) / k` nonterminals. -/
theorem distinctSubstringsCount_le_mul_collageSize (S : List α) (k : ℕ) :
    distinctSubstringsCount S k ≤ k * collageSize S := by
  classical
  by_cases hS : S = []
  · subst hS
    by_cases hk : k = 0
    · subst hk; simp [distinctSubstringsCount_zero]
    · rw [distinctSubstringsCount_of_gt (by simp; omega)]; exact Nat.zero_le _
  by_cases hk : 1 ≤ k
  · obtain ⟨G, hsz, hout⟩ := exists_collageSystem_of_ne_nil hS
    rw [← hsz, CollageSystem.size, distinctSubstringsCount_eq_card]
    let unionSubs (L : List (List α)) : Finset (List α) :=
      L.foldr (fun w acc => substringsOfLength w k ∪ acc) ∅
    have hmem_union : ∀ (L : List (List α)) (w : List α), w ∈ L →
        substringsOfLength w k ⊆ unionSubs L := by
      intro L
      induction L with
      | nil => intro _ h; simp at h
      | cons a L ih =>
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Finset.subset_union_left
        · exact (ih w hw').trans Finset.subset_union_right
    have hunion_append : ∀ (L : List (List α)) (w : List α),
        unionSubs (L ++ [w]) = unionSubs L ∪ substringsOfLength w k := by
      intro L w
      induction L with
      | nil => simp [unionSubs]
      | cons a L ih =>
        simp only [List.cons_append, unionSubs, List.foldr_cons] at ih ⊢
        rw [ih, Finset.union_assoc]
    have hstep : ∀ (prev : List (List α)) (rs : List (CollageRule α)),
        (∀ w ∈ prev, w ≠ []) → ValidCollageRules prev rs →
        (unionSubs (evalCollageRules prev rs)).card ≤ (unionSubs prev).card + k * rs.length := by
      intro prev rs
      induction rs generalizing prev with
      | nil => intro _ _; simp [evalCollageRules]
      | cons r rs ih =>
        intro hne ⟨hr, hrest⟩
        have hne' : ∀ w ∈ prev ++ [r.eval prev], w ≠ [] := by
          intro w hw
          rcases List.mem_append.mp hw with hw' | hw'
          · exact hne w hw'
          · rw [List.mem_singleton] at hw'
            exact hw' ▸ eval_ne_nil_of_valid hne hr
        have hih := ih (prev ++ [r.eval prev]) hne' hrest
        have hadd : (unionSubs (prev ++ [r.eval prev])).card ≤ (unionSubs prev).card + k := by
          rw [hunion_append]
          have hsdiff : (unionSubs prev ∪ substringsOfLength (r.eval prev) k).card ≤
              (unionSubs prev).card +
                (substringsOfLength (r.eval prev) k \ unionSubs prev).card := by
            rw [← Finset.union_sdiff_self_eq_union]
            exact Finset.card_union_le _ _
          refine hsdiff.trans (Nat.add_le_add_left ?_ _)
          cases r with
          | terminal c =>
            calc
              (substringsOfLength [c] k \ unionSubs prev).card
                ≤ (substringsOfLength [c] k).card := Finset.card_le_card Finset.sdiff_subset
              _ ≤ 1 := by
                by_cases hk1 : k ≤ 1
                · rw [substringsOfLength_eq_image hk (by simpa using hk1)]
                  calc _ ≤ (Finset.range ([c].length + 1 - k)).card := Finset.card_image_le
                    _ ≤ 1 := by simp; omega
                · rw [substringsOfLength_eq_empty_of_gt (by simp; omega)]
                  simp
              _ ≤ k := hk
          | concat j m =>
            obtain ⟨hj, hm⟩ := hr
            have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
            have h2 : prev.getD m [] = prev[m] := by simp [List.getD_eq_getElem?_getD, hm]
            have hsub_j : substringsOfLength prev[j] k ⊆ unionSubs prev :=
              hmem_union prev _ (List.getElem_mem hj)
            have hsub_m : substringsOfLength prev[m] k ⊆ unionSubs prev :=
              hmem_union prev _ (List.getElem_mem hm)
            simp only [CollageRule.eval, h1, h2]
            set U := prev[j]
            set V := prev[m]
            by_cases hle : k ≤ (U ++ V).length
            · set crossIdx := (Finset.Ico (U.length + 1 - k) U.length).filter
                (fun i => i + k ≤ (U ++ V).length)
              set crossSet := crossIdx.image (fun i => ((U ++ V).drop i).take k)
              have hsub_c : substringsOfLength (U ++ V) k \ unionSubs prev ⊆ crossSet := by
                intro w hw
                rw [Finset.mem_sdiff] at hw
                rcases hw with ⟨hwUV, hnot⟩
                rw [substringsOfLength_eq_image hk hle, Finset.mem_image] at hwUV
                obtain ⟨i, hi, rfl⟩ := hwUV
                rw [Finset.mem_range] at hi
                by_cases hiU : i + k ≤ U.length
                · exfalso; apply hnot; apply hsub_j
                  rw [mem_substringsOfLength_iff hk]
                  have heq : ((U ++ V).drop i).take k = (U.drop i).take k := by
                    rw [List.drop_append_of_le_length (by omega),
                      List.take_append_of_le_length (by simp; omega)]
                  rw [heq]
                  exact ⟨by rw [List.length_take, List.length_drop]; omega,
                    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
                · by_cases hiV : U.length ≤ i
                  · exfalso; apply hnot; apply hsub_m
                    rw [mem_substringsOfLength_iff hk]
                    have heq : ((U ++ V).drop i).take k = (V.drop (i - U.length)).take k := by
                      rw [List.drop_append, List.drop_eq_nil_of_le hiV, List.nil_append]
                    rw [heq]
                    simp only [List.length_append] at hi
                    exact ⟨by rw [List.length_take, List.length_drop]; omega,
                      (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
                  · refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
                    rw [Finset.mem_filter, Finset.mem_Ico]
                    exact ⟨⟨by omega, by omega⟩, by omega⟩
              calc
                (substringsOfLength (U ++ V) k \ unionSubs prev).card
                  ≤ crossSet.card := Finset.card_le_card hsub_c
                _ ≤ crossIdx.card := Finset.card_image_le
                _ ≤ (Finset.Ico (U.length + 1 - k) U.length).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
                _ = U.length - (U.length + 1 - k) := Nat.card_Ico _ _
                _ ≤ k := by omega
            · rw [substringsOfLength_eq_empty_of_gt (by omega)]
              simp
          | exponent j m =>
            obtain ⟨hj, _⟩ := hr
            have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
            have hsub_j : substringsOfLength prev[j] k ⊆ unionSubs prev :=
              hmem_union prev _ (List.getElem_mem hj)
            simp only [CollageRule.eval, h1]
            calc
              (substringsOfLength (List.replicate m prev[j]).flatten k \ unionSubs prev).card
                ≤ (substringsOfLength (List.replicate m prev[j]).flatten k \
                    substringsOfLength prev[j] k).card :=
                  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub_j)
              _ ≤ k - 1 := card_sdiff_substrings_exponent (hne _ (List.getElem_mem hj)) m k hk
              _ ≤ k := Nat.sub_le _ _
          | truncate j b e =>
            obtain ⟨hj, _, _⟩ := hr
            have h1 : prev.getD j [] = prev[j] := by simp [List.getD_eq_getElem?_getD, hj]
            have hsub_j : substringsOfLength prev[j] k ⊆ unionSubs prev :=
              hmem_union prev _ (List.getElem_mem hj)
            have hinf : ((prev[j].drop b).take (e + 1 - b)) <:+: prev[j] :=
              (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
            have hsub_t : substringsOfLength ((prev[j].drop b).take (e + 1 - b)) k ⊆
                unionSubs prev := by
              intro w hw
              apply hsub_j
              rw [mem_substringsOfLength_iff hk] at hw ⊢
              exact ⟨hw.1, hw.2.trans hinf⟩
            simp only [CollageRule.eval, h1]
            have hemp : substringsOfLength ((prev[j].drop b).take (e + 1 - b)) k \
                unionSubs prev = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub_t
            simp [hemp]
        rw [evalCollageRules, List.length_cons, Nat.mul_succ]
        omega
    have hbound := hstep [] G.rules (by simp) G.valid
    simp only [unionSubs, List.foldr_nil, Finset.card_empty, Nat.zero_add] at hbound
    have hne_eval : evalCollageRules [] G.rules ≠ [] := by
      intro h0; have hlen := congrArg List.length h0
      rw [length_evalCollageRules, List.length_nil, Nat.zero_add] at hlen
      exact G.nonempty (List.eq_nil_of_length_eq_zero hlen)
    have hmemS : S ∈ evalCollageRules [] G.rules := by
      rw [← hout, CollageSystem.output, getLastD_eq_getLast_of_ne_nil hne_eval]
      exact List.getLast_mem hne_eval
    exact (Finset.card_le_card (hmem_union _ S hmemS)).trans hbound
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [distinctSubstringsCount_zero]

/-- Fundamental lower bound: `δ(S) ≤ c(S)` for every string `S`. -/
theorem substringComplexity_le_collageSize (S : List α) :
    substringComplexity S ≤ (collageSize S : ℝ) := by
  refine substringComplexity_le (Nat.cast_nonneg _) fun k hk _ => ?_
  have hkpos : (0 : ℝ) < k := by positivity
  rw [div_le_iff₀ hkpos, mul_comm]
  exact_mod_cast distinctSubstringsCount_le_mul_collageSize S k

/-! ## Upper Bound: `c(S) ≤ 5 * z(S)` -/

/-- An overlapping copy phrase `u` starting at `s < h.length` has period `p = h.length - s`:
every character `u[i]` equals `h[s + i % p]`. -/
private theorem getElem_of_prefix_drop_append {h u : List α} {s : ℕ} (hs : s < h.length)
    (hpre : u <+: (h ++ u).drop s) :
    ∀ i (hi : i < u.length), u[i]'hi = h[s + i % (h.length - s)]'(by
      have := Nat.mod_lt i (show 0 < h.length - s by omega); omega) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hp : 0 < h.length - s := by omega
    have hget : u[i]'hi = (h ++ u)[s + i]'(by rw [List.length_append]; omega) := by
      have h1 := List.prefix_iff_eq_take.mp hpre
      have h2 := congrArg (fun l => l[i]?) h1
      simp only [List.getElem?_eq_getElem hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
        List.getElem?_eq_getElem (show s + i < (h ++ u).length by rw [List.length_append]; omega),
        Option.some.injEq] at h2
      exact h2
    by_cases hip : i < h.length - s
    · rw [hget, List.getElem_append_left (by omega)]
      congr 1
      have hmod : i % (h.length - s) = i := Nat.mod_eq_of_lt hip
      rw [hmod]
    · rw [hget, List.getElem_append_right (by omega)]
      have hsub : s + i - h.length = i - (h.length - s) := by omega
      have hlt : i - (h.length - s) < i := by omega
      have hrec := ih (i - (h.length - s)) hlt (by omega)
      have hmod : (i - (h.length - s)) % (h.length - s) = i % (h.length - s) := by
        have : i = (i - (h.length - s)) + (h.length - s) := by omega
        conv_rhs => rw [this]
        rw [Nat.add_mod_right]
      simp only [hsub]
      rw [hrec]
      congr 1
      rw [hmod]

/-- Constructing at most `5` collage rules to append an LZ-like phrase `u` to a nonempty
prefix `h` already appearing as the last entry of `prev`. -/
private theorem exists_collage_step {prev : List (List α)} {h u : List α}
    (hprev : prev ≠ []) (hlast : prev.getLastD [] = h) (hh : h ≠ []) (hu : u ≠ [])
    (hrep : u.length = 1 ∨ HasEarlierOcc h u) :
    ∃ rs : List (CollageRule α), rs ≠ [] ∧ rs.length ≤ 5 ∧
      ValidCollageRules prev rs ∧
      (evalCollageRules prev rs).getLastD [] = h ++ u := by
  have hprev_pos : 0 < prev.length := List.length_pos_of_ne_nil hprev
  have hh_pos : 0 < h.length := List.length_pos_of_ne_nil hh
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  set idx := prev.length - 1
  have hidx_lt : idx < prev.length := by omega
  have hprev_idx : prev[idx]'hidx_lt = h := by
    rw [← hlast, getLastD_eq_getLast_of_ne_nil hprev, List.getLast_eq_getElem]
  have hgetD_prev : ∀ ext : List (List α), (prev ++ ext).getD idx [] = h := by
    intro ext
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left hidx_lt, hprev_idx]
  rcases hrep with hu1 | hocc
  · obtain ⟨c, rfl⟩ : ∃ c, u = [c] := by
      cases u with
      | nil => simp at hu1
      | cons c t =>
        cases t with
        | nil => exact ⟨c, rfl⟩
        | cons _ _ => simp at hu1
    refine ⟨[.terminal c, .concat idx prev.length], by simp, by simp, ?_, ?_⟩
    · refine ⟨trivial, ⟨by simp; omega, by simp⟩, trivial⟩
    · simp only [evalCollageRules, CollageRule.eval, getLastD_append_singleton]
      have h1 : (prev ++ [[c]]).getD idx [] = h := hgetD_prev [[c]]
      have h2 : (prev ++ [[c]]).getD prev.length [] = [c] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
          List.getElem_append_right le_rfl]
        simp
      rw [h1, h2]
  · obtain ⟨s, hs, hpre⟩ := (hasEarlierOcc_iff_of_ne_nil hu).mp hocc
    by_cases hnonov : s + u.length ≤ h.length
    · have hu_slice : (h.drop s).take u.length = u := by
        have h1 := List.prefix_iff_eq_take.mp hpre
        rw [List.drop_append_of_le_length hs.le,
          List.take_append_of_le_length (by simp; omega)] at h1
        exact h1.symm
      refine ⟨[.truncate idx s (s + u.length - 1), .concat idx prev.length],
        by simp, by simp, ?_, ?_⟩
      · refine ⟨⟨hidx_lt, by omega, by rw [hprev_idx]; omega⟩, ⟨by simp; omega, by simp⟩, trivial⟩
      · simp only [evalCollageRules, CollageRule.eval, getLastD_append_singleton]
        have htr : ((prev.getD idx []).drop s).take (s + u.length - 1 + 1 - s) = u := by
          have h0 : prev.getD idx [] = h := by simpa using hgetD_prev []
          rw [h0, show s + u.length - 1 + 1 - s = u.length by omega, hu_slice]
        rw [htr, hgetD_prev [u]]
        have h2 : (prev ++ [u]).getD prev.length [] = u := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_append_right le_rfl]
          simp
        rw [h2]
    · set p := h.length - s
      have hp : 0 < p := by omega
      set U := (h.drop s).take p
      have hU_len : U.length = p := by simp [U]; omega
      set q := u.length / p
      set rem := u.length % p
      have hq_ge1 : 1 ≤ q := Nat.div_pos (by omega) hp
      have hrem_lt : rem < p := Nat.mod_lt _ hp
      have hdm_u : q * p + rem = u.length := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u.length p
      have hqU_len : (List.replicate q U).flatten.length = q * p := by simp [hU_len]
      have hu_decomp : u = (List.replicate q U).flatten ++ U.take rem := by
        apply List.ext_getElem
        · rw [List.length_append, hqU_len, List.length_take, hU_len, Nat.min_eq_left hrem_lt.le,
            hdm_u]
        · intro i hi _
          have hget_u := getElem_of_prefix_drop_append hs hpre i hi
          by_cases hiq : i < q * p
          · rw [List.getElem_append_left (by omega), getElem_flatten_replicate (by omega) q]
            simp only [U, List.getElem_take, List.getElem_drop, hU_len]
            exact hget_u
          · rw [List.getElem_append_right (by omega), List.getElem_take]
            simp only [U, List.getElem_take, List.getElem_drop]
            rw [hget_u]
            have hrem_eq : i - q * p = i % p := by
              have hlt : i < (q + 1) * p := by nlinarith
              have hdiv : i / p = q := Nat.div_eq_of_lt_le (by nlinarith) hlt
              have hdm := Nat.div_add_mod i p
              rw [hdiv, Nat.mul_comm] at hdm
              omega
            congr 1
            rw [hqU_len, hrem_eq]
      have hU_rule : (CollageRule.truncate idx s (h.length - 1)).Valid prev ∧
          (CollageRule.truncate idx s (h.length - 1)).eval prev = U := by
        refine ⟨⟨hidx_lt, by omega, by rw [hprev_idx]; omega⟩, ?_⟩
        have h0 : prev.getD idx [] = h := by simpa using hgetD_prev []
        simp only [CollageRule.eval, h0, U]
        congr 1
        omega
      let prev1 := prev ++ [U]
      have hprev1_len : prev1.length = prev.length + 1 := by simp [prev1]
      have hprev1_U : prev1.getD prev.length [] = U := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [prev1]),
          Option.getD_some]
        simp [prev1]
      have hbuild_u : ∃ rs23 : List (CollageRule α), rs23.length ≤ 3 ∧
          ValidCollageRules prev1 rs23 ∧
          (evalCollageRules prev1 rs23).getLastD [] = u := by
        have hUq : ∃ rs2 : List (CollageRule α), rs2.length ≤ 1 ∧
            ValidCollageRules prev1 rs2 ∧
            (evalCollageRules prev1 rs2).getLastD [] = (List.replicate q U).flatten := by
          by_cases hq1 : q = 1
          · refine ⟨[], by simp, trivial, ?_⟩
            simp [evalCollageRules, prev1, hq1]
          · refine ⟨[.exponent prev.length q], by simp,
              ⟨⟨by simp [prev1], by omega⟩, trivial⟩, ?_⟩
            simp only [evalCollageRules, CollageRule.eval, getLastD_append_singleton, hprev1_U]
        obtain ⟨rs2, hrs2_len, hrs2_val, hrs2_last⟩ := hUq
        by_cases hrem0 : rem = 0
        · refine ⟨rs2, by omega, hrs2_val, ?_⟩
          rw [hrs2_last, hu_decomp, hrem0, List.take_zero, List.append_nil]
        · set prev2 := evalCollageRules prev1 rs2
          have hprev2_len : prev2.length = prev.length + 1 + rs2.length := by
            rw [length_evalCollageRules, hprev1_len]
          have hprev2_ne : prev2 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hprev2_U : prev2[prev.length]'(by omega) = U := by
            rw [evalCollageRules_getElem_prefix prev1 rs2 prev.length (by simp [prev1])]
            simp [prev1]
          set rs3 : List (CollageRule α) :=
            [.truncate prev.length 0 (rem - 1), .concat (prev2.length - 1) prev2.length]
          have hrs3_val : ValidCollageRules prev2 rs3 := by
            refine ⟨⟨by omega, by omega, by rw [hprev2_U, hU_len]; omega⟩,
              ⟨by simp; omega, by simp⟩, trivial⟩
          refine ⟨rs2 ++ rs3, by simp [rs3]; omega,
            validCollageRules_append hrs2_val hrs3_val, ?_⟩
          rw [evalCollageRules_append]
          simp only [rs3, evalCollageRules, CollageRule.eval, getLastD_append_singleton]
          have htr_rem : ((prev2.getD prev.length []).drop 0).take (rem - 1 + 1 - 0) =
              U.take rem := by
            have h0 : prev2.getD prev.length [] = U := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some, hprev2_U]
            rw [h0, List.drop_zero, show rem - 1 + 1 - 0 = rem by omega]
          rw [htr_rem]
          have hlast2 : (prev2 ++ [U.take rem]).getD (prev2.length - 1) [] =
              (List.replicate q U).flatten := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
              Option.getD_some, List.getElem_append_left (by omega),
              ← List.getLast_eq_getElem hprev2_ne, ← getLastD_eq_getLast_of_ne_nil hprev2_ne,
              hrs2_last]
          have hnew : (prev2 ++ [U.take rem]).getD prev2.length [] = U.take rem := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
              Option.getD_some, List.getElem_append_right le_rfl]
            simp
          rw [hlast2, hnew, ← hu_decomp]
      obtain ⟨rs23, hrs23_len, hrs23_val, hrs23_last⟩ := hbuild_u
      set prev3 := evalCollageRules prev1 rs23
      have hprev3_len : prev3.length = prev.length + 1 + rs23.length := by
        rw [length_evalCollageRules, hprev1_len]
      have hprev3_ne : prev3 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hprev3_idx : prev3.getD idx [] = h := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          evalCollageRules_getElem_prefix prev1 rs23 idx (by simp [prev1]; omega),
          List.getElem_append_left hidx_lt, hprev_idx]
      have hprev3_last : prev3.getD (prev3.length - 1) [] = u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          ← List.getLast_eq_getElem hprev3_ne, ← getLastD_eq_getLast_of_ne_nil hprev3_ne,
          hrs23_last]
      set allRules : List (CollageRule α) :=
        [CollageRule.truncate idx s (h.length - 1)] ++ rs23 ++
          [CollageRule.concat idx (prev3.length - 1)]
      have hev12 : evalCollageRules prev ([CollageRule.truncate idx s (h.length - 1)] ++ rs23) =
          prev3 := by
        simp [evalCollageRules, hU_rule.2, prev3, prev1]
      have hall_val : ValidCollageRules prev allRules := by
        refine validCollageRules_append ?_ ?_
        · refine ⟨hU_rule.1, ?_⟩
          rw [hU_rule.2]
          exact hrs23_val
        · rw [hev12]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
      refine ⟨allRules, by simp [allRules], by simp [allRules]; omega, hall_val, ?_⟩
      rw [evalCollageRules_append, hev12]
      simp only [evalCollageRules, CollageRule.eval, getLastD_append_singleton,
        hprev3_idx, hprev3_last]

/-- Upper bound: `c(S) ≤ 5 * z(S)` for every string `S` (cf. Navarro et al. 2021, cited in
Section 4.1 of `arXiv:2608.03351`). -/
theorem collageSize_le_five_mul_lzSize (S : List α) : collageSize S ≤ 5 * lzSize S := by
  classical
  rcases eq_or_ne S [] with rfl | hS
  · simp
  · have hstep : ∀ (ws : List (List α)) (prev : List (List α)) (h : List α),
        prev ≠ [] → prev.getLastD [] = h → h ≠ [] → IsLZLikeFrom h ws →
        ∃ rs : List (CollageRule α), rs.length ≤ 5 * ws.length ∧
          ValidCollageRules prev rs ∧
          (evalCollageRules prev rs).getLastD [] = h ++ ws.flatten := by
      intro ws
      induction ws with
      | nil =>
        intro prev h _ hlast _ _
        exact ⟨[], by simp, trivial, by simpa [evalCollageRules] using hlast⟩
      | cons u ws ih =>
        intro prev h hprev hlast hh hfrom
        rw [isLZLikeFrom_cons] at hfrom
        rcases hfrom with ⟨hu, hrep, hrest⟩
        obtain ⟨rs₁, _, hrs₁_len, hrs₁_val, hrs₁_out⟩ :=
          exists_collage_step hprev hlast hh hu hrep
        have hprev1_ne : evalCollageRules prev rs₁ ≠ [] := by
          intro h0; have := congrArg List.length h0
          rw [length_evalCollageRules, List.length_nil] at this
          have := List.length_pos_of_ne_nil hprev; omega
        obtain ⟨rs₂, hrs₂_len, hrs₂_val, hrs₂_out⟩ :=
          ih (evalCollageRules prev rs₁) (h ++ u) hprev1_ne hrs₁_out (by simp [hh]) hrest
        refine ⟨rs₁ ++ rs₂, by simp; omega, validCollageRules_append hrs₁_val hrs₂_val, ?_⟩
        rw [evalCollageRules_append, hrs₂_out, List.flatten_cons, List.append_assoc]
    have hlz := isLZLike_lzParse S
    rw [isLZLike_iff] at hlz
    rcases hlz with ⟨hflat, hfrom⟩
    cases hws : lzParse S with
    | nil => rw [hws] at hflat; exact absurd hflat.symm hS
    | cons u ws =>
      rw [hws] at hflat hfrom
      rw [isLZLikeFrom_cons] at hfrom
      rcases hfrom with ⟨hu, hu_rep, hrest⟩
      have hu1 : u.length = 1 := by
        rcases hu_rep with h1 | hocc
        · exact h1
        · obtain ⟨s, hs, _⟩ := (hasEarlierOcc_iff_of_ne_nil hu).mp hocc
          simp at hs
      obtain ⟨c, rfl⟩ : ∃ c, u = [c] := by
        cases u with
        | nil => simp at hu1
        | cons c t =>
          cases t with
          | nil => exact ⟨c, rfl⟩
          | cons _ _ => simp at hu1
      obtain ⟨rs, hrs_len, hrs_val, hrs_out⟩ :=
        hstep ws [[c]] [c] (by simp) (by simp) (by simp) (by simpa using hrest)
      let G : CollageSystem α :=
        ⟨.terminal c :: rs, by simp, ⟨trivial, by simpa [CollageRule.eval] using hrs_val⟩⟩
      have hout : G.output = S := by
        rw [← hflat, List.flatten_cons]
        simpa [CollageSystem.output, G, evalCollageRules, CollageRule.eval] using hrs_out
      calc
        collageSize S ≤ G.size := collageSize_le_of_output G hout
        _ = 1 + rs.length := by simp [CollageSystem.size, G]; omega
        _ ≤ 5 * (ws.length + 1) := by omega
        _ = 5 * (lzParse S).length := by simp [hws]
        _ = 5 * lzSize S := by rw [lzSize_eq_length_lzParse]

end Papers.arxiv_2608_03351
