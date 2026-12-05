module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.LinearHash

/-!
# Kőnig Bipartite Edge Coloring & Matching CNOT Layers (`arXiv:2607.28402`, §6.2)

This module formalizes Kőnig's bipartite edge-coloring theorem and Lemma
`lem:hash_tradeoff_low_weight` (`main.tex:518-525`):

* `exists_bipartite_edge_coloring` — Kőnig's edge-coloring theorem for bipartite multigraphs
* `exists_lowWeightHash_circuit` — Nat-level circuit construction for row-weight-`≤ w` linear maps
* `lem_hash_tradeoff_low_weight` (`lem:hash_tradeoff_low_weight`, `main.tex:518-525`) — size
  `O(wt)` and depth `O(wt log₂ w / (w + m) + log₂ t)` with `m` clean ancillas
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne_lw {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### Kőnig's edge-coloring theorem for bipartite multigraphs -/

/-- **Kőnig's edge-coloring theorem for bipartite multigraphs**:
any list of bipartite edges `E : List (Fin A × Fin B)` where every left vertex has degree `≤ Δ`
and every right vertex has degree `≤ Δ` admits a proper `Δ`-edge-coloring. -/
theorem exists_bipartite_edge_coloring {A B Δ : ℕ} :
    ∀ (E : List (Fin A × Fin B)),
      (∀ a : Fin A, (E.countP fun e => decide (e.1 = a)) ≤ Δ) →
      (∀ b : Fin B, (E.countP fun e => decide (e.2 = b)) ≤ Δ) →
      ∃ c : Fin E.length → Fin Δ,
        ∀ i j : Fin E.length, i ≠ j →
          ((E.get i).1 = (E.get j).1 ∨ (E.get i).2 = (E.get j).2) → c i ≠ c j := by
  classical
  intro E
  induction E with
  | nil =>
    intro _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    intro hL hR
    have hL_rest : ∀ a : Fin A, (rest.countP fun e => decide (e.1 = a)) ≤ Δ := fun a => by
      have h := hL a; simp only [List.countP_cons] at h; split_ifs at h <;> omega
    have hR_rest : ∀ b : Fin B, (rest.countP fun e => decide (e.2 = b)) ≤ Δ := fun b => by
      have h := hR b; simp only [List.countP_cons] at h; split_ifs at h <;> omega
    have hLu_lt : (rest.countP fun e => decide (e.1 = u)) < Δ := by
      have h := hL u; simp only [List.countP_cons, decide_true, ↓reduceIte] at h; omega
    have hRv_lt : (rest.countP fun e => decide (e.2 = v)) < Δ := by
      have h := hR v; simp only [List.countP_cons, decide_true, ↓reduceIte] at h; omega
    obtain ⟨c, hc⟩ := ih hL_rest hR_rest
    -- Find a missing color `α` at `u` and a missing color `β` at `v`.
    have hex_alpha : ∃ α : Fin Δ, ∀ e : Fin rest.length, (rest.get e).1 = u → c e ≠ α := by
      let S := (Finset.univ : Finset (Fin rest.length)).filter fun e => (rest.get e).1 = u
      have hScard : S.card < Δ := by
        have hcnt : S.card = rest.countP fun e => decide (e.1 = u) := by
          have h1 : rest.countP (fun e => decide (e.1 = u)) =
              ((List.finRange rest.length).filter fun i => decide ((rest.get i).1 = u)).length := by
            rw [List.countP_eq_length_filter]
            have hmap : rest = (List.finRange rest.length).map rest.get := by
              rw [List.map_get_finRange]
            conv_lhs => rw [hmap, List.filter_map]
            rw [List.length_map]; rfl
          rw [h1]
          have hnd : ((List.finRange rest.length).filter fun i =>
              decide ((rest.get i).1 = u)).Nodup := (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1; ext i; simp [S]
        omega
      have himg : (S.image c).card < (Finset.univ : Finset (Fin Δ)).card := by
        calc (S.image c).card ≤ S.card := Finset.card_image_le
          _ < Δ := hScard
          _ = (Finset.univ : Finset (Fin Δ)).card := by simp
      obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
      exact ⟨α, fun e he hce => hα (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he⟩, hce⟩)⟩
    have hex_beta : ∃ β : Fin Δ, ∀ e : Fin rest.length, (rest.get e).2 = v → c e ≠ β := by
      let S := (Finset.univ : Finset (Fin rest.length)).filter fun e => (rest.get e).2 = v
      have hScard : S.card < Δ := by
        have hcnt : S.card = rest.countP fun e => decide (e.2 = v) := by
          have h1 : rest.countP (fun e => decide (e.2 = v)) =
              ((List.finRange rest.length).filter fun i => decide ((rest.get i).2 = v)).length := by
            rw [List.countP_eq_length_filter]
            have hmap : rest = (List.finRange rest.length).map rest.get := by
              rw [List.map_get_finRange]
            conv_lhs => rw [hmap, List.filter_map]
            rw [List.length_map]; rfl
          rw [h1]
          have hnd : ((List.finRange rest.length).filter fun i =>
              decide ((rest.get i).2 = v)).Nodup := (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1; ext i; simp [S]
        omega
      have himg : (S.image c).card < (Finset.univ : Finset (Fin Δ)).card := by
        calc (S.image c).card ≤ S.card := Finset.card_image_le
          _ < Δ := hScard
          _ = (Finset.univ : Finset (Fin Δ)).card := by simp
      obtain ⟨β, _, hβ⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
      exact ⟨β, fun e he hce => hβ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he⟩, hce⟩)⟩
    obtain ⟨α, hα⟩ := hex_alpha
    obtain ⟨β, hβ⟩ := hex_beta
    -- Helper to extend any proper coloring `c'` of `rest` missing `α` at both `u` and `v`.
    have hExtend : ∀ (c' : Fin rest.length → Fin Δ),
        (∀ i j : Fin rest.length, i ≠ j →
          ((rest.get i).1 = (rest.get j).1 ∨ (rest.get i).2 = (rest.get j).2) → c' i ≠ c' j) →
        (∀ e : Fin rest.length, (rest.get e).1 = u → c' e ≠ α) →
        (∀ e : Fin rest.length, (rest.get e).2 = v → c' e ≠ α) →
        ∃ cFull : Fin ((u, v) :: rest).length → Fin Δ,
          ∀ i j : Fin ((u, v) :: rest).length, i ≠ j →
            ((((u, v) :: rest).get i).1 = (((u, v) :: rest).get j).1 ∨
             (((u, v) :: rest).get i).2 = (((u, v) :: rest).get j).2) → cFull i ≠ cFull j := by
      intro c' hc' hu' hv'
      refine ⟨fun i =>
        if h : i.val = 0 then α
        else c' ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩, ?_⟩
      intro i j hij hadj
      dsimp only
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact absurd (Fin.ext (by omega)) hij
      · rw [dite_eq_left hi, dite_eq_right hj]
        have hi0 : ((u, v) :: rest).get i = (u, v) := by
          rcases i with ⟨i, hlt⟩; dsimp at hi; subst hi; rfl
        have hj' : ((u, v) :: rest).get j =
            rest.get ⟨j.val - 1, by have := j.isLt; simp at this; omega⟩ := by
          rcases j with ⟨j, hlt⟩; cases j with | zero => simp at hj | succ j' => rfl
        rw [hi0, hj'] at hadj
        rcases hadj with h1 | h2
        · exact Ne.symm (hu' _ h1.symm)
        · exact Ne.symm (hv' _ h2.symm)
      · rw [dite_eq_right hi, dite_eq_left hj]
        have hj0 : ((u, v) :: rest).get j = (u, v) := by
          rcases j with ⟨j, hlt⟩; dsimp at hj; subst hj; rfl
        have hi' : ((u, v) :: rest).get i =
            rest.get ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩ := by
          rcases i with ⟨i, hlt⟩; cases i with | zero => simp at hi | succ i' => rfl
        rw [hi', hj0] at hadj
        rcases hadj with h1 | h2
        · exact hu' _ h1
        · exact hv' _ h2
      · rw [dite_eq_right hi, dite_eq_right hj]
        have hi' : ((u, v) :: rest).get i =
            rest.get ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩ := by
          rcases i with ⟨i, hlt⟩; cases i with | zero => simp at hi | succ i' => rfl
        have hj' : ((u, v) :: rest).get j =
            rest.get ⟨j.val - 1, by have := j.isLt; simp at this; omega⟩ := by
          rcases j with ⟨j, hlt⟩; cases j with | zero => simp at hj | succ j' => rfl
        rw [hi', hj'] at hadj
        have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        exact hc' _ _ (fin_ne_lw (by dsimp; omega)) hadj
    by_cases hαβ : α = β
    · subst hαβ; exact hExtend c hc hα hβ
    · -- Kempe `{α, β}` alternating path starting at right vertex `v`.
      let edgeα : Fin B → Option (Fin rest.length) := fun b =>
        (List.finRange rest.length).find? fun e => decide (c e = α ∧ (rest.get e).2 = b)
      let edgeβ : Fin A → Option (Fin rest.length) := fun a =>
        (List.finRange rest.length).find? fun e => decide (c e = β ∧ (rest.get e).1 = a)
      have hedgeα_spec : ∀ b e, edgeα b = some e ↔ c e = α ∧ (rest.get e).2 = b := by
        intro b e
        constructor
        · intro h
          have hp := List.find?_some h
          simpa using hp
        · rintro ⟨hce, hbe⟩
          have hmem : e ∈ List.finRange rest.length := List.mem_finRange e
          have hsat : decide (c e = α ∧ (rest.get e).2 = b) = true := decide_eq_true ⟨hce, hbe⟩
          cases hfind : edgeα b with
          | none =>
            have hnone := List.find?_eq_none.mp hfind e hmem
            rw [hsat] at hnone; exact absurd rfl hnone
          | some e' =>
            have hp' : c e' = α ∧ (rest.get e').2 = b := by simpa using List.find?_some hfind
            have heq : e' = e := by
              by_contra hne
              exact hc e' e hne (Or.inr (hp'.2.trans hbe.symm)) (hp'.1.trans hce.symm)
            rw [heq]
      have hedgeβ_spec : ∀ a e, edgeβ a = some e ↔ c e = β ∧ (rest.get e).1 = a := by
        intro a e
        constructor
        · intro h; simpa using List.find?_some h
        · rintro ⟨hce, hae⟩
          have hmem : e ∈ List.finRange rest.length := List.mem_finRange e
          have hsat : decide (c e = β ∧ (rest.get e).1 = a) = true := decide_eq_true ⟨hce, hae⟩
          cases hfind : edgeβ a with
          | none =>
            have hnone := List.find?_eq_none.mp hfind e hmem
            rw [hsat] at hnone; exact absurd rfl hnone
          | some e' =>
            have hp' : c e' = β ∧ (rest.get e').1 = a := by simpa using List.find?_some hfind
            have heq : e' = e := by
              by_contra hne
              exact hc e' e hne (Or.inl (hp'.2.trans hae.symm)) (hp'.1.trans hce.symm)
            rw [heq]
      -- Deterministic alternating walk `walkV`: even steps are `Sum.inr`, odd steps `Sum.inl`.
      let walkV : ℕ → Option (Fin A ⊕ Fin B) :=
        Nat.rec (some (Sum.inr v)) fun k prev =>
          match prev with
          | none => none
          | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
          | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2
      have hwalk_even : ∀ k, ∀ x, walkV (2 * k) = some x → ∃ b, x = Sum.inr b := by
        intro k
        induction k with
        | zero => intro x hx; simp [walkV] at hx; exact ⟨v, hx.symm⟩
        | succ k ih =>
          intro x hx
          have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h2] at hx
          change (match walkV (2 * k + 1) with
            | none => none
            | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
            | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2) = some x at hx
          have hstep1 : walkV (2 * k + 1) = match walkV (2 * k) with
            | none => none
            | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
            | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2 := rfl
          cases hprev : walkV (2 * k) with
          | none => rw [hprev] at hstep1; simp [hstep1] at hx
          | some y =>
            obtain ⟨b, rfl⟩ := ih y hprev
            rw [hprev] at hstep1
            dsimp only at hstep1
            cases hea : edgeα b with
            | none => rw [hea] at hstep1; simp [hstep1] at hx
            | some e =>
              rw [hea] at hstep1; simp only [Option.map_some] at hstep1
              rw [hstep1] at hx
              cases heb : edgeβ (rest.get e).1 with
              | none => dsimp only at hx; rw [heb] at hx; cases hx
              | some e2 =>
                dsimp only at hx; rw [heb] at hx
                simp only [Option.map_some, Option.some.injEq] at hx
                exact ⟨(rest.get e2).2, hx.symm⟩
      have hwalk_odd : ∀ k, ∀ x, walkV (2 * k + 1) = some x → ∃ a, x = Sum.inl a := by
        intro k x hx
        have hstep : walkV (2 * k + 1) = match walkV (2 * k) with
          | none => none
          | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
          | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2 := rfl
        rw [hstep] at hx
        cases hprev : walkV (2 * k) with
        | none => rw [hprev] at hx; cases hx
        | some y =>
          obtain ⟨b, rfl⟩ := hwalk_even k y hprev
          rw [hprev] at hx
          cases hea : edgeα b with
          | none => simp [hea] at hx
          | some e =>
            simp only [hea, Option.map_some, Option.some.injEq] at hx
            exact ⟨(rest.get e).1, hx.symm⟩
      -- Every odd step `2k + 1` enters via `α`; every even step `2k + 2` enters via `β`.
      have hwalk_odd_prev : ∀ k a, walkV (2 * k + 1) = some (Sum.inl a) →
          ∃ b e, walkV (2 * k) = some (Sum.inr b) ∧
            c e = α ∧ (rest.get e).1 = a ∧ (rest.get e).2 = b := by
        intro k a hx
        have hstep : walkV (2 * k + 1) = match walkV (2 * k) with
          | none => none
          | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
          | some (Sum.inl a') => (edgeβ a').map fun e => Sum.inr (rest.get e).2 := rfl
        rw [hstep] at hx
        cases hprev : walkV (2 * k) with
        | none => rw [hprev] at hx; cases hx
        | some y =>
          obtain ⟨b, rfl⟩ := hwalk_even k y hprev
          rw [hprev] at hx
          cases hea : edgeα b with
          | none => simp [hea] at hx
          | some e =>
            simp only [hea, Option.map_some, Option.some.injEq, Sum.inl.injEq] at hx
            obtain ⟨hce, hbe⟩ := (hedgeα_spec b e).mp hea
            exact ⟨b, e, rfl, hce, hx, hbe⟩
      have hwalk_even_prev : ∀ k b, walkV (2 * k + 2) = some (Sum.inr b) →
          ∃ a e, walkV (2 * k + 1) = some (Sum.inl a) ∧
            c e = β ∧ (rest.get e).1 = a ∧ (rest.get e).2 = b := by
        intro k b hx
        have hstep : walkV (2 * k + 2) = match walkV (2 * k + 1) with
          | none => none
          | some (Sum.inr b') => (edgeα b').map fun e => Sum.inl (rest.get e).1
          | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2 := rfl
        rw [hstep] at hx
        cases hprev : walkV (2 * k + 1) with
        | none => rw [hprev] at hx; cases hx
        | some y =>
          obtain ⟨a, rfl⟩ := hwalk_odd k y hprev
          rw [hprev] at hx
          cases heb : edgeβ a with
          | none => simp [heb] at hx
          | some e =>
            simp only [heb, Option.map_some, Option.some.injEq, Sum.inr.injEq] at hx
            obtain ⟨hce, hae⟩ := (hedgeβ_spec a e).mp heb
            exact ⟨a, e, rfl, hce, hae, hx⟩
      -- Key fact: `u` is never visited by `walkV` (since `u` has no incident `α`-edge).
      have hu_not_walk : ∀ k, walkV (2 * k + 1) ≠ some (Sum.inl u) := by
        intro k hk
        obtain ⟨_, e, _, hce, hae, _⟩ := hwalk_odd_prev k u hk
        exact hα e hae hce
      -- Define Kempe swap on edges traversed by `walkV`.
      let onWalk : Fin rest.length → Prop := fun e =>
        (c e = α ∧ ∃ k, walkV (2 * k) = some (Sum.inr (rest.get e).2)) ∨
        (c e = β ∧ ∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get e).1))
      let c' : Fin rest.length → Fin Δ := fun e =>
        @ite _ (onWalk e) (Classical.propDecidable _) (if c e = α then β else α) (c e)
      -- Helper: if an `α`-edge `e` is on the walk, its left endpoint is at `walkV (2k + 1)`.
      have hon_alpha_left : ∀ e, c e = α →
          (onWalk e ↔ ∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get e).1)) := by
        intro e hce
        constructor
        · rintro (⟨_, k, hk⟩ | ⟨hcb, _⟩)
          · refine ⟨k, ?_⟩
            have hstep : walkV (2 * k + 1) = match walkV (2 * k) with
              | none => none
              | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
              | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2 := rfl
            rw [hstep, hk]; dsimp only
            rw [(hedgeα_spec (rest.get e).2 e).mpr ⟨hce, rfl⟩]; rfl
          · exact absurd (hce.symm.trans hcb) hαβ
        · rintro ⟨k, hk⟩
          obtain ⟨b, e', hkb, hce', hae', hbe'⟩ := hwalk_odd_prev k (rest.get e).1 hk
          have heq : e' = e := by
            by_contra hne
            exact hc e' e hne (Or.inl hae') (hce'.trans hce.symm)
          subst heq
          exact Or.inl ⟨hce, k, by rwa [hbe']⟩
      -- Helper: if a `β`-edge `e` is on the walk, its right endpoint is at `walkV (2k)`.
      have hon_beta_right : ∀ e, c e = β →
          (onWalk e ↔ ∃ k, walkV (2 * k) = some (Sum.inr (rest.get e).2)) := by
        intro e hce
        constructor
        · rintro (⟨hca, _⟩ | ⟨_, k, hk⟩)
          · exact absurd (hca.symm.trans hce) hαβ
          · refine ⟨k + 1, ?_⟩
            have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [h2]
            have hstep : walkV (2 * k + 2) = match walkV (2 * k + 1) with
              | none => none
              | some (Sum.inr b) => (edgeα b).map fun e => Sum.inl (rest.get e).1
              | some (Sum.inl a) => (edgeβ a).map fun e => Sum.inr (rest.get e).2 := rfl
            rw [hstep, hk]; dsimp only
            rw [(hedgeβ_spec (rest.get e).1 e).mpr ⟨hce, rfl⟩]; rfl
        · rintro ⟨k, hk⟩
          cases k with
          | zero =>
            simp [walkV] at hk
            exact absurd hce (hβ e hk.symm)
          | succ k' =>
            have h2 : 2 * (k' + 1) = 2 * k' + 2 := by omega
            rw [h2] at hk
            obtain ⟨a, e', hka, hce', hae', hbe'⟩ := hwalk_even_prev k' (rest.get e).2 hk
            have heq : e' = e := by
              by_contra hne
              exact hc e' e hne (Or.inr hbe') (hce'.trans hce.symm)
            subst heq
            exact Or.inr ⟨hce, k', by rwa [hae']⟩
      -- Check `c'` is proper, misses `α` at `u`, and misses `α` at `v`.
      let swapC : Fin Δ → Fin Δ := fun t => if t = α then β else if t = β then α else t
      have hswap_inv : ∀ z : Fin Δ, swapC (swapC z) = z := by
        intro z; dsimp only [swapC]
        by_cases hzα : z = α
        · subst hzα; simp [Ne.symm hαβ]
        · by_cases hzβ : z = β
          · subst hzβ; simp
          · simp [hzα, hzβ]
      have hswap_inj : ∀ {x y : Fin Δ},
          (if x = α then β else if x = β then α else x) =
            (if y = α then β else if y = β then α else y) → x = y := fun h => by
        have h' : swapC (swapC _) = swapC (swapC _) := congrArg swapC h
        rwa [hswap_inv, hswap_inv] at h'
      refine hExtend c' ?_ ?_ ?_
      · intro i j hij hadj hcij
        rcases hadj with hLij | hRij
        · -- Same left endpoint: both `i` and `j` have the same membership in `{walkV (2k + 1)}`.
          rcases Classical.em (∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get i).1)) with
            hvi | hvi
          · have hvj : ∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get j).1) := hLij ▸ hvi
            have hswap : ∀ e, (∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get e).1)) →
                c' e = if c e = α then β else if c e = β then α else c e := by
              intro e hve; dsimp only [c']
              by_cases hca : c e = α
              · rw [ite_eq_left ((hon_alpha_left e hca).mpr hve), ite_eq_left hca, ite_eq_left hca]
              · by_cases hcb : c e = β
                · rw [ite_eq_left (Or.inr ⟨hcb, hve⟩), ite_eq_right hca, ite_eq_right hca,
                    ite_eq_left hcb]
                · rw [ite_eq_right (fun h => h.elim (fun h1 => hca h1.1) (fun h2 => hcb h2.1)),
                    ite_eq_right hca, ite_eq_right hcb]
            rw [hswap i hvi, hswap j hvj] at hcij
            exact hc i j hij (Or.inl hLij) (hswap_inj hcij)
          · have hvj : ¬ ∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get j).1) := hLij ▸ hvi
            have hfix : ∀ e, (¬ ∃ k, walkV (2 * k + 1) = some (Sum.inl (rest.get e).1)) →
                c' e = c e := by
              intro e hve; dsimp only [c']
              rw [ite_eq_right]
              rintro (⟨hca, hk⟩ | ⟨_, hk⟩)
              · exact hve ((hon_alpha_left e hca).mp (Or.inl ⟨hca, hk⟩))
              · exact hve hk
            rw [hfix i hvi, hfix j hvj] at hcij
            exact hc i j hij (Or.inl hLij) hcij
        · -- Same right endpoint: both `i` and `j` have the same membership in `{walkV (2k)}`.
          rcases Classical.em (∃ k, walkV (2 * k) = some (Sum.inr (rest.get i).2)) with hvi | hvi
          · have hvj : ∃ k, walkV (2 * k) = some (Sum.inr (rest.get j).2) := hRij ▸ hvi
            have hswap : ∀ e, (∃ k, walkV (2 * k) = some (Sum.inr (rest.get e).2)) →
                c' e = if c e = α then β else if c e = β then α else c e := by
              intro e hve; dsimp only [c']
              by_cases hca : c e = α
              · rw [ite_eq_left (Or.inl ⟨hca, hve⟩), ite_eq_left hca, ite_eq_left hca]
              · by_cases hcb : c e = β
                · rw [ite_eq_left ((hon_beta_right e hcb).mpr hve), ite_eq_right hca,
                    ite_eq_right hca, ite_eq_left hcb]
                · rw [ite_eq_right (fun h => h.elim (fun h1 => hca h1.1) (fun h2 => hcb h2.1)),
                    ite_eq_right hca, ite_eq_right hcb]
            rw [hswap i hvi, hswap j hvj] at hcij
            exact hc i j hij (Or.inr hRij) (hswap_inj hcij)
          · have hvj : ¬ ∃ k, walkV (2 * k) = some (Sum.inr (rest.get j).2) := hRij ▸ hvi
            have hfix : ∀ e, (¬ ∃ k, walkV (2 * k) = some (Sum.inr (rest.get e).2)) →
                c' e = c e := by
              intro e hve; dsimp only [c']
              rw [ite_eq_right]
              rintro (⟨_, hk⟩ | ⟨hcb, hk⟩)
              · exact hve hk
              · exact hve ((hon_beta_right e hcb).mp (Or.inr ⟨hcb, hk⟩))
            rw [hfix i hvi, hfix j hvj] at hcij
            exact hc i j hij (Or.inr hRij) hcij
      · -- `u` still misses `α` under `c'`.
        intro e heu
        have hnoton : ¬ onWalk e := by
          rintro (⟨hca, _⟩ | ⟨_, k, hk⟩)
          · exact hα e heu hca
          · rw [heu] at hk; exact hu_not_walk k hk
        dsimp only [c']; rw [ite_eq_right hnoton]; exact hα e heu
      · -- `v` now misses `α` under `c'`.
        intro e hev
        dsimp only [c']
        by_cases hca : c e = α
        · have hon : onWalk e := Or.inl ⟨hca, 0, by rw [hev]; rfl⟩
          rw [ite_eq_left hon, ite_eq_left hca]; exact Ne.symm hαβ
        · rcases Classical.em (onWalk e) with hon | hon
          · rcases hon with ⟨h1, _⟩ | ⟨hcb, _⟩
            · exact absurd h1 hca
            · exact absurd hcb (hβ e hev)
          · rw [ite_eq_right hon]; exact hca

/-! ### Depth–ancilla tradeoff for low-weight linear hashing (`lem:hash_tradeoff_low_weight`) -/

/-- Helper: build a single depth-1 CNOT layer from a list of pairwise wire-disjoint `(src, dst)`
pairs. -/
private noncomputable def matchingCnotLayer {N : ℕ}
    (pairs : List (Fin N × Fin N)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2) : Circuit N :=
  pairs.pmap (fun p hp => cnotGate p.1 p.2 hp) hne

private theorem isOver_matchingCnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    Circuit.IsOver nctGateSet (matchingCnotLayer pairs hne) := by
  intro g hg
  rcases List.mem_pmap.mp hg with ⟨p, _, rfl⟩
  exact cnotGate_mem_nctGateSet _ _ _

private theorem length_matchingCnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    (matchingCnotLayer pairs hne).length = pairs.length := by
  unfold matchingCnotLayer; rw [List.length_pmap]

private theorem depth_matchingCnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hdisj : pairs.Pairwise fun p q =>
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    circuitDepth (matchingCnotLayer pairs hne) ≤ 1 := by
  have hflat_gen : ∀ l : Circuit N, l = l.flatMap fun g => [g] := fun l => by
    induction l with
    | nil => rfl
    | cons a tl ih => rw [List.flatMap_cons, List.singleton_append, ← ih]
  rw [hflat_gen (matchingCnotLayer pairs hne)]
  unfold matchingCnotLayer
  refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _ ?_ ?_
  · intro g hg
    rcases List.mem_pmap.mp hg with ⟨p, _, rfl⟩
    exact le_of_eq (circuitDepth_singleton _ (by simp))
  · rw [List.pairwise_pmap]
    refine List.Pairwise.imp_of_mem ?_ hdisj
    intro p q hp hq hne_pq h₁ h₂
    rw [circuitsDisjoint_iff, Finset.disjoint_left]
    intro w hw1 hw2
    rcases mem_circuitWires.mp hw1 with ⟨g1, hg1, hwg1⟩
    rcases mem_circuitWires.mp hw2 with ⟨g2, hg2, hwg2⟩
    simp only [List.mem_singleton] at hg1 hg2; subst hg1; subst hg2
    rw [wireSet_cnotGate] at hwg1 hwg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwg1 hwg2
    rcases hwg1 with rfl | rfl <;> rcases hwg2 with h | h <;> simp_all

/-- Helper: classical action of a sequence of CNOTs whose sources are disjoint from all targets:
each target wire `q` is XORed with the parity of `w s` over all edges `(s, q)` in the list. -/
private theorem eval_cnotList_disjoint {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hsrc_tgt : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2) :
    ComputesClassical (matchingCnotLayer pairs hne)
      (fun w q =>
        xor (w q) (finXor fun i : Fin pairs.length =>
          if (pairs.get i).2 = q then w (pairs.get i).1 else false)) := by
  induction pairs with
  | nil =>
    rw [computesClassical_iff]; intro w
    simp [matchingCnotLayer, finXor_zero]
  | cons p ps ih =>
    have hne' : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hst' : ∀ q ∈ ps, ∀ r ∈ ps, q.1 ≠ r.2 :=
      fun q hq r hr => hsrc_tgt q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)
    have hcons : matchingCnotLayer (p :: ps) hne =
        [cnotGate p.1 p.2 (hne p List.mem_cons_self)] ++ matchingCnotLayer ps hne' := rfl
    rw [hcons, computesClassical_iff]; intro w
    have h1 := computesClassical_cnotGate p.1 p.2 (hne p List.mem_cons_self)
    have h2 := ih hne' hst'
    rw [(computesClassical_append h1 h2).eval w]
    congr 1; funext q
    simp only [Function.comp_apply]
    have hsrcs : ∀ i : Fin ps.length,
        Function.update w p.2 (xor (w p.2) (w p.1)) (ps.get i).1 = w (ps.get i).1 := by
      intro i
      exact Function.update_of_ne (hsrc_tgt (ps.get i) (List.mem_cons_of_mem _ (List.get_mem ps i))
        p List.mem_cons_self) _ _
    have hfin_split : (finXor fun i : Fin (p :: ps).length =>
          if ((p :: ps).get i).2 = q then w ((p :: ps).get i).1 else false) =
        xor (if p.2 = q then w p.1 else false)
          (finXor fun i : Fin ps.length => if (ps.get i).2 = q then w (ps.get i).1 else false) := by
      apply boolZ2_injective
      rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor]
      change ∑ i : Fin (ps.length + 1), _ = _
      rw [Fin.sum_univ_succ]; rfl
    rw [hfin_split]
    have htail : (finXor fun i : Fin ps.length =>
          if (ps.get i).2 = q then Function.update w p.2 (xor (w p.2) (w p.1)) (ps.get i).1
          else false) =
        finXor fun i : Fin ps.length => if (ps.get i).2 = q then w (ps.get i).1 else false := by
      congr 1; funext i; rw [hsrcs i]
    rw [htail]
    by_cases hqp : p.2 = q
    · subst hqp; simp [Function.update_self]
    · simp [hqp, Function.update_of_ne (Ne.symm hqp)]

/-- Helper: compile a properly `Δ`-edge-colored list of bipartite wire pairs `(src, dst)`
(with all sources disjoint from all targets) into a circuit of length `P.length` and depth `≤ Δ`
that XORs each target wire `q` with `⨁_{e : e.2 = q} w e.1`. -/
theorem exists_colored_cnot_circuit {N Δ : ℕ} (P : List (Fin N × Fin N))
    (hsrc_tgt : ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.2)
    (c : Fin P.length → Fin Δ)
    (hc : ∀ i j : Fin P.length, i ≠ j →
      ((P.get i).1 = (P.get j).1 ∨ (P.get i).2 = (P.get j).2) → c i ≠ c j) :
    ∃ C : Circuit N,
      Circuit.IsOver nctGateSet C ∧
      C.length = P.length ∧
      circuitDepth C ≤ Δ ∧
      ComputesClassical C
        (fun w q =>
          xor (w q) (finXor fun i : Fin P.length =>
            if (P.get i).2 = q then w (P.get i).1 else false)) := by
  let idxLayer : Fin Δ → List (Fin P.length) := fun col =>
    (List.finRange P.length).filter fun i => decide (c i = col)
  let pairLayer : Fin Δ → List (Fin N × Fin N) := fun col => (idxLayer col).map P.get
  have hmem_pair : ∀ col p, p ∈ pairLayer col → p ∈ P := by
    intro col p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact List.get_mem P i
  have hne_layer : ∀ col, ∀ p ∈ pairLayer col, p.1 ≠ p.2 :=
    fun col p hp => hsrc_tgt p (hmem_pair col p hp) p (hmem_pair col p hp)
  let layerCirc : Fin Δ → Circuit N := fun col => matchingCnotLayer (pairLayer col) (hne_layer col)
  let allPairs : List (Fin N × Fin N) := (List.finRange Δ).flatMap pairLayer
  have hmem_all : ∀ p, p ∈ allPairs → p ∈ P := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨col, _, hpc⟩
    exact hmem_pair col p hpc
  have hne_all : ∀ p ∈ allPairs, p.1 ≠ p.2 :=
    fun p hp => hsrc_tgt p (hmem_all p hp) p (hmem_all p hp)
  have hst_all : ∀ p ∈ allPairs, ∀ q ∈ allPairs, p.1 ≠ q.2 :=
    fun p hp q hq => hsrc_tgt p (hmem_all p hp) q (hmem_all q hq)
  let C : Circuit N := (List.finRange Δ).flatMap layerCirc
  have hC_eq : C = matchingCnotLayer allPairs hne_all := by
    dsimp only [C, layerCirc, allPairs, matchingCnotLayer]
    have hpmap_flat : ∀ (l : List (Fin Δ)) (hl : ∀ col ∈ l, ∀ p ∈ pairLayer col, p.1 ≠ p.2),
        (l.flatMap fun col => (pairLayer col).pmap (fun p hp => cnotGate p.1 p.2 hp)
          (hne_layer col)) =
        (l.flatMap pairLayer).pmap (fun p hp => cnotGate p.1 p.2 hp)
          (fun p hp => by
            rcases List.mem_flatMap.mp hp with ⟨col, hcl, hpc⟩
            exact hl col hcl p hpc) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        have h1 : ((a :: l).flatMap fun col =>
              (pairLayer col).pmap (fun p hp => cnotGate p.1 p.2 hp) (hne_layer col)) =
            (pairLayer a).pmap (fun p hp => cnotGate p.1 p.2 hp) (hne_layer a) ++
            (l.flatMap fun col =>
              (pairLayer col).pmap (fun p hp => cnotGate p.1 p.2 hp) (hne_layer col)) :=
          List.flatMap_cons
        rw [h1, ih (fun col hcl => hl col (List.mem_cons_of_mem a hcl))]
        change _ = (pairLayer a ++ l.flatMap pairLayer).pmap _ _
        symm
        exact List.pmap_append _
    exact hpmap_flat (List.finRange Δ) (fun col _ => hne_layer col)
  -- Bijection between indices of `allIdx = (List.finRange Δ).flatMap idxLayer` and `Fin P.length`.
  let allIdx : List (Fin P.length) := (List.finRange Δ).flatMap idxLayer
  have hallPairs_map : allPairs = allIdx.map P.get := by
    dsimp only [allPairs, allIdx, pairLayer]; rw [List.map_flatMap]
  have hallPairs_len : allPairs.length = allIdx.length := by
    rw [hallPairs_map, List.length_map]
  have hallIdx_nodup : allIdx.Nodup := by
    dsimp only [allIdx, idxLayer]
    rw [List.nodup_flatMap]
    refine ⟨fun col _ => (List.nodup_finRange P.length).filter _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange Δ)
    intro c1 c2 _ _ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro i h1 h2
    have hc1 : c i = c1 := of_decide_eq_true (List.mem_filter.mp h1).2
    have hc2 : c i = c2 := of_decide_eq_true (List.mem_filter.mp h2).2
    exact hne (hc1.symm.trans hc2)
  have hallIdx_mem : ∀ i : Fin P.length, i ∈ allIdx := fun i =>
    List.mem_flatMap.mpr ⟨c i, List.mem_finRange _,
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true rfl⟩⟩
  have hallIdx_len : allIdx.length = P.length := by
    rw [← List.toFinset_card_of_nodup hallIdx_nodup]
    have hto : allIdx.toFinset = Finset.univ := by
      ext i; simp [hallIdx_mem i]
    rw [hto]; simp
  refine ⟨C, isOver_flatMap _ _ fun col _ => isOver_matchingCnotLayer _ _, ?_, ?_, ?_⟩
  · rw [hC_eq, length_matchingCnotLayer, hallPairs_map, List.length_map, hallIdx_len]
  · have hdepLayer : ∀ col : Fin Δ, circuitDepth (layerCirc col) ≤ 1 := fun col => by
      refine depth_matchingCnotLayer (pairLayer col) (hne_layer col) ?_
      dsimp only [pairLayer]
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ((List.nodup_finRange P.length).filter _)
      intro i j hi hj hij
      have hci : c i = col := of_decide_eq_true (List.mem_filter.mp hi).2
      have hcj : c j = col := of_decide_eq_true (List.mem_filter.mp hj).2
      refine ⟨?_, hsrc_tgt _ (List.get_mem P i) _ (List.get_mem P j),
        Ne.symm (hsrc_tgt _ (List.get_mem P j) _ (List.get_mem P i)), ?_⟩
      · intro h1; exact hc i j hij (Or.inl h1) (hci.trans hcj.symm)
      · intro h2; exact hc i j hij (Or.inr h2) (hci.trans hcj.symm)
    have h1 := circuitDepth_flatMap_le_sum (List.finRange Δ) layerCirc
    calc circuitDepth C
        ≤ ((List.finRange Δ).map fun col => circuitDepth (layerCirc col)).sum := h1
      _ = ∑ col : Fin Δ, circuitDepth (layerCirc col) := by rw [← Fin.sum_univ_def]
      _ ≤ ∑ _col : Fin Δ, 1 := Finset.sum_le_sum fun col _ => hdepLayer col
      _ = Δ := by simp
  · rw [hC_eq, computesClassical_iff]; intro w
    rw [(eval_cnotList_disjoint allPairs hne_all hst_all).eval w]
    congr 1; funext q; congr 1
    apply boolZ2_injective
    rw [boolZ2_finXor, boolZ2_finXor]
    refine Finset.sum_bij (fun k _ => allIdx.get ⟨k.val, hallPairs_len ▸ k.isLt⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k1 _ k2 _ heq
      have hinj := (List.nodup_iff_injective_get.mp hallIdx_nodup) heq
      have hval : k1.val = k2.val := congrArg (fun x : Fin allIdx.length => x.val) hinj
      exact Fin.ext hval
    · intro i _
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hallIdx_mem i)
      refine ⟨⟨idx.val, hallPairs_len.symm ▸ idx.isLt⟩,
        Finset.mem_univ _, by simpa using hidx⟩
    · intro k _
      have hget : allPairs.get k = P.get (allIdx.get ⟨k.val, hallPairs_len ▸ k.isLt⟩) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [hallPairs_map, List.getElem_map]
        rfl
      rw [hget]

end Papers.arxiv_2607_28402
