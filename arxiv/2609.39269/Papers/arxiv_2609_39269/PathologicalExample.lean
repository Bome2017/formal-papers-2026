module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.Variants
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Pathological Exponential Blow-Up Example (`example:pathological`)

This module formalizes the parameterized exponential-blow-up family from `example:pathological`
(`sections/refinement.tex:170-207`) under standard Lean axioms only.

For every $n \ge 2$, we construct the SND instance `pathologicalInst n hn` on
`PathoNode n := Fin (n + 1) ⊕ Bool` with two commodities (`false` for $k_1$, `true` for $k_2$),
together with the consolidated solution `pathologicalSol n hn` routing both commodities along
$v_0 \dots v_n$ consolidated on every arc. We prove:

- `pathologicalSol_each_commodity_fits`: each commodity individually meets its deadline on
  $v_0 \dots v_n$.
- `pathologicalSol_not_isImplementable`: the consolidated solution is not implementable.
- `pathologicalMinTooLongEquiv` and `pathologicalSol_card_minimalTooLong`: an exact `Equiv`
  between minimal too-long paths in `pathologicalSol n hn` and `Fin (n - 1) → Bool`, hence
  exactly $2^{n-1}$ minimal too-long paths.
- `pathologicalDisc` and `pathologicalDisc_all_minimalTooLong_relaxedTooLong`: adding time point
  $1$ on arc $v_0 v_1$ and $i + 2$ on arc $v_{i-1} v_i$ ($2 \le i \le n$) makes every minimal
  too-long path $\mathcal{T}_n$-relaxed too-long.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

private local instance instDecidableEqConsolidation {V K : Type*}
    [DecidableEq V] [DecidableEq K] : DecidableEq (Consolidation V K) := fun a b =>
  if h : a.src = b.src ∧ a.dst = b.dst ∧ a.commodities = b.commodities then
    isTrue (by rcases a; rcases b; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl⟩)

/-! ### Private Walk and Potential Helpers -/

section Helpers

private lemma dist_ge_of_potential {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) (φ : V → ℤ)
    (hφ : ∀ x y, I.network.Adj x y → φ y - φ x ≤ (I.travelTime x y : ℤ))
    {a b : V} (hab : Nonempty (ArrowWalk I.network.AdjHom a b)) :
    φ b - φ a ≤ (I.dist a b : ℤ) := by
  obtain ⟨p, -, hp⟩ := I.exists_walk_netWalkDuration_eq_dist hab
  rw [← hp]
  clear hab hp
  let : Quiver V := ⟨I.network.AdjHom⟩
  induction p with
  | nil => simp
  | cons q e ih =>
    have hstep := hφ _ _ e.down
    change φ _ - φ a ≤ (I.netWalkDuration (ArrowWalk.cons q e) : ℤ)
    rw [SNDInstance.netWalkDuration_cons]
    have ih' : φ _ - φ a ≤ (I.netWalkDuration q : ℤ) := ih
    omega

private lemma arrowWalk_vertices_length' {α : Type*} {D : Digraph α} {u w : α}
    (W : ArrowWalk D.AdjHom u w) : W.vertices.length = W.length + 1 := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction W with
  | nil => simp
  | cons p e ih =>
    change (ArrowWalk.cons p e).vertices.length = (ArrowWalk.cons p e).length + 1
    rw [ArrowWalk.vertices_cons, List.length_concat, ih]
    rfl

private lemma arrowWalk_eq_of_vertices_eq {α : Type*} {D : Digraph α} {u w : α}
    {W₁ W₂ : ArrowWalk D.AdjHom u w} (hv : W₁.vertices = W₂.vertices) : W₁ = W₂ := by
  let : Quiver α := ⟨D.AdjHom⟩
  induction W₁ with
  | nil =>
    cases W₂ with
    | nil => rfl
    | cons p₂ e₂ =>
      have hlen := congrArg List.length hv
      change (ArrowWalk.nil (Q := D.AdjHom) u).vertices.length =
        (ArrowWalk.cons p₂ e₂).vertices.length at hlen
      rw [ArrowWalk.vertices_nil, ArrowWalk.vertices_cons, List.length_concat] at hlen
      have := arrowWalk_vertices_length' p₂
      simp at hlen
  | cons p₁ e₁ ih =>
    cases W₂ with
    | nil =>
      have hlen := congrArg List.length hv
      change (ArrowWalk.cons p₁ e₁).vertices.length =
        (ArrowWalk.nil (Q := D.AdjHom) u).vertices.length at hlen
      rw [ArrowWalk.vertices_nil, ArrowWalk.vertices_cons, List.length_concat] at hlen
      have := arrowWalk_vertices_length' p₁
      simp at hlen
    | cons p₂ e₂ =>
      change (ArrowWalk.cons p₁ e₁).vertices = (ArrowWalk.cons p₂ e₂).vertices at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
        List.concat_eq_append, List.concat_eq_append] at hv
      have hpv : (ArrowWalk.vertices (Q := D.AdjHom) p₁) =
          (ArrowWalk.vertices (Q := D.AdjHom) p₂) := List.append_inj_left' hv rfl
      have hlast : (ArrowWalk.vertices (Q := D.AdjHom) p₁).getLast? =
          (ArrowWalk.vertices (Q := D.AdjHom) p₂).getLast? := congrArg List.getLast? hpv
      rw [ArrowWalk.vertices_getLast?, ArrowWalk.vertices_getLast?] at hlast
      have hmid := Option.some.inj hlast
      subst hmid
      have hp : p₁ = p₂ := ih hpv
      subst hp
      cases e₁; cases e₂; rfl

private lemma walkVertex_eq_getElem' {α : Type*} {D : Digraph α} {u w : α}
    (W : ArrowWalk D.AdjHom u w) (i : ℕ) (hi : i ≤ W.length) :
    walkVertex W i hi = W.vertices[i]'(by rw [arrowWalk_vertices_length']; omega) := by
  let s := walkSplit W i hi
  have hcomp : s.pref.comp s.suff = W := s.comp_eq
  have hplen : s.pref.vertices.length = i + 1 := by
    rw [arrowWalk_vertices_length', s.pref_length]
  have hdrop : s.pref.vertices.dropLast.length = i := by
    rw [List.length_dropLast, hplen]; omega
  have hvs : W.vertices = s.pref.vertices.dropLast ++ s.suff.vertices :=
    (congrArg ArrowWalk.vertices hcomp).symm.trans (ArrowWalk.vertices_comp s.pref s.suff)
  have hsuff_len : 0 < s.suff.vertices.length := by
    rw [arrowWalk_vertices_length']; omega
  have hsuff0 : s.suff.vertices[0]'hsuff_len = s.mid := by
    have hhead : s.suff.vertices.head? = some s.mid := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsuff_len] at hhead
    exact Option.some.inj hhead
  have hget : W.vertices[i]'(by rw [arrowWalk_vertices_length']; omega) = s.mid := by
    have hi' : i < (s.pref.vertices.dropLast ++ s.suff.vertices).length := by
      rw [← hvs, arrowWalk_vertices_length']; omega
    have happ := List.length_append (as := s.pref.vertices.dropLast) (bs := s.suff.vertices)
    calc W.vertices[i]'(by rw [arrowWalk_vertices_length']; omega)
        = (s.pref.vertices.dropLast ++ s.suff.vertices)[i]'hi' := by simp only [hvs]
      _ = s.suff.vertices[i - s.pref.vertices.dropLast.length]'(by omega) :=
          List.getElem_append_right (by omega)
      _ = s.suff.vertices[0]'hsuff_len := by congr 1; omega
      _ = s.mid := hsuff0
  rw [walkVertex_def]
  exact hget.symm

private lemma arrowWalk_length_cast {α : Type*} {D : Digraph α} {u w w' : α}
    (h : w = w') (W : ArrowWalk D.AdjHom u w) : (h ▸ W).length = W.length := by
  subst h; rfl

private lemma walkVertex_cast {α : Type*} {D : Digraph α} {u w w' : α}
    (h : w = w') (W : ArrowWalk D.AdjHom u w) (k : ℕ) (hk : k ≤ (h ▸ W).length) :
    walkVertex (h ▸ W) k hk = walkVertex W k (by simpa [arrowWalk_length_cast] using hk) := by
  subst h; rfl

private lemma netWalkDuration_cast {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) {a b b' : V} (h : b = b') (p : ArrowWalk I.network.AdjHom a b) :
    I.netWalkDuration (h ▸ p) = I.netWalkDuration p := by
  subst h; rfl

end Helpers

/-! ### Pathological Exponential Family (`example:pathological`) -/

section PathologicalExample

/-- Vertex type $V_n = \{v_0, \dots, v_n\} \cup \{v', v''\}$ for `example:pathological`
(`sections/refinement.tex:170-207`). -/
abbrev PathoNode (n : ℕ) := Fin (n + 1) ⊕ Bool

private def pathoNet (n : ℕ) : Digraph (PathoNode n) where
  Adj u w := match u, w with
    | Sum.inl i, Sum.inl j => j.val = i.val + 1
    | Sum.inl i, Sum.inr false => i.val = 0
    | Sum.inr false, Sum.inl j => j.val = 1
    | Sum.inl i, Sum.inr true => i.val = n - 1
    | Sum.inr true, Sum.inl j => j.val = n
    | _, _ => False

private def pathoTau (n : ℕ) (u w : PathoNode n) : ℕ :=
  match u, w with
  | Sum.inl i, Sum.inl j =>
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = n - 1 ∧ j.val = n) then 3 else 1
  | _, _ => 1

private def pathoPrefixWalk (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨0, Nat.zero_lt_succ n⟩) (Sum.inl ⟨k, by omega⟩)
  | 0, _ => ArrowWalk.nil _
  | k + 1, hk => (pathoPrefixWalk n k (by omega)).cons ⟨rfl⟩

private def pathoSuffixWalk (n : ℕ) :
    ∀ (d i : ℕ) (hi : i + d = n),
      ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨i, by omega⟩) (Sum.inl ⟨n, Nat.lt_succ_self n⟩)
  | 0, i, hi => by
      have h : (⟨i, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by omega)
      rw [h]; exact ArrowWalk.nil _
  | d + 1, i, hi =>
      ((ArrowWalk.nil (Q := (pathoNet n).AdjHom) (Sum.inl ⟨i, by omega⟩)).cons
        (x := Sum.inl ⟨i + 1, by omega⟩) ⟨by simp [pathoNet]⟩).comp
        (pathoSuffixWalk n d (i + 1) (by omega))

/-- Parameterized pathological SND instance for all $n \ge 2$ (`example:pathological`,
`sections/refinement.tex:170-207`). -/
def pathologicalInst (n : ℕ) (hn : 2 ≤ n) : SNDInstance (PathoNode n) Bool where
  network := pathoNet n
  origin _ := Sum.inl ⟨0, Nat.zero_lt_succ n⟩
  dest _ := Sum.inl ⟨n, Nat.lt_succ_self n⟩
  origin_ne_dest _ h := by have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv; omega
  release k := if k then 1 else 0
  deadline k := if k then n + 5 else n + 4
  travelTime := pathoTau n
  travelTime_pos u w _ := by cases u <;> cases w <;> simp [pathoTau]; split_ifs <;> omega
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 1
  vehCap_pos _ _ _ := Nat.one_pos
  vehCost _ _ := 1
  connected_from_origin _ v := by
    cases v with
    | inl i => exact ⟨pathoPrefixWalk n i.1 (Nat.lt_succ_iff.mp i.2)⟩
    | inr b => cases b with
      | false => exact ⟨(ArrowWalk.nil (Q := (pathoNet n).AdjHom) _).cons ⟨rfl⟩⟩
      | true => exact ⟨(pathoPrefixWalk n (n - 1) (by omega)).cons ⟨rfl⟩⟩
  connected_to_dest _ v := by
    cases v with
    | inl i => exact ⟨pathoSuffixWalk n (n - i.1) i.1 (by omega)⟩
    | inr b => cases b with
      | false =>
        exact ⟨((ArrowWalk.nil (Q := (pathoNet n).AdjHom) (Sum.inr false)).cons
          (x := Sum.inl ⟨1, by omega⟩) ⟨by simp [pathoNet]⟩).comp
            (pathoSuffixWalk n (n - 1) 1 (by omega))⟩
      | true => exact ⟨(ArrowWalk.nil (Q := (pathoNet n).AdjHom) _).cons ⟨rfl⟩⟩
  min_release_zero := ⟨false, rfl⟩

private lemma patho_netWalkDuration_nil (n : ℕ) (hn : 2 ≤ n) (a : PathoNode n) :
    (pathologicalInst n hn).netWalkDuration (ArrowWalk.nil (Q := (pathoNet n).AdjHom) a) = 0 :=
  (pathologicalInst n hn).netWalkDuration_nil a

private lemma patho_netWalkDuration_cons (n : ℕ) (hn : 2 ≤ n) {a t x : PathoNode n}
    (p : ArrowWalk (pathoNet n).AdjHom a t) (e : (pathoNet n).AdjHom t x) :
    (pathologicalInst n hn).netWalkDuration (p.cons e) =
      (pathologicalInst n hn).netWalkDuration p + pathoTau n t x :=
  (pathologicalInst n hn).netWalkDuration_cons p e

private lemma patho_netWalkDuration_comp (n : ℕ) (hn : 2 ≤ n) {a b c : PathoNode n}
    (p : ArrowWalk (pathoNet n).AdjHom a b) (q : ArrowWalk (pathoNet n).AdjHom b c) :
    (pathologicalInst n hn).netWalkDuration (p.comp q) =
      (pathologicalInst n hn).netWalkDuration p + (pathologicalInst n hn).netWalkDuration q :=
  (pathologicalInst n hn).netWalkDuration_comp p q

private lemma patho_netWalkDuration_cast (n : ℕ) (hn : 2 ≤ n) {a b b' : PathoNode n}
    (h : b = b') (p : ArrowWalk (pathoNet n).AdjHom a b) :
    (pathologicalInst n hn).netWalkDuration (h ▸ p) = (pathologicalInst n hn).netWalkDuration p :=
  netWalkDuration_cast (pathologicalInst n hn) h p

private def pathoPot (n : ℕ) : PathoNode n → ℤ
  | Sum.inl i => if i.val = 0 then 0 else if i.val = n then (n : ℤ) + 2 else (i.val : ℤ) + 1
  | Sum.inr false => 1
  | Sum.inr true => (n : ℤ) + 1

private lemma pathoPot_adj (n : ℕ) (hn : 2 ≤ n) (x y : PathoNode n)
    (h : (pathoNet n).Adj x y) : pathoPot n y - pathoPot n x ≤ (pathoTau n x y : ℤ) := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hij : j.val = i.val + 1 := h
      simp only [pathoPot, pathoTau]
      split_ifs <;> omega
    | inr b =>
      cases b <;> simp only [pathoNet] at h <;> simp only [pathoPot, pathoTau] <;>
        split_ifs <;> omega
  | inr b =>
    cases b <;> cases y with
    | inl j => simp only [pathoNet] at h; simp only [pathoPot, pathoTau]; split_ifs <;> omega
    | inr c => simp [pathoNet] at h

private def pathoMidWalk (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d a : ℕ) (hab : a + d ≤ n - 1),
      ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨a, by omega⟩) (Sum.inl ⟨a + d, by omega⟩)
  | 0, _, _ => ArrowWalk.nil _
  | d + 1, a, hab =>
      (pathoMidWalk n hn d a (by omega)).cons
        ⟨by change a + (d + 1) = (a + d) + 1; omega⟩

private lemma pathoMidWalk_dur (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d a : ℕ) (_ : 1 ≤ a) (hab : a + d ≤ n - 1),
      (pathologicalInst n hn).netWalkDuration (pathoMidWalk n hn d a hab) = d
  | 0, _, _, _ => (pathologicalInst n hn).netWalkDuration_nil _
  | d + 1, a, ha1, hab => by
      change (pathologicalInst n hn).netWalkDuration
        ((pathoMidWalk n hn d a (by omega)).cons _) = d + 1
      rw [patho_netWalkDuration_cons, pathoMidWalk_dur n hn d a ha1 (by omega)]
      simp only [pathoTau]
      split_ifs <;> omega

private lemma patho_dist_from_0 (n : ℕ) (hn : 2 ≤ n) (i : Fin (n + 1)) :
    (pathologicalInst n hn).dist (Sum.inl ⟨0, Nat.zero_lt_succ n⟩) (Sum.inl i) =
      if i.val = 0 then 0 else if i.val = n then n + 2 else i.val + 1 := by
  have hlo := dist_ge_of_potential (pathologicalInst n hn) (pathoPot n) (pathoPot_adj n hn)
    ((pathologicalInst n hn).connected_from_origin false (Sum.inl i))
  change pathoPot n (Sum.inl i) - pathoPot n (Sum.inl ⟨0, Nat.zero_lt_succ n⟩) ≤
    ((pathologicalInst n hn).dist (Sum.inl ⟨0, Nat.zero_lt_succ n⟩) (Sum.inl i) : ℤ) at hlo
  simp only [pathoPot] at hlo
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0; subst hi; simp
  · let w0 : ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨0, Nat.zero_lt_succ n⟩)
        (Sum.inl ⟨1, by omega⟩) :=
      ((ArrowWalk.nil (Q := (pathoNet n).AdjHom) (Sum.inl ⟨0, Nat.zero_lt_succ n⟩)).cons
        (x := Sum.inr false) ⟨rfl⟩).cons ⟨rfl⟩
    have hdur0 : (pathologicalInst n hn).netWalkDuration w0 = 2 := by
      dsimp only [w0]
      rw [patho_netWalkDuration_cons, patho_netWalkDuration_cons, patho_netWalkDuration_nil]
      rfl
    by_cases hin : i.val = n
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin; subst hi
      let w1 : ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨1, by omega⟩)
          (Sum.inl ⟨n - 1, by omega⟩) :=
        (show (Sum.inl ⟨1 + (n - 2), by omega⟩ : PathoNode n) = Sum.inl ⟨n - 1, by omega⟩ from
          congrArg Sum.inl (Fin.ext (by dsimp only; omega))) ▸
          pathoMidWalk n hn (n - 2) 1 (by omega)
      let w2 : ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨n - 1, by omega⟩)
          (Sum.inl ⟨n, Nat.lt_succ_self n⟩) :=
        ((ArrowWalk.nil (Q := (pathoNet n).AdjHom) (Sum.inl ⟨n - 1, by omega⟩)).cons
          (x := Sum.inr true) ⟨rfl⟩).cons ⟨rfl⟩
      have hdur1 : (pathologicalInst n hn).netWalkDuration w1 = n - 2 := by
        dsimp only [w1]
        rw [patho_netWalkDuration_cast, pathoMidWalk_dur n hn (n - 2) 1 le_rfl (by omega)]
      have hdur2 : (pathologicalInst n hn).netWalkDuration w2 = 2 := by
        dsimp only [w2]
        rw [patho_netWalkDuration_cons, patho_netWalkDuration_cons, patho_netWalkDuration_nil]
        rfl
      have hup := (pathologicalInst n hn).dist_le_netWalkDuration ((w0.comp w1).comp w2)
      rw [patho_netWalkDuration_comp, patho_netWalkDuration_comp,
        hdur0, hdur1, hdur2] at hup
      simp only [hi0, ↓reduceIte] at hlo ⊢; omega
    · let w1 : ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨1, by omega⟩) (Sum.inl i) :=
        (show (Sum.inl ⟨1 + (i.val - 1), by omega⟩ : PathoNode n) = Sum.inl i from
          congrArg Sum.inl (Fin.ext (by dsimp only; omega))) ▸
          pathoMidWalk n hn (i.val - 1) 1 (by omega)
      have hdur1 : (pathologicalInst n hn).netWalkDuration w1 = i.val - 1 := by
        dsimp only [w1]
        rw [patho_netWalkDuration_cast, pathoMidWalk_dur n hn (i.val - 1) 1 le_rfl (by omega)]
      have hup := (pathologicalInst n hn).dist_le_netWalkDuration (w0.comp w1)
      rw [patho_netWalkDuration_comp, hdur0, hdur1] at hup
      simp only [hi0, hin, ↓reduceIte] at hlo ⊢; omega

private lemma patho_dist_to_n (n : ℕ) (hn : 2 ≤ n) (i : Fin (n + 1)) :
    (pathologicalInst n hn).dist (Sum.inl i) (Sum.inl ⟨n, Nat.lt_succ_self n⟩) =
      if i.val = 0 then n + 2 else if i.val = n then 0 else n + 1 - i.val := by
  have hlo := dist_ge_of_potential (pathologicalInst n hn) (pathoPot n) (pathoPot_adj n hn)
    ((pathologicalInst n hn).connected_to_dest false (Sum.inl i))
  change pathoPot n (Sum.inl ⟨n, Nat.lt_succ_self n⟩) - pathoPot n (Sum.inl i) ≤
    ((pathologicalInst n hn).dist (Sum.inl i) (Sum.inl ⟨n, Nat.lt_succ_self n⟩) : ℤ) at hlo
  simp only [pathoPot] at hlo
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0; subst hi
    have h0n := patho_dist_from_0 n hn ⟨n, Nat.lt_succ_self n⟩
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte] at h0n
    simpa [hi0] using h0n
  · by_cases hin : i.val = n
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin; subst hi; simp [hi0]
    · let w1 : ArrowWalk (pathoNet n).AdjHom (Sum.inl i) (Sum.inl ⟨n - 1, by omega⟩) :=
        (show (Sum.inl ⟨i.val + (n - 1 - i.val), by omega⟩ : PathoNode n) =
            Sum.inl ⟨n - 1, by omega⟩ from
          congrArg Sum.inl (Fin.ext (by dsimp only; omega))) ▸
          pathoMidWalk n hn (n - 1 - i.val) i.val (by omega)
      let w2 : ArrowWalk (pathoNet n).AdjHom (Sum.inl ⟨n - 1, by omega⟩)
          (Sum.inl ⟨n, Nat.lt_succ_self n⟩) :=
        ((ArrowWalk.nil (Q := (pathoNet n).AdjHom) (Sum.inl ⟨n - 1, by omega⟩)).cons
          (x := Sum.inr true) ⟨rfl⟩).cons ⟨rfl⟩
      have hdur1 : (pathologicalInst n hn).netWalkDuration w1 = n - 1 - i.val := by
        dsimp only [w1]
        rw [patho_netWalkDuration_cast,
          pathoMidWalk_dur n hn (n - 1 - i.val) i.val (by omega) (by omega)]
      have hdur2 : (pathologicalInst n hn).netWalkDuration w2 = 2 := by
        dsimp only [w2]
        rw [patho_netWalkDuration_cons, patho_netWalkDuration_cons, patho_netWalkDuration_nil]
        rfl
      have hup := (pathologicalInst n hn).dist_le_netWalkDuration (w1.comp w2)
      rw [patho_netWalkDuration_comp, hdur1, hdur2] at hup
      have hn0 : n ≠ 0 := by omega
      simp only [hi0, hin, hn0, ↓reduceIte] at hlo ⊢; omega

private lemma patho_edt (n : ℕ) (hn : 2 ≤ n) (k : Bool) (i : Fin (n + 1)) :
    (pathologicalInst n hn).edt k (Sum.inl i) =
      (if k then 1 else 0) +
        (if i.val = 0 then 0 else if i.val = n then n + 2 else i.val + 1) := by
  rw [SNDInstance.edt_def]
  exact congrArg ((if k then 1 else 0) + ·) (patho_dist_from_0 n hn i)

private lemma patho_ldt (n : ℕ) (hn : 2 ≤ n) (k : Bool) (i : Fin (n + 1)) :
    (pathologicalInst n hn).ldt k (Sum.inl i) =
      ((if k then n + 5 else n + 4 : ℕ) : ℤ) -
        ((if i.val = 0 then n + 2 else if i.val = n then 0 else n + 1 - i.val : ℕ) : ℤ) := by
  rw [SNDInstance.ldt_def]
  exact congrArg (fun d : ℕ => ((if k then n + 5 else n + 4 : ℕ) : ℤ) - (d : ℤ))
    (patho_dist_to_n n hn i)

private lemma pathoPrefixWalk_mem_vertices (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : PathoNode n),
      x ∈ (pathoPrefixWalk n k hk).vertices ↔ ∃ j : Fin (n + 1), j.val ≤ k ∧ x = Sum.inl j
  | 0, _, x => by
      simp only [pathoPrefixWalk, ArrowWalk.vertices_nil, List.mem_singleton]
      exact ⟨fun h => ⟨⟨0, Nat.zero_lt_succ n⟩, le_rfl, h⟩,
        fun ⟨j, hj, h⟩ => h.trans (congrArg Sum.inl (Fin.ext (Nat.le_zero.mp hj)))⟩
  | k + 1, hk, x => by
      simp only [pathoPrefixWalk, ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton, pathoPrefixWalk_mem_vertices n k (by omega)]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨⟨k + 1, by omega⟩, le_rfl, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases h : j.val ≤ k
        · exact Or.inl ⟨j, h, rfl⟩
        · exact Or.inr (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))

private lemma pathoPrefixWalk_isPath (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), (pathoPrefixWalk n k hk).IsPath
  | 0, _ => by rw [ArrowWalk.isPath_def]; simp [pathoPrefixWalk]
  | k + 1, hk => by
      rw [ArrowWalk.isPath_def]
      change (ArrowWalk.cons (Q := (pathoNet n).AdjHom)
        (x := Sum.inl ⟨k + 1, by omega⟩) (pathoPrefixWalk n k (by omega)) ⟨rfl⟩).vertices.Nodup
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
      refine ⟨(ArrowWalk.isPath_def _).mp (pathoPrefixWalk_isPath n k (by omega)),
        List.nodup_singleton _, fun x hx y hy heq => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; subst heq
      rcases (pathoPrefixWalk_mem_vertices n k (by omega) _).mp hx with ⟨j, hj, heq'⟩
      have hv := congrArg Fin.val (Sum.inl.inj heq'); dsimp only at hv; omega

private lemma mem_walkArcPairs_pathoPrefixWalk (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (x y : PathoNode n),
      (x, y) ∈ walkArcPairs (pathoPrefixWalk n k hk) ↔
        ∃ j : Fin n, j.val < k ∧ x = Sum.inl ⟨j.val, by omega⟩ ∧
          y = Sum.inl ⟨j.val + 1, by omega⟩
  | 0, _, _, _ => by simp [pathoPrefixWalk]
  | k + 1, hk, x, y => by
      simp only [pathoPrefixWalk, walkArcPairs_cons, List.mem_append, List.mem_singleton,
        Prod.mk.injEq, mem_walkArcPairs_pathoPrefixWalk n k (by omega)]
      constructor
      · rintro (⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨j, by omega, rfl, rfl⟩
        · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩
        by_cases h : j.val < k
        · exact Or.inl ⟨j, h, rfl, rfl⟩
        · exact Or.inr ⟨congrArg Sum.inl (Fin.ext (by dsimp only; omega)),
            congrArg Sum.inl (Fin.ext (by dsimp only; omega))⟩

private lemma pathoPrefixWalk_dur (n : ℕ) (hn : 2 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (pathologicalInst n hn).netWalkDuration (pathoPrefixWalk n k hk) =
        if k = 0 then 0 else if k = n then n + 4 else k + 2
  | 0, _ => (pathologicalInst n hn).netWalkDuration_nil _
  | k + 1, hk => by
      change (pathologicalInst n hn).netWalkDuration
        ((pathoPrefixWalk n k (by omega)).cons _) = _
      rw [patho_netWalkDuration_cons, pathoPrefixWalk_dur n hn k (by omega)]
      simp only [pathoTau]
      split_ifs <;> omega

/-- Consolidated solution $S_n$ of `example:pathological` where both commodities traverse
$v_0 \dots v_n$ consolidated together on every arc (`sections/refinement.tex:200-203`). -/
def pathologicalSol (n : ℕ) (hn : 2 ≤ n) : SNDSolution (pathologicalInst n hn) where
  path _ := pathoPrefixWalk n n le_rfl
  path_isPath _ := pathoPrefixWalk_isPath n n le_rfl
  consolidations :=
    (Finset.univ : Finset (Fin n)).image fun j =>
      ⟨Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩, Finset.univ⟩
  cons_adj c hc := by rcases Finset.mem_image.mp hc with ⟨j, -, rfl⟩; exact rfl
  cons_nonempty c hc := by
    rcases Finset.mem_image.mp hc with ⟨j, -, rfl⟩; exact Finset.univ_nonempty
  unique_on_path k x y hxy := by
    rcases (mem_walkArcPairs_pathoPrefixWalk n n le_rfl x y).mp hxy with ⟨j, -, rfl, rfl⟩
    refine ⟨⟨Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩, Finset.univ⟩,
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl, rfl, Finset.mem_univ k⟩, ?_⟩
    rintro c ⟨hc, hsrc, -, -⟩
    rcases Finset.mem_image.mp hc with ⟨j', -, rfl⟩
    dsimp only at hsrc
    have hval := congrArg Fin.val (Sum.inl.inj hsrc)
    dsimp only at hval
    have hj' : j' = j := Fin.ext hval
    subst hj'; rfl
  mem_path_of_cons c hc _ _ := by
    rcases Finset.mem_image.mp hc with ⟨j, -, rfl⟩
    exact (mem_walkArcPairs_pathoPrefixWalk n n le_rfl _ _).mpr ⟨j, j.2, rfl, rfl⟩

/-- Both commodities individually fit their time windows along $v_0 \dots v_n$
(`sections/refinement.tex:200`). -/
theorem pathologicalSol_each_commodity_fits (n : ℕ) (hn : 2 ≤ n) (k : Bool) :
    (pathologicalInst n hn).release k +
      (pathologicalInst n hn).netWalkDuration ((pathologicalSol n hn).path k) ≤
      (pathologicalInst n hn).deadline k := by
  change (if k then 1 else 0) +
    (pathologicalInst n hn).netWalkDuration (pathoPrefixWalk n n le_rfl) ≤
    if k then n + 5 else n + 4
  rw [pathoPrefixWalk_dur n hn n le_rfl]
  have hn0 : n ≠ 0 := by omega
  cases k <;> simp [hn0]; omega

private lemma pathoSol_dispatchAdj_iff (n : ℕ) (hn : 2 ≤ n)
    (u w : PathoNode n × Bool) :
    (pathologicalSol n hn).dispatchGraph.Adj u w ↔
      ∃ j : Fin n, u.1 = Sum.inl ⟨j.val, by omega⟩ ∧ w.1 = Sum.inl ⟨j.val + 1, by omega⟩ := by
  rw [SNDSolution.dispatchGraph_adj_iff]
  constructor
  · rintro ⟨c, hc, hsrc, hdst, -, -⟩
    dsimp only [pathologicalSol] at hc
    rcases Finset.mem_image.mp hc with ⟨j, -, rfl⟩
    exact ⟨j, hsrc.symm, hdst.symm⟩
  · rintro ⟨j, hu, hw⟩
    refine ⟨⟨Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩, Finset.univ⟩,
      ?_, hu.symm, hw.symm, Finset.mem_univ _, Finset.mem_univ _⟩
    dsimp only [pathologicalSol]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

private lemma pathoSol_dispatchVertices_iff (n : ℕ) (hn : 2 ≤ n) (u : PathoNode n × Bool) :
    u ∈ (pathologicalSol n hn).dispatchVertices ↔ ∃ i : Fin (n + 1), u.1 = Sum.inl i := by
  rw [SNDSolution.mem_dispatchVertices_iff]
  change u.1 ∈ (pathoPrefixWalk n n le_rfl).vertices ↔ _
  rw [pathoPrefixWalk_mem_vertices n n le_rfl]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Nat.lt_succ_iff.mp j.2, h⟩⟩

private lemma pathoSol_walk_indices_and_dur (n : ℕ) (hn : 2 ≤ n)
    {u w : PathoNode n × Bool} (W : ArrowWalk (pathologicalSol n hn).dispatchGraph.AdjHom u w)
    (i : Fin (n + 1)) (hu : u.1 = Sum.inl i) :
    ∃ (hi : i.val + W.length ≤ n),
      w.1 = Sum.inl ⟨i.val + W.length, by omega⟩ ∧
      (∀ m (hm : m ≤ W.length), (walkVertex W m hm).1 = Sum.inl ⟨i.val + m, by omega⟩) ∧
      (pathologicalInst n hn).walkDuration W =
        if W.length = 0 then 0
        else if i.val = 0 ∧ i.val + W.length = n then n + 4
        else if i.val = 0 then W.length + 2
        else if i.val + W.length = n then W.length + 2
        else W.length := by
  let : Quiver (PathoNode n × Bool) := ⟨(pathologicalSol n hn).dispatchGraph.AdjHom⟩
  induction W with
  | nil =>
    refine ⟨Nat.lt_succ_iff.mp i.2, hu, fun m hm => ?_, by simp⟩
    have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0; simp [hu]
  | cons p e ih =>
    rename_i y z
    obtain ⟨hp_le, hy_eq, hverts, hdur⟩ := ih
    obtain ⟨j, hjy, hjz⟩ := (pathoSol_dispatchAdj_iff n hn y z).mp e.down
    have hji : j.val = i.val + ArrowWalk.length (Q := (pathologicalSol n hn).dispatchGraph.AdjHom)
        p := by
      have h := congrArg Fin.val (Sum.inl.inj (hy_eq.symm.trans hjy))
      simpa using h.symm
    have hlen : ArrowWalk.length (Q := (pathologicalSol n hn).dispatchGraph.AdjHom) (p.cons e) =
        ArrowWalk.length (Q := (pathologicalSol n hn).dispatchGraph.AdjHom) p + 1 := rfl
    refine ⟨by rw [hlen]; omega,
      by rw [hjz]; congr 1; exact Fin.ext (by dsimp only; rw [hlen]; omega), ?_, ?_⟩
    · intro m hm
      by_cases hmp : m ≤ ArrowWalk.length (Q := (pathologicalSol n hn).dispatchGraph.AdjHom) p
      · have hv : walkVertex (p.cons e) m hm = walkVertex p m hmp := by
          rw [walkVertex_def, walkVertex_def]
          exact congrArg WalkSplit.mid (walkSplit_cons_of_le p e hmp hm)
        rw [hv]; exact hverts m hmp
      · have hmeq : m = ArrowWalk.length (Q := (pathologicalSol n hn).dispatchGraph.AdjHom)
            (p.cons e) := by rw [hlen] at hm ⊢; omega
        rw [walkVertex_eq_of_eq (p.cons e) hm le_rfl hmeq, walkVertex_length, hjz]
        congr 1; exact Fin.ext (by dsimp only; rw [hmeq, hlen]; omega)
    · change (pathologicalInst n hn).walkDuration (ArrowWalk.cons p e) = _
      rw [SNDInstance.walkDuration_cons, hdur, hy_eq, hjz]
      change _ + pathoTau n (Sum.inl ⟨i.val + _, _⟩) (Sum.inl ⟨j.val + 1, _⟩) = _
      simp only [pathoTau, hlen]
      split_ifs <;> omega

private lemma pathoSol_isTooLong_iff (n : ℕ) (hn : 2 ≤ n)
    {u w : PathoNode n × Bool} (W : ArrowWalk (pathologicalSol n hn).dispatchGraph.AdjHom u w)
    (hW : (pathologicalSol n hn).IsDispatchWalk W) :
    (pathologicalInst n hn).IsTooLong W ↔
      u = (Sum.inl ⟨0, Nat.zero_lt_succ n⟩, true) ∧
        w = (Sum.inl ⟨n, Nat.lt_succ_self n⟩, false) := by
  rw [SNDSolution.isDispatchWalk_iff] at hW
  obtain ⟨i, hi⟩ := (pathoSol_dispatchVertices_iff n hn u).mp hW
  obtain ⟨hle, hw, -, hdur⟩ := pathoSol_walk_indices_and_dur n hn W i hi
  rw [SNDInstance.isTooLong_iff, SNDInstance.realArrivalTime_eq_edt_add_walkDuration, hdur]
  have hedt : (pathologicalInst n hn).edt u.2 u.1 =
      (if u.2 then 1 else 0) +
        (if i.val = 0 then 0 else if i.val = n then n + 2 else i.val + 1) := by
    rw [hi]; exact patho_edt n hn u.2 i
  have hldt : (pathologicalInst n hn).ldt w.2 w.1 =
      ((if w.2 then n + 5 else n + 4 : ℕ) : ℤ) -
        ((if i.val + W.length = 0 then n + 2
          else if i.val + W.length = n then 0
          else n + 1 - (i.val + W.length) : ℕ) : ℤ) := by
    rw [hw]; exact patho_ldt n hn w.2 ⟨i.val + W.length, by omega⟩
  rw [hedt, hldt]
  constructor
  · intro hlt
    have hi0 : i.val = 0 := by
      by_contra h
      cases hu2 : u.2 <;> cases hw2 : w.2 <;> simp only [hu2, hw2] at hlt <;>
        split_ifs at hlt <;> omega
    have hwn : i.val + W.length = n := by
      by_contra h
      cases hu2 : u.2 <;> cases hw2 : w.2 <;> simp only [hu2, hw2] at hlt <;>
        split_ifs at hlt <;> omega
    have hu2 : u.2 = true := by
      cases hb : u.2
      · cases hc : w.2 <;> simp only [hb, hc, hi0] at hlt <;> split_ifs at hlt <;> omega
      · rfl
    have hw2 : w.2 = false := by
      cases hc : w.2
      · rfl
      · simp only [hu2, hc, hi0] at hlt; split_ifs at hlt <;> omega
    exact ⟨Prod.ext (hi.trans (congrArg Sum.inl (Fin.ext hi0))) hu2,
      Prod.ext (hw.trans (congrArg Sum.inl (Fin.ext hwn))) hw2⟩
  · rintro ⟨rfl, rfl⟩
    have hi0 : i.val = 0 := congrArg Fin.val (Sum.inl.inj hi.symm)
    have hwn : i.val + W.length = n := congrArg Fin.val (Sum.inl.inj hw.symm)
    have hWn : W.length = n := by omega
    have hn0 : n ≠ 0 := by omega
    dsimp only
    rw [hi0, hWn]
    simp only [hn0, zero_add, Bool.false_eq_true, ↓reduceIte, true_and]
    omega

private lemma pathoSol_isMinimalTooLong_iff (n : ℕ) (hn : 2 ≤ n)
    {u w : PathoNode n × Bool} (W : ArrowWalk (pathologicalSol n hn).dispatchGraph.AdjHom u w) :
    (pathologicalSol n hn).IsMinimalTooLong W ↔
      u = (Sum.inl ⟨0, Nat.zero_lt_succ n⟩, true) ∧
        w = (Sum.inl ⟨n, Nat.lt_succ_self n⟩, false) := by
  constructor
  · intro hmin
    rw [SNDSolution.isMinimalTooLong_def] at hmin
    exact (pathoSol_isTooLong_iff n hn W hmin.1).mp hmin.2.1
  · rintro ⟨rfl, rfl⟩
    have hdisp : (pathologicalSol n hn).IsDispatchWalk W := by
      rw [SNDSolution.isDispatchWalk_iff]
      exact (pathoSol_dispatchVertices_iff n hn _).mpr ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
    rw [SNDSolution.isMinimalTooLong_def]
    refine ⟨hdisp, (pathoSol_isTooLong_iff n hn W hdisp).mpr ⟨rfl, rfl⟩, ?_⟩
    intro x y p₁ q p₂ hdecomp hqlt hqtl
    have hqdisp : (pathologicalSol n hn).IsDispatchWalk q := by
      rw [SNDSolution.isDispatchWalk_iff]
      rw [SNDSolution.isDispatchWalk_iff] at hdisp
      obtain ⟨i, hi⟩ := (pathoSol_dispatchVertices_iff n hn _).mp hdisp
      obtain ⟨_, hx, -, -⟩ := pathoSol_walk_indices_and_dur n hn p₁ i hi
      exact (pathoSol_dispatchVertices_iff n hn x).mpr ⟨_, hx⟩
    obtain ⟨rfl, rfl⟩ := (pathoSol_isTooLong_iff n hn q hqdisp).mp hqtl
    obtain ⟨_, hWlen, -, -⟩ := pathoSol_walk_indices_and_dur n hn W ⟨0, Nat.zero_lt_succ n⟩ rfl
    obtain ⟨_, hqlen, -, -⟩ := pathoSol_walk_indices_and_dur n hn q ⟨0, Nat.zero_lt_succ n⟩ rfl
    have hW_n : W.length = n := by simpa using congrArg Fin.val (Sum.inl.inj hWlen.symm)
    have hq_n : q.length = n := by simpa using congrArg Fin.val (Sum.inl.inj hqlen.symm)
    omega

private def pathoNodeOf (n : ℕ) (f : Fin (n - 1) → Bool) :
    (m : ℕ) → m ≤ n → PathoNode n × Bool
  | 0, _ => (Sum.inl ⟨0, Nat.zero_lt_succ n⟩, true)
  | m + 1, hm =>
      (Sum.inl ⟨m + 1, by omega⟩, if h : m + 1 < n then f ⟨m, by omega⟩ else false)

private def pathoWalkPrefix (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ArrowWalk (pathologicalSol n hn).dispatchGraph.AdjHom
        (Sum.inl ⟨0, Nat.zero_lt_succ n⟩, true) (pathoNodeOf n f m hm)
  | 0, _ => ArrowWalk.nil _
  | m + 1, hm =>
      (pathoWalkPrefix n hn f m (by omega)).cons
        ⟨(pathoSol_dispatchAdj_iff n hn _ _).mpr ⟨⟨m, by omega⟩, by cases m <;> rfl, rfl⟩⟩

private lemma pathoWalkPrefix_length (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n), (pathoWalkPrefix n hn f m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
      change (pathoWalkPrefix n hn f m (by omega)).length + 1 = m + 1
      rw [pathoWalkPrefix_length n hn f m (by omega)]

private lemma pathoWalkPrefix_walkVertex (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n) (k : ℕ) (hk : k ≤ (pathoWalkPrefix n hn f m hm).length),
      walkVertex (pathoWalkPrefix n hn f m hm) k hk =
        pathoNodeOf n f k (by rw [pathoWalkPrefix_length] at hk; omega)
  | 0, _, k, hk => by
      rw [pathoWalkPrefix_length] at hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact walkVertex_zero (pathoWalkPrefix n hn f 0 _) _
  | m + 1, hm, k, hk => by
      have hlen := pathoWalkPrefix_length n hn f m (by omega)
      by_cases hkm : k ≤ m
      · have hle : k ≤ (pathoWalkPrefix n hn f m (by omega)).length := by omega
        have hv : walkVertex (pathoWalkPrefix n hn f (m + 1) hm) k hk =
            walkVertex (pathoWalkPrefix n hn f m (by omega)) k hle := by
          rw [walkVertex_def, walkVertex_def]
          exact congrArg WalkSplit.mid (walkSplit_cons_of_le _ _ hle hk)
        rw [hv, pathoWalkPrefix_walkVertex n hn f m (by omega) k hle]
      · have hkeq : k = (pathoWalkPrefix n hn f (m + 1) hm).length := by
          rw [pathoWalkPrefix_length] at hk ⊢; omega
        rw [walkVertex_eq_of_eq _ hk le_rfl hkeq, walkVertex_length]
        obtain rfl : k = m + 1 := by rw [pathoWalkPrefix_length] at hkeq; exact hkeq
        rfl

private lemma pathoNodeOf_end (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    pathoNodeOf n f n le_rfl = (Sum.inl ⟨n, Nat.lt_succ_self n⟩, false) := by
  cases n with
  | zero => omega
  | succ m => simp [pathoNodeOf]

/-- Construct the minimal too-long path in `pathologicalSol n hn` determined by intermediate
commodity choices `f : Fin (n - 1) → Bool`. -/
def pathologicalMinTooLongWalk (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    ArrowWalk (pathologicalSol n hn).dispatchGraph.AdjHom
      (Sum.inl ⟨0, Nat.zero_lt_succ n⟩, true) (Sum.inl ⟨n, Nat.lt_succ_self n⟩, false) :=
  pathoNodeOf_end n hn f ▸ pathoWalkPrefix n hn f n le_rfl

private lemma pathologicalMinTooLongWalk_length (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool) :
    (pathologicalMinTooLongWalk n hn f).length = n := by
  dsimp only [pathologicalMinTooLongWalk]
  rw [arrowWalk_length_cast, pathoWalkPrefix_length]

private lemma pathologicalMinTooLongWalk_walkVertex (n : ℕ) (hn : 2 ≤ n) (f : Fin (n - 1) → Bool)
    (k : ℕ) (hk : k ≤ (pathologicalMinTooLongWalk n hn f).length) :
    walkVertex (pathologicalMinTooLongWalk n hn f) k hk =
      pathoNodeOf n f k (by rw [pathologicalMinTooLongWalk_length] at hk; omega) := by
  dsimp only [pathologicalMinTooLongWalk] at hk ⊢
  rw [walkVertex_cast, pathoWalkPrefix_walkVertex]

/-- Exact bijection between minimal too-long paths in `pathologicalSol n hn` and
`Fin (n - 1) → Bool` (`example:pathological`, `sections/refinement.tex:201-203`). -/
def pathologicalMinTooLongEquiv (n : ℕ) (hn : 2 ≤ n) :
    {p : SNDInstance.PosWalk (pathologicalSol n hn).dispatchGraph //
      (pathologicalSol n hn).IsMinimalTooLong p.walk} ≃ (Fin (n - 1) → Bool) where
  toFun := fun ⟨p, hmin⟩ i =>
    have hst := (pathoSol_isMinimalTooLong_iff n hn p.walk).mp hmin
    have hlen : p.walk.length = n := by
      obtain ⟨_, hw, -, -⟩ :=
        pathoSol_walk_indices_and_dur n hn p.walk ⟨0, Nat.zero_lt_succ n⟩ (congrArg Prod.fst hst.1)
      simpa using congrArg Fin.val (Sum.inl.inj (hw.symm.trans (congrArg Prod.fst hst.2)))
    (walkVertex p.walk (i.1 + 1) (by omega)).2
  invFun f :=
    ⟨⟨(Sum.inl ⟨0, Nat.zero_lt_succ n⟩, true), (Sum.inl ⟨n, Nat.lt_succ_self n⟩, false),
      pathologicalMinTooLongWalk n hn f,
      by rw [pathologicalMinTooLongWalk_length]; omega⟩,
      (pathoSol_isMinimalTooLong_iff n hn _).mpr ⟨rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨u, w, W, hpos⟩, hmin⟩
    apply Subtype.ext
    obtain ⟨rfl, rfl⟩ := (pathoSol_isMinimalTooLong_iff n hn W).mp hmin
    obtain ⟨_, hw, hverts, -⟩ :=
      pathoSol_walk_indices_and_dur n hn W ⟨0, Nat.zero_lt_succ n⟩ rfl
    have hlen : W.length = n := by simpa using congrArg Fin.val (Sum.inl.inj hw.symm)
    dsimp only
    congr 1
    apply arrowWalk_eq_of_vertices_eq
    have hlen_l := pathologicalMinTooLongWalk_length n hn
      (fun i : Fin (n - 1) => (walkVertex W (i.1 + 1) (by omega)).2)
    apply List.ext_getElem
    · rw [arrowWalk_vertices_length', arrowWalk_vertices_length', hlen_l, hlen]
    · intro k hk₁ hk₂
      have hkn : k ≤ n := by rw [arrowWalk_vertices_length', hlen_l] at hk₁; omega
      rw [← walkVertex_eq_getElem' _ k (by omega), ← walkVertex_eq_getElem' W k (by omega),
        pathologicalMinTooLongWalk_walkVertex]
      apply Prod.ext
      · cases k with
        | zero => simpa [pathoNodeOf] using (hverts 0 (by omega)).symm
        | succ k' => simpa [pathoNodeOf] using (hverts (k' + 1) (by omega)).symm
      · cases k with
        | zero =>
          dsimp only [pathoNodeOf]
          rw [walkVertex_zero]
        | succ k' =>
          dsimp only [pathoNodeOf]
          by_cases hkn' : k' + 1 < n
          · simp only [dite_eq_left hkn']
          · simp only [dite_eq_right hkn']
            have hklen : k' + 1 = W.length :=
              (Nat.le_antisymm hkn (Nat.le_of_not_lt hkn')).trans hlen.symm
            have h := congrArg Prod.snd (walkVertex_eq_of_eq W hklen.le le_rfl hklen)
            rw [walkVertex_length] at h
            exact h.symm
  right_inv f := by
    ext ⟨i, hi⟩
    dsimp only
    rw [pathologicalMinTooLongWalk_walkVertex]
    simp [pathoNodeOf, (by omega : i + 1 < n)]

/-- There are exactly $2^{n-1}$ minimal too-long paths in `pathologicalSol n hn`
(`sections/refinement.tex:203`). -/
theorem pathologicalSol_card_minimalTooLong (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fintype {p : SNDInstance.PosWalk (pathologicalSol n hn).dispatchGraph //
      (pathologicalSol n hn).IsMinimalTooLong p.walk} :=
      Fintype.ofEquiv (Fin (n - 1) → Bool) (pathologicalMinTooLongEquiv n hn).symm
    Fintype.card {p : SNDInstance.PosWalk (pathologicalSol n hn).dispatchGraph //
      (pathologicalSol n hn).IsMinimalTooLong p.walk} = 2 ^ (n - 1) := by
  dsimp only
  rw [@Fintype.card_congr _ _
    (Fintype.ofEquiv (Fin (n - 1) → Bool) (pathologicalMinTooLongEquiv n hn).symm) _
    (pathologicalMinTooLongEquiv n hn)]
  simp

/-- `pathologicalSol n hn` is not implementable (`sections/refinement.tex:200`). -/
theorem pathologicalSol_not_isImplementable (n : ℕ) (hn : 2 ≤ n) :
    ¬ (pathologicalSol n hn).IsImplementable := by
  rw [SNDSolution.isImplementable_iff_no_minimalTooLong]
  push Not
  exact ⟨_, _, pathologicalMinTooLongWalk n hn (fun _ => false),
    (pathoSol_isMinimalTooLong_iff n hn _).mpr ⟨rfl, rfl⟩⟩

private lemma pathologicalInst_horizon (n : ℕ) (hn : 2 ≤ n) :
    (pathologicalInst n hn).horizon = n + 6 := by
  rw [SNDInstance.horizon_def]
  have hmax : (Finset.univ.image (pathologicalInst n hn).deadline).max'
      (Finset.univ_nonempty.image _) = n + 5 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
      cases k <;> simp [pathologicalInst]
    · exact Finset.le_max' _ (n + 5) (Finset.mem_image.mpr ⟨true, Finset.mem_univ _, rfl⟩)
  rw [hmax]

/-- Linear-size time discretisation $\mathcal{T}_n$ for `example:pathological`, adding $1$ on
$v_0 v_1$ and $i + 2$ on $v_{i-1} v_i$ for $2 \le i \le n$ (`sections/refinement.tex:206`). -/
def pathologicalDisc (n : ℕ) (hn : 2 ≤ n) : TimeDiscretisation (pathologicalInst n hn) where
  points u w :=
    match u, w with
    | Sum.inl i, Sum.inl j =>
        if i.val = 0 ∧ j.val = 1 then {0, 1, n + 6}
        else if j.val = i.val + 1 then {0, i.val + 3, n + 6}
        else {0, n + 6}
    | _, _ => {0, n + 6}
  zero_mem u w := by cases u <;> cases w <;> simp; split_ifs <;> simp
  horizon_mem u w := by
    rw [pathologicalInst_horizon n hn]
    cases u <;> cases w <;> simp; split_ifs <;> simp
  le_horizon u w t ht := by
    rw [pathologicalInst_horizon n hn]
    cases u <;> cases w <;> dsimp only at ht
    · split_ifs at ht <;> simp only [Finset.mem_insert, Finset.mem_singleton] at ht <;>
        rcases ht with rfl | rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> omega

/-- Every minimal too-long path in `pathologicalSol n hn` is $\mathcal{T}_n$-relaxed too-long
(`sections/refinement.tex:206`). -/
theorem pathologicalDisc_all_minimalTooLong_relaxedTooLong (n : ℕ) (hn : 2 ≤ n)
    ⦃u w : PathoNode n × Bool⦄
    (W : ArrowWalk (pathologicalSol n hn).dispatchGraph.AdjHom u w)
    (hmin : (pathologicalSol n hn).IsMinimalTooLong W) :
    (pathologicalInst n hn).IsRelaxedTooLong (pathologicalDisc n hn) W := by
  have htl : (pathologicalInst n hn).IsTooLong W := by
    rw [SNDSolution.isMinimalTooLong_def] at hmin; exact hmin.2.1
  obtain ⟨rfl, rfl⟩ := (pathoSol_isMinimalTooLong_iff n hn W).mp hmin
  obtain ⟨_, hw, hverts, -⟩ := pathoSol_walk_indices_and_dur n hn W ⟨0, Nat.zero_lt_succ n⟩ rfl
  have hlen : W.length = n := by simpa using congrArg Fin.val (Sum.inl.inj hw.symm)
  apply (pathologicalInst n hn).isRelaxedTooLong_of_realArrivalTime_mem (pathologicalDisc n hn) htl
  intro i hi
  have hi_n : i < n := by omega
  have hvi : (walkVertex W i hi.le).1 = Sum.inl ⟨i, by omega⟩ := by simpa using hverts i hi.le
  have hvi1 : (walkVertex W (i + 1) hi).1 = Sum.inl ⟨i + 1, by omega⟩ := by
    simpa using hverts (i + 1) hi
  have hrt : (pathologicalInst n hn).walkRealTime W i hi.le = if i = 0 then 1 else i + 3 := by
    rw [SNDInstance.walkRealTime_def, SNDInstance.realArrivalTime_eq_edt_add_walkDuration]
    obtain ⟨_, -, -, hdur⟩ :=
      pathoSol_walk_indices_and_dur n hn (walkSplit W i hi.le).pref ⟨0, Nat.zero_lt_succ n⟩ rfl
    have hplen := (walkSplit W i hi.le).pref_length
    rw [hdur, hplen, patho_edt n hn true ⟨0, Nat.zero_lt_succ n⟩]
    simp only [zero_add, ↓reduceIte, true_and]
    split_ifs <;> omega
  rw [hvi, hvi1, hrt]
  change (if i = 0 then 1 else i + 3) ∈
    (if i = 0 ∧ i + 1 = 1 then ({0, 1, n + 6} : Finset ℕ)
      else if i + 1 = i + 1 then {0, i + 3, n + 6}
      else {0, n + 6})
  by_cases hi0 : i = 0
  · subst hi0; simp
  · simp [hi0]

end PathologicalExample

end Papers.arxiv_2609_39269
