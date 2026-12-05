module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.Greedy
public import Papers.arxiv_2608_20018.TrailCovers
import Mathlib.Tactic.Linarith

/-!
# Length-3 Upper Bound Setup: Graph Representation, Lemmas 5.2 & 5.4, and Prop. 5.3

This file formalizes Sections 5.1, 5.2, and the first part of Section 5.3 of Chukhin, Kulikov,
Mihajlin, and Smal (`arXiv:2608.20018`):
* Two-phase greedy decomposition of any `GreedyOutput S g` on a `3`-SCS instance into the maximal
  trail cover `C` of `𝒢(S)` (`|C| = κ₂`), the overlap-1 count `κ₁`, the character-endpoint
  multigraph `ℳ`, and the length formula `|g| = |S| + κ₁ + κ₂`.
* **Lemma 5.2 (`lem:opt-lower`)**: `OPT(S) ≥ |S| + τ(𝒢(S)) + 1`.
* **Proposition 5.3**: if every closed trail in `C` has at least `3` edges, then
  `|g| / OPT(S) < 5 / 3`.
* **Lemma 5.4 (`lem:terminal-packing`)**: `2 κ₁ ≤ κ₂ + τ(ℳ)`.

## Main definitions

* `ThreeGreedyDecomp S g`: bundled two-phase decomposition (`R`, `C`, `κ₁`, `a₀`, `ℳ`) of a
  length-3 greedy execution.
* `trailGraphM a₀ C`: the directed multigraph `ℳ` on alphabet `α` with edge set `C` and edge
  `e_P : a₀(P) → a_{e(P)+1}(P)`.

## Main results

* `exists_threeGreedyDecomp`: every `GreedyOutput S g` for a `3`-SCS instance admits a
  `ThreeGreedyDecomp S g`.
* `optLen_ge_card_add_tau_add_one`: Lemma 5.2 (`lem:opt-lower`).
* `ratio_lt_five_thirds_of_closed_ge_three`: Proposition 5.3.
* `two_mul_kappa1_le_kappa2_add_tau_M`: Lemma 5.4 (`lem:terminal-packing`).

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Sections 5.1–5.3.
-/

namespace Papers.arxiv_2608_20018

public section

variable {α : Type*}

/-! ### Spelling and letter-indexing lemmas for length-3 de Bruijn trails -/

/-- The length-2 prefix of `spellDeBruijnTrail P` is `P.head.take 2`. -/
theorem spellDeBruijnTrail_take_two {P : List (List α)} (hP : P ≠ [])
    (hlen : ∀ s ∈ P, s.length = 3)
    (hchain : P.IsChain (fun a b ↦ a.drop 1 = b.take 2)) :
    (spellDeBruijnTrail P).take 2 = (P.head hP).take 2 := by
  cases P with
  | nil => exact absurd rfl hP
  | cons s rest =>
    have hpref := spellDeBruijnTrail_isPrefix (k := 3) (by omega) hlen hchain
    obtain ⟨r, hr⟩ := hpref
    have hs3 : s.length = 3 := hlen s List.mem_cons_self
    rw [List.head_cons, ← hr, List.take_append_of_le_length (by omega)]

/-- The length-2 suffix of `spellDeBruijnTrail P` is `P.getLast.drop 1`. -/
theorem spellDeBruijnTrail_drop_last :
    ∀ {P : List (List α)} (hP : P ≠ []),
      (∀ s ∈ P, s.length = 3) →
      P.IsChain (fun a b ↦ a.drop 1 = b.take 2) →
      (spellDeBruijnTrail P).drop ((spellDeBruijnTrail P).length - 2) =
        (P.getLast hP).drop 1
  | [], hP, _, _ => absurd rfl hP
  | [s], _, hlen, _ => by
    have hs3 : s.length = 3 := hlen s List.mem_cons_self
    simp [spellDeBruijnTrail_singleton, hs3]
  | s :: t :: rest, _, hlen, hchain => by
    have hs3 : s.length = 3 := hlen s List.mem_cons_self
    cases s with
    | nil => simp at hs3
    | cons c cs =>
      have ih := spellDeBruijnTrail_drop_last (List.cons_ne_nil t rest)
        (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
        (List.isChain_cons_cons.mp hchain).2
      have hlen_tail : (spellDeBruijnTrail (t :: rest)).length = (t :: rest).length + 2 := by
        have := spellDeBruijnTrail_length (k := 3) (by omega) (List.cons_ne_nil t rest)
          (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
        omega
      simp only [spellDeBruijnTrail_cons_cons, List.length_cons,
        List.getLast_cons (List.cons_ne_nil t rest)]
      have hsub : (spellDeBruijnTrail (t :: rest)).length + 1 - 2 =
          ((spellDeBruijnTrail (t :: rest)).length - 2) + 1 := by omega
      rw [hsub, List.drop_succ_cons]
      exact ih

/-- Concatenating two de Bruijn trails whose junction matches overlaps their spelled strings by
`2`. -/
theorem spellDeBruijnTrail_append :
    ∀ {P Q : List (List α)}, P ≠ [] → Q ≠ [] →
      (∀ s ∈ P ++ Q, s.length = 3) →
      (P ++ Q).IsChain (fun a b ↦ a.drop 1 = b.take 2) →
      spellDeBruijnTrail (P ++ Q) = spellDeBruijnTrail P ++ (spellDeBruijnTrail Q).drop 2
  | [], _, hP, _, _, _ => absurd rfl hP
  | [s], Q, _, hQ, hlen, hchain => by
    have hs3 : s.length = 3 := hlen s (List.mem_append_left Q List.mem_cons_self)
    cases s with
    | nil => simp at hs3
    | cons c₀ cs =>
      cases cs with
      | nil => simp at hs3
      | cons c₁ cs' =>
        cases cs' with
        | nil => simp at hs3
        | cons c₂ cs'' =>
          cases cs'' with
          | cons _ _ => simp at hs3
          | nil =>
            cases Q with
            | nil => exact absurd rfl hQ
            | cons t rest =>
              have hst : [c₁, c₂] = t.take 2 := by
                simpa using (List.isChain_cons_cons.mp hchain).1
              have hQtake : (spellDeBruijnTrail (t :: rest)).take 2 = [c₁, c₂] := by
                rw [spellDeBruijnTrail_take_two (List.cons_ne_nil t rest)
                  (fun x hx ↦ hlen x (List.mem_append_right _ hx))
                  (List.isChain_cons_cons.mp hchain).2, List.head_cons, ← hst]
              have hQsplit : spellDeBruijnTrail (t :: rest) =
                  [c₁, c₂] ++ (spellDeBruijnTrail (t :: rest)).drop 2 := by
                rw [← hQtake, List.take_append_drop]
              rw [List.singleton_append, spellDeBruijnTrail_cons_cons, spellDeBruijnTrail_singleton,
                hQsplit]
              rfl
  | s :: t :: rest, Q, _, hQ, hlen, hchain => by
    have hs3 : s.length = 3 := hlen s (List.mem_append_left Q List.mem_cons_self)
    cases s with
    | nil => simp at hs3
    | cons c cs =>
      have ih := spellDeBruijnTrail_append (P := t :: rest) (Q := Q)
        (List.cons_ne_nil t rest) hQ
        (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
        (List.isChain_cons_cons.mp hchain).2
      simp only [List.cons_append, spellDeBruijnTrail_cons_cons] at ih ⊢
      rw [ih]

/-- Each 3-string `P[i]` in a length-3 de Bruijn trail consists of the three consecutive letters
`w[i], w[i + 1], w[i + 2]` of `w = spellDeBruijnTrail P`. -/
theorem trail_getElem_eq_triple :
    ∀ {P : List (List α)} (hlen : ∀ s ∈ P, s.length = 3),
      P.IsChain (fun a b ↦ a.drop 1 = b.take 2) →
      ∀ (i : ℕ) (hi : i < P.length),
      P[i] =
        [(spellDeBruijnTrail P)[i]'(by
            have := spellDeBruijnTrail_length (k := 3) (by omega)
              (List.ne_nil_of_length_pos (by omega)) hlen; omega),
         (spellDeBruijnTrail P)[i + 1]'(by
            have := spellDeBruijnTrail_length (k := 3) (by omega)
              (List.ne_nil_of_length_pos (by omega)) hlen; omega),
         (spellDeBruijnTrail P)[i + 2]'(by
            have := spellDeBruijnTrail_length (k := 3) (by omega)
              (List.ne_nil_of_length_pos (by omega)) hlen; omega)]
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [s], hlen, _, i, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hs3 : s.length = 3 := hlen s List.mem_cons_self
    cases s with
    | nil => simp at hs3
    | cons c₀ cs =>
      cases cs with
      | nil => simp at hs3
      | cons c₁ cs' =>
        cases cs' with
        | nil => simp at hs3
        | cons c₂ cs'' =>
          cases cs'' with
          | cons _ _ => simp at hs3
          | nil => simp [spellDeBruijnTrail_singleton]
  | s :: t :: rest, hlen, hchain, i, hi => by
    have hs3 : s.length = 3 := hlen s List.mem_cons_self
    cases s with
    | nil => simp at hs3
    | cons c₀ cs =>
      cases i with
      | zero =>
        have hpref := spellDeBruijnTrail_isPrefix (k := 3) (by omega) hlen hchain
        obtain ⟨r, hr⟩ := hpref
        cases cs with
        | nil => simp at hs3
        | cons c₁ cs' =>
          cases cs' with
          | nil => simp at hs3
          | cons c₂ cs'' =>
            cases cs'' with
            | cons _ _ => simp at hs3
            | nil =>
              simp only [List.getElem_cons_zero]
              have h0 : (spellDeBruijnTrail ([c₀, c₁, c₂] :: t :: rest))[0]'(by
                  rw [← hr]; simp) = c₀ := by simp [← hr]
              have h1 : (spellDeBruijnTrail ([c₀, c₁, c₂] :: t :: rest))[1]'(by
                  rw [← hr]; simp) = c₁ := by simp [← hr]
              have h2 : (spellDeBruijnTrail ([c₀, c₁, c₂] :: t :: rest))[2]'(by
                  rw [← hr]; simp) = c₂ := by simp [← hr]
              rw [h0, h1, h2]
      | succ j =>
        have hj : j < (t :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
        have ih := trail_getElem_eq_triple (P := t :: rest)
          (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))
          (List.isChain_cons_cons.mp hchain).2 j hj
        simp only [List.getElem_cons_succ, spellDeBruijnTrail_cons_cons]
        exact ih

/-! ### Monotonicity of maximum overlap and cardinality along `GREEDY` -/

/-- In a substring-free pool, one `GreedyStep` produces a new pool whose pairwise overlaps never
exceed the overlap of the pair just merged. -/
theorem overlap_le_of_greedyStep {T T' : Finset (List α)}
    (hfree : IsSubstringFree T)
    {p q : List α} (hp : p ∈ T) (hq : q ∈ T)
    (hmax : ∀ p' ∈ T, ∀ q' ∈ T, p' ≠ q' → overlap p' q' ≤ overlap p q)
    (hmem : ∀ x, x ∈ T' ↔ x = overlapMerge p q ∨ (x ∈ T ∧ x ≠ p ∧ x ≠ q)) :
    ∀ x ∈ T', ∀ y ∈ T', x ≠ y → overlap x y ≤ overlap p q := by
  have hfree' := isSubstringFree_iff.mp hfree
  intro x hx y hy hxy
  rcases (hmem x).mp hx with rfl | ⟨hxT, hxp, _⟩
  · rcases (hmem y).mp hy with rfl | ⟨hyT, _, hyq⟩
    · exact absurd rfl hxy
    · rw [overlap_overlapMerge_left (hfree' q hq y hyT (Ne.symm hyq))]
      exact hmax q hq y hyT (Ne.symm hyq)
  · rcases (hmem y).mp hy with rfl | ⟨hyT, _, _⟩
    · rw [overlap_overlapMerge_right (hfree' p hp x hxT (Ne.symm hxp))]
      exact hmax x hxT p hp hxp
    · exact hmax x hxT y hyT hxy

/-- Cardinality is non-increasing along any `GreedyReaches` execution from a substring-free pool. -/
theorem GreedyReaches.card_le {T U : Finset (List α)}
    (hfree : IsSubstringFree T) (hreach : GreedyReaches T U) : U.card ≤ T.card := by
  rw [greedyReaches_iff] at hreach
  induction hreach with
  | refl => exact le_rfl
  | @tail B C hAB hBC ih =>
    have hfreeB : IsSubstringFree B :=
      GreedyReaches.isSubstringFree hfree (greedyReaches_iff.mpr hAB)
    have hcard := (hBC.preserve_isSubstringFree hfreeB).2.1
    omega

/-- If every distinct pair in `T` has overlap `≤ d`, the same holds for every pool reachable from
`T` along `GREEDY` (assuming `T` is substring-free). -/
theorem GreedyReaches.overlap_le_preserved {T U : Finset (List α)} {d : ℕ}
    (hfree : IsSubstringFree T) (hreach : GreedyReaches T U)
    (hle : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → overlap x y ≤ d) :
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → overlap x y ≤ d := by
  rw [greedyReaches_iff] at hreach
  induction hreach with
  | refl => exact hle
  | @tail B C hAB hBC ih =>
    have hfreeB : IsSubstringFree B :=
      GreedyReaches.isSubstringFree hfree (greedyReaches_iff.mpr hAB)
    obtain ⟨p, hp, q, hq, hpq, hmax, hmem⟩ := greedyStep_iff.mp hBC
    intro x hx y hy hxy
    exact (overlap_le_of_greedyStep hfreeB hp hq hmax hmem x hx y hy hxy).trans
      (ih p hp q hq hpq)

/-- If every distinct pair in `T` has overlap `0`, then `GreedyReaches T U` preserves
`totalLength`. -/
theorem GreedyReaches.totalLength_eq_of_overlap_zero {T U : Finset (List α)}
    (hfree : IsSubstringFree T) (hreach : GreedyReaches T U)
    (hzero : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → overlap x y = 0) :
    totalLength U = totalLength T := by
  rw [greedyReaches_iff] at hreach
  induction hreach with
  | refl => rfl
  | @tail B C hAB hBC ih =>
    have hfreeB : IsSubstringFree B :=
      GreedyReaches.isSubstringFree hfree (greedyReaches_iff.mpr hAB)
    have hzeroB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → overlap x y = 0 := fun x hx y hy hxy ↦
      Nat.eq_zero_of_le_zero (GreedyReaches.overlap_le_preserved hfree
        (greedyReaches_iff.mpr hAB) (fun a ha b hb hab ↦ (hzero a ha b hb hab).le) x hx y hy hxy)
    obtain ⟨_, _, p, hp, q, hq, hpq, _, _, _, htot⟩ := hBC.preserve_isSubstringFree hfreeB
    rw [htot, hzeroB p hp q hq hpq, Nat.sub_zero, ih]

/-- For a substring-free pool `T` where all overlaps are `≤ 1`, any `GreedyReaches T U` splits at an
intermediate pool `R₁` where all remaining overlaps are `0`, with `totalLength U = totalLength T -
(T.card - R₁.card)` and `U.card ≤ R₁.card ≤ T.card`. -/
private theorem split_overlap_one_phase {T U : Finset (List α)}
    (hfree : IsSubstringFree T) (hreach : GreedyReaches T U)
    (hle1 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → overlap x y ≤ 1) :
    ∃ R₁ : Finset (List α),
      GreedyReaches T R₁ ∧ GreedyReaches R₁ U ∧
      U.card ≤ R₁.card ∧ R₁.card ≤ T.card ∧
      totalLength U + (T.card - R₁.card) = totalLength T := by
  rw [greedyReaches_iff] at hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨U, GreedyReaches.refl U, GreedyReaches.refl U, le_rfl, le_rfl, by simp⟩
  | @head A B hAB hBU ih =>
    obtain ⟨hfreeB, hcardB, p, hp, q, hq, hpq, hmax, _, _, htotB⟩ :=
      hAB.preserve_isSubstringFree hfree
    have hle1B : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → overlap x y ≤ 1 :=
      GreedyReaches.overlap_le_preserved hfree hAB.reaches hle1
    have hov_le : overlap p q ≤ 1 := hle1 p hp q hq hpq
    by_cases hov0 : overlap p q = 0
    · have hA0 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → overlap x y = 0 := fun x hx y hy hxy ↦
        Nat.eq_zero_of_le_zero ((hmax x hx y hy hxy).trans hov0.le)
      have hAU : GreedyReaches A U := hAB.reaches.trans (greedyReaches_iff.mpr hBU)
      have htotU : totalLength U = totalLength A :=
        GreedyReaches.totalLength_eq_of_overlap_zero hfree hAU hA0
      have hcard_le : U.card ≤ A.card := GreedyReaches.card_le hfree hAU
      exact ⟨A, GreedyReaches.refl A, hAU, hcard_le, le_rfl, by rw [htotU]; omega⟩
    · have hov1 : overlap p q = 1 := by omega
      obtain ⟨R₁, hBR₁, hR₁U, hUR₁, hR₁B, hlenB⟩ := ih hfreeB hle1B
      have htot_ge : 1 ≤ totalLength A := by
        have h1 : 1 ≤ p.length := by have := overlap_le_left p q; omega
        have hsum : p.length ≤ totalLength A := by
          rw [totalLength_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
        omega
      refine ⟨R₁, hAB.reaches.trans hBR₁, hR₁U, hUR₁, by omega, ?_⟩
      rw [htotB, hov1] at hlenB
      omega

/-! ### Phase-1 trail tracking and `ThreeGreedyDecomp` -/

/-- The character-endpoint directed multigraph `ℳ` associated with a trail cover `C` of `𝒢(S)`:
its edges are the trails `P ∈ C`, with `src P = first letter of spell(P)` and
`tgt P = last letter of spell(P)` (using fallback `a₀ : α` on empty lists). -/
def trailGraphM (a₀ : α) (C : Finset (List (List α))) : FinMultidigraph α (List (List α)) where
  edges := C
  src P := (spellDeBruijnTrail P).headD a₀
  tgt P := (spellDeBruijnTrail P).getLastD a₀

@[simp] theorem trailGraphM_edges (a₀ : α) (C : Finset (List (List α))) :
    (trailGraphM a₀ C).edges = C := by rfl

@[simp] theorem trailGraphM_src (a₀ : α) (C : Finset (List (List α))) (P : List (List α)) :
    (trailGraphM a₀ C).src P = (spellDeBruijnTrail P).headD a₀ := by rfl

@[simp] theorem trailGraphM_tgt (a₀ : α) (C : Finset (List (List α))) (P : List (List α)) :
    (trailGraphM a₀ C).tgt P = (spellDeBruijnTrail P).getLastD a₀ := by rfl

/-- Bundled two-phase decomposition of a `GreedyOutput S g` for a `3`-SCS instance `S`. -/
structure ThreeGreedyDecomp [DecidableEq α] (S : Finset (List α)) (g : List α) where
  /-- Intermediate pool `R` remaining immediately after all overlap-2 merges. -/
  R : Finset (List α)
  /-- Maximal trail cover `C` of `𝒢(S)` formed by the overlap-2 phase (`|C| = |R| = κ₂`). -/
  C : Finset (List (List α))
  /-- Number `κ₁` of strings remaining immediately after all overlap-1 merges. -/
  κ₁ : ℕ
  /-- Fallback alphabet symbol (taken from a string in `S`) for totalizing `headD`/`getLastD`. -/
  a₀ : α
  /-- `R` is reached from `S` by `GREEDY`. -/
  reaches_R : GreedyReaches S R
  /-- `g` is a greedy output from `R`. -/
  output_from_R : GreedyOutput R g
  /-- `C` is a maximal trail cover of `𝒢(S)`. -/
  maxTrailCover : (deBruijnSubgraph 3 S).IsMaximalTrailCover C
  /-- `R` is the exact image of `C` under `spellDeBruijnTrail`. -/
  R_eq_image : R = C.image spellDeBruijnTrail
  /-- `spellDeBruijnTrail` is injective on `C`. -/
  spell_injOn : Set.InjOn spellDeBruijnTrail (C : Set (List (List α)))
  /-- Every distinct pair in `R` has overlap at most `1`. -/
  overlap_R_le_one : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → overlap x y ≤ 1
  /-- `1 ≤ κ₁`. -/
  one_le_κ₁ : 1 ≤ κ₁
  /-- `κ₁ ≤ |C|`. -/
  κ₁_le_card : κ₁ ≤ C.card
  /-- Length formula `|g| = |S| + κ₁ + |C|`. -/
  length_eq : g.length = S.card + κ₁ + C.card

/-- The character-endpoint multigraph `ℳ` of a `ThreeGreedyDecomp`. -/
def ThreeGreedyDecomp.M [DecidableEq α] {S : Finset (List α)} {g : List α}
    (D : ThreeGreedyDecomp S g) : FinMultidigraph α (List (List α)) :=
  trailGraphM D.a₀ D.C

@[simp] theorem ThreeGreedyDecomp.M_edges [DecidableEq α] {S : Finset (List α)} {g : List α}
    (D : ThreeGreedyDecomp S g) : D.M.edges = D.C := by rfl

@[simp] theorem ThreeGreedyDecomp.M_src [DecidableEq α] {S : Finset (List α)} {g : List α}
    (D : ThreeGreedyDecomp S g) (P : List (List α)) :
    D.M.src P = (spellDeBruijnTrail P).headD D.a₀ := by rfl

@[simp] theorem ThreeGreedyDecomp.M_tgt [DecidableEq α] {S : Finset (List α)} {g : List α}
    (D : ThreeGreedyDecomp S g) (P : List (List α)) :
    D.M.tgt P = (spellDeBruijnTrail P).getLastD D.a₀ := by rfl

/-- Cardinality of `D.R` equals `D.C.card` (`κ₂`). -/
theorem ThreeGreedyDecomp.card_R [DecidableEq α] {S : Finset (List α)} {g : List α}
    (D : ThreeGreedyDecomp S g) : D.R.card = D.C.card := by
  rw [D.R_eq_image, Finset.card_image_of_injOn D.spell_injOn]

/-- Helper: total edge count across a trail cover of `𝒢(S)` equals `S.card`. -/
theorem sum_length_eq_card_of_isTrailCover {S : Finset (List α)}
    {C : Finset (List (List α))} (hcov : (deBruijnSubgraph 3 S).IsTrailCover C) :
    ∑ P ∈ C, P.length = S.card := by
  classical
  have hcov' := (deBruijnSubgraph 3 S).isTrailCover_iff.mp hcov
  have hcard_each : ∀ P ∈ C, P.length = P.toFinset.card := fun P hP ↦
    (List.toFinset_card_of_nodup ((deBruijnSubgraph 3 S).isTrail_iff.mp (hcov'.1 P hP)).2.1).symm
  rw [Finset.sum_congr rfl hcard_each, ← Finset.card_biUnion]
  · congr 1
    ext s
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨P, hPC, hsP⟩
      have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hcov'.1 P hPC)
      simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hsP
    · intro hs
      exact hcov'.2.2 s (by simpa [deBruijnSubgraph_edges] using hs)
  · intro P hP Q hQ hPQ
    change Disjoint P.toFinset Q.toFinset
    rw [Finset.disjoint_left]
    intro s hsP hsQ
    exact hcov'.2.1 P hP Q hQ hPQ (List.mem_toFinset.mp hsP) (List.mem_toFinset.mp hsQ)

/-- Total length of `D.R` equals `S.card + 2 * D.C.card`. -/
theorem ThreeGreedyDecomp.totalLength_R [DecidableEq α] {S : Finset (List α)} {g : List α}
    (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g) :
    totalLength D.R = S.card + 2 * D.C.card := by
  have hcov := ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).1
  have hcov' := (deBruijnSubgraph 3 S).isTrailCover_iff.mp hcov
  rw [D.R_eq_image, totalLength_eq_sum, Finset.sum_image (fun P hP Q hQ ↦ D.spell_injOn hP hQ)]
  have hlen_each : ∀ P ∈ D.C, (spellDeBruijnTrail P).length = P.length + 2 := by
    intro P hP
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hcov'.1 P hP)
    have := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
      (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hs))
    omega
  rw [Finset.sum_congr rfl hlen_each, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    sum_length_eq_card_of_isTrailCover hcov]
  omega

/-- Helper: a trail cover `C` whose spelled strings all have pairwise overlap `≤ 1` is maximal. -/
private theorem isMaximalTrailCover_of_overlap_le_one [DecidableEq α] {S : Finset (List α)}
    (hS : IsKInstance 3 S) {C : Finset (List (List α))} {A : Finset (List α)}
    (hC : (deBruijnSubgraph 3 S).IsTrailCover C)
    (hAeq : A = C.image spellDeBruijnTrail)
    (hinj : Set.InjOn spellDeBruijnTrail (C : Set (List (List α))))
    (hA1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → overlap x y ≤ 1) :
    (deBruijnSubgraph 3 S).IsMaximalTrailCover C := by
  rw [(deBruijnSubgraph 3 S).isMaximalTrailCover_iff]
  refine ⟨hC, fun P hP Q hQ hPQ v hPend hQstart ↦ ?_⟩
  have hC' := (deBruijnSubgraph 3 S).isTrailCover_iff.mp hC
  have hPtr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hC'.1 P hP)
  have hQtr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hC'.1 Q hQ)
  simp only [deBruijnSubgraph_edges, deBruijnSubgraph_src, deBruijnSubgraph_tgt] at hPtr hQtr
  have hpA : spellDeBruijnTrail P ∈ A := hAeq ▸ Finset.mem_image_of_mem _ hP
  have hqA : spellDeBruijnTrail Q ∈ A := hAeq ▸ Finset.mem_image_of_mem _ hQ
  have hpq_ne : spellDeBruijnTrail P ≠ spellDeBruijnTrail Q := fun h ↦ hPQ (hinj hP hQ h)
  have hPlen : (spellDeBruijnTrail P).length = P.length + 2 := by
    have := spellDeBruijnTrail_length (k := 3) (by omega) hPtr.1
      (fun s hs ↦ hS.length_eq (hPtr.2.2.1 s hs)); omega
  have hQlen : (spellDeBruijnTrail Q).length = Q.length + 2 := by
    have := spellDeBruijnTrail_length (k := 3) (by omega) hQtr.1
      (fun s hs ↦ hS.length_eq (hQtr.2.2.1 s hs)); omega
  obtain ⟨eP, heP_last, heP_tgt⟩ := (deBruijnSubgraph 3 S).isTrailEnd_iff.mp hPend
  obtain ⟨eQ, heQ_head, heQ_src⟩ := (deBruijnSubgraph 3 S).isTrailStart_iff.mp hQstart
  simp only [deBruijnSubgraph_tgt, deBruijnSubgraph_src] at heP_tgt heQ_src
  rw [List.getLast?_eq_some_getLast hPtr.1, Option.some.injEq] at heP_last
  rw [List.head?_eq_some_head hQtr.1, Option.some.injEq] at heQ_head
  have hov2 : HasOverlap (spellDeBruijnTrail P) (spellDeBruijnTrail Q) 2 := by
    rw [hasOverlap_iff]
    refine ⟨by omega, by omega, ?_⟩
    rw [spellDeBruijnTrail_drop_last hPtr.1 (fun s hs ↦ hS.length_eq (hPtr.2.2.1 s hs)) hPtr.2.2.2,
      spellDeBruijnTrail_take_two hQtr.1 (fun s hs ↦ hS.length_eq (hQtr.2.2.1 s hs)) hQtr.2.2.2,
      heP_last, heQ_head, heP_tgt, heQ_src]
  have hle := hA1 _ hpA _ hqA hpq_ne
  have hge := le_overlap_of_hasOverlap hov2
  omega

/-- Inductive helper splitting `GreedyReaches T U` into overlap-2 merges (tracked by a trail cover
`C` of `𝒢(S)`) followed by a pool `R` where all overlaps are `≤ 1`. -/
private theorem split_overlap_two_phase [DecidableEq α] {S : Finset (List α)}
    (hS : IsKInstance 3 S) :
    ∀ {T U : Finset (List α)},
      GreedyReaches S T → GreedyReaches T U →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → overlap x y ≤ 1) →
      ∀ (C : Finset (List (List α))),
        (deBruijnSubgraph 3 S).IsTrailCover C →
        T = C.image spellDeBruijnTrail →
        Set.InjOn spellDeBruijnTrail (C : Set (List (List α))) →
        ∃ R C',
          GreedyReaches T R ∧ GreedyReaches R U ∧
          (deBruijnSubgraph 3 S).IsMaximalTrailCover C' ∧
          R = C'.image spellDeBruijnTrail ∧
          Set.InjOn spellDeBruijnTrail (C' : Set (List (List α))) ∧
          (∀ x ∈ R, ∀ y ∈ R, x ≠ y → overlap x y ≤ 1) := by
  intro T U hST hTU hU1
  rw [greedyReaches_iff] at hTU
  induction hTU using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro C hC hTeq hinj
    exact ⟨U, C, GreedyReaches.refl U, GreedyReaches.refl U,
      isMaximalTrailCover_of_overlap_le_one hS hC hTeq hinj hU1, hTeq, hinj, hU1⟩
  | @head A B hAB hBU ih =>
    intro C hC hAeq hinj
    have hfreeA : IsSubstringFree A := hST.isSubstringFree hS.isSubstringFree
    obtain ⟨_, _, p, hp, q, hq, hpq, hmax, hmem, hm_not_A, _⟩ := hAB.preserve_isSubstringFree hfreeA
    have hov_le2 : overlap p q ≤ 2 :=
      ((endpoint_inheritance (by omega) hS hST).2 p hp q hq hpq).2.2
    by_cases hov1 : overlap p q ≤ 1
    · have hA1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → overlap x y ≤ 1 := fun x hx y hy hxy ↦
        (hmax x hx y hy hxy).trans hov1
      exact ⟨A, C, GreedyReaches.refl A, hAB.reaches.trans (greedyReaches_iff.mpr hBU),
        isMaximalTrailCover_of_overlap_le_one hS hC hAeq hinj hA1, hAeq, hinj, hA1⟩
    · have hov2 : overlap p q = 2 := by omega
      rw [hAeq] at hp hq
      obtain ⟨P, hPC, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨Q, hQC, rfl⟩ := Finset.mem_image.mp hq
      have hPQ : P ≠ Q := fun h ↦ hpq (by rw [h])
      have hC' := (deBruijnSubgraph 3 S).isTrailCover_iff.mp hC
      have hPtr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hC'.1 P hPC)
      have hQtr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hC'.1 Q hQC)
      simp only [deBruijnSubgraph_edges, deBruijnSubgraph_src, deBruijnSubgraph_tgt] at hPtr hQtr
      have hlenP : ∀ s ∈ P, s.length = 3 := fun s hs ↦ hS.length_eq (hPtr.2.2.1 s hs)
      have hlenQ : ∀ s ∈ Q, s.length = 3 := fun s hs ↦ hS.length_eq (hQtr.2.2.1 s hs)
      have hjoin : (P.getLast hPtr.1).drop 1 = (Q.head hQtr.1).take 2 := by
        have hov := (hasOverlap_iff _ _ _).mp (hasOverlap_overlap (spellDeBruijnTrail P)
          (spellDeBruijnTrail Q))
        rw [hov2] at hov
        rw [← spellDeBruijnTrail_drop_last hPtr.1 hlenP hPtr.2.2.2,
          ← spellDeBruijnTrail_take_two hQtr.1 hlenQ hQtr.2.2.2]
        exact hov.2.2
      have hPQ_chain : (P ++ Q).IsChain (fun a b ↦ a.drop 1 = b.take 2) :=
        List.IsChain.append hPtr.2.2.2 hQtr.2.2.2 fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast hPtr.1] at hx
          rw [List.head?_eq_some_head hQtr.1] at hy
          injection hx with hx; injection hy with hy
          rw [← hx, ← hy]
          exact hjoin
      have hPQ_tr : (deBruijnSubgraph 3 S).IsTrail (P ++ Q) := by
        rw [(deBruijnSubgraph 3 S).isTrail_iff]
        simp only [deBruijnSubgraph_edges, deBruijnSubgraph_src, deBruijnSubgraph_tgt]
        refine ⟨by simp [hPtr.1], ?_, ?_, hPQ_chain⟩
        · rw [List.nodup_append]
          exact ⟨hPtr.2.1, hQtr.2.1, fun x hxP y hyQ hxy ↦
            hC'.2.1 P hPC Q hQC hPQ hxP (hxy ▸ hyQ)⟩
        · intro s hs
          rcases List.mem_append.mp hs with hsP | hsQ
          · exact hPtr.2.2.1 s hsP
          · exact hQtr.2.2.1 s hsQ
      have hspell_PQ : spellDeBruijnTrail (P ++ Q) =
          overlapMerge (spellDeBruijnTrail P) (spellDeBruijnTrail Q) := by
        rw [overlapMerge_eq_append_drop, hov2]
        exact spellDeBruijnTrail_append hPtr.1 hQtr.1
          (fun s hs ↦ (List.mem_append.mp hs).elim (hlenP s) (hlenQ s)) hPQ_chain
      let C₁ : Finset (List (List α)) := insert (P ++ Q) ((C.erase P).erase Q)
      have hC₁ : (deBruijnSubgraph 3 S).IsTrailCover C₁ := by
        rw [(deBruijnSubgraph 3 S).isTrailCover_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro T hT
          simp only [C₁, Finset.mem_insert, Finset.mem_erase] at hT
          rcases hT with rfl | ⟨_, _, hTC⟩
          · exact hPQ_tr
          · exact hC'.1 T hTC
        · intro T₁ hT₁ T₂ hT₂ hne s hs₁ hs₂
          simp only [C₁, Finset.mem_insert, Finset.mem_erase] at hT₁ hT₂
          rcases hT₁ with rfl | ⟨hT₁Q, hT₁P, hT₁C⟩
          · rcases hT₂ with rfl | ⟨hT₂Q, hT₂P, hT₂C⟩
            · exact hne rfl
            · rcases List.mem_append.mp hs₁ with hsP | hsQ
              · exact hC'.2.1 P hPC T₂ hT₂C (Ne.symm hT₂P) hsP hs₂
              · exact hC'.2.1 Q hQC T₂ hT₂C (Ne.symm hT₂Q) hsQ hs₂
          · rcases hT₂ with rfl | ⟨_, _, hT₂C⟩
            · rcases List.mem_append.mp hs₂ with hsP | hsQ
              · exact hC'.2.1 T₁ hT₁C P hPC hT₁P hs₁ hsP
              · exact hC'.2.1 T₁ hT₁C Q hQC hT₁Q hs₁ hsQ
            · exact hC'.2.1 T₁ hT₁C T₂ hT₂C hne hs₁ hs₂
        · intro s hs
          obtain ⟨T, hTC, hsT⟩ := hC'.2.2 s hs
          by_cases hTP : T = P
          · exact ⟨P ++ Q, Finset.mem_insert_self _ _, List.mem_append_left Q (hTP ▸ hsT)⟩
          · by_cases hTQ : T = Q
            · exact ⟨P ++ Q, Finset.mem_insert_self _ _, List.mem_append_right P (hTQ ▸ hsT)⟩
            · exact ⟨T, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hTQ, Finset.mem_erase.mpr ⟨hTP, hTC⟩⟩), hsT⟩
      have hBeq : B = C₁.image spellDeBruijnTrail := by
        ext x
        rw [hmem, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨hxA, hxP, hxQ⟩)
          · exact ⟨P ++ Q, Finset.mem_insert_self _ _, hspell_PQ⟩
          · rw [hAeq] at hxA
            obtain ⟨T, hTC, rfl⟩ := Finset.mem_image.mp hxA
            refine ⟨T, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h ↦ hxQ (by rw [h]), Finset.mem_erase.mpr ⟨fun h ↦ hxP (by rw [h]), hTC⟩⟩), rfl⟩
        · rintro ⟨T, hT, rfl⟩
          simp only [C₁, Finset.mem_insert, Finset.mem_erase] at hT
          rcases hT with rfl | ⟨hTQ, hTP, hTC⟩
          · exact Or.inl hspell_PQ
          · exact Or.inr ⟨hAeq ▸ Finset.mem_image_of_mem _ hTC,
              fun h ↦ hTP (hinj hTC hPC h), fun h ↦ hTQ (hinj hTC hQC h)⟩
      have hinj₁ : Set.InjOn spellDeBruijnTrail (C₁ : Set (List (List α))) := by
        intro T₁ hT₁ T₂ hT₂ heq
        simp only [C₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hT₁ hT₂
        rcases hT₁ with rfl | ⟨_, _, hT₁C⟩
        · rcases hT₂ with rfl | ⟨_, _, hT₂C⟩
          · rfl
          · exfalso
            have : overlapMerge (spellDeBruijnTrail P) (spellDeBruijnTrail Q) ∈ A := by
              rw [← hspell_PQ, heq, hAeq]
              exact Finset.mem_image_of_mem _ hT₂C
            exact hm_not_A this
        · rcases hT₂ with rfl | ⟨_, _, hT₂C⟩
          · exfalso
            have : overlapMerge (spellDeBruijnTrail P) (spellDeBruijnTrail Q) ∈ A := by
              rw [← hspell_PQ, ← heq, hAeq]
              exact Finset.mem_image_of_mem _ hT₁C
            exact hm_not_A this
          · exact hinj hT₁C hT₂C heq
      obtain ⟨R, C', hBR, hRU, hmaxC', hReq, hinj', hR1⟩ :=
        ih (hST.trans hAB.reaches) C₁ hC₁ hBeq hinj₁
      exact ⟨R, C', hAB.reaches.trans hBR, hRU, hmaxC', hReq, hinj', hR1⟩

/-- Every `GreedyOutput S g` for a `3`-SCS instance `S` admits a two-phase decomposition
`ThreeGreedyDecomp S g`. -/
theorem exists_threeGreedyDecomp [DecidableEq α] {S : Finset (List α)} {g : List α}
    (hS : IsKInstance 3 S) (hg : GreedyOutput S g) :
    Nonempty (ThreeGreedyDecomp S g) := by
  have hreach : GreedyReaches S {g} := greedyOutput_iff.mp hg
  let C₀ : Finset (List (List α)) := S.image (fun s ↦ [s])
  have hC₀ : (deBruijnSubgraph 3 S).IsTrailCover C₀ := by
    rw [(deBruijnSubgraph 3 S).isTrailCover_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hP
      exact (deBruijnSubgraph 3 S).isTrail_singleton (by simpa [deBruijnSubgraph_edges] using hs)
    · intro P hP Q hQ hPQ s hsP hsQ
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hQ
      rw [List.mem_singleton] at hsP hsQ
      exact hPQ (by rw [← hsP, hsQ])
    · intro s hs
      rw [deBruijnSubgraph_edges] at hs
      exact ⟨[s], Finset.mem_image_of_mem _ hs, List.mem_singleton.mpr rfl⟩
  have hSeq : S = C₀.image spellDeBruijnTrail := by
    ext s
    simp only [C₀, Finset.mem_image]
    constructor
    · intro hs; exact ⟨[s], ⟨s, hs, rfl⟩, spellDeBruijnTrail_singleton s⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa [spellDeBruijnTrail_singleton] using ht
  have hinj₀ : Set.InjOn spellDeBruijnTrail (C₀ : Set (List (List α))) := by
    intro P hP Q hQ heq
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hQ
    simp only [spellDeBruijnTrail_singleton] at heq
    rw [heq]
  have hU1 : ∀ x ∈ ({g} : Finset (List α)), ∀ y ∈ ({g} : Finset (List α)), x ≠ y →
      overlap x y ≤ 1 := fun x hx y hy hxy ↦
    absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  obtain ⟨R, C, hSR, hRg, hmaxC, hReq, hinj, hR1⟩ :=
    split_overlap_two_phase hS (GreedyReaches.refl S) hreach hU1 C₀ hC₀ hSeq hinj₀
  have hfreeR : IsSubstringFree R := hSR.isSubstringFree hS.isSubstringFree
  obtain ⟨R₁, _, _, h1_le, hR₁_le, hlen_eq⟩ := split_overlap_one_phase hfreeR hRg hR1
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  have hs₀_len : s₀.length = 3 := hS.length_eq hs₀
  let a₀ : α := s₀[0]'(by omega)
  have hR_card : R.card = C.card := by rw [hReq, Finset.card_image_of_injOn hinj]
  have hcov := ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp hmaxC).1
  have hcov' := (deBruijnSubgraph 3 S).isTrailCover_iff.mp hcov
  have htotR : totalLength R = S.card + 2 * C.card := by
    rw [hReq, totalLength_eq_sum, Finset.sum_image (fun P hP Q hQ ↦ hinj hP hQ)]
    have hlen_each : ∀ P ∈ C, (spellDeBruijnTrail P).length = P.length + 2 := by
      intro P hP
      have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hcov'.1 P hP)
      have := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
        (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hs))
      omega
    rw [Finset.sum_congr rfl hlen_each, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      sum_length_eq_card_of_isTrailCover hcov]
    omega
  have hglen : g.length = S.card + R₁.card + C.card := by
    rw [totalLength_singleton] at hlen_eq
    omega
  exact ⟨{
    R := R
    C := C
    κ₁ := R₁.card
    a₀ := a₀
    reaches_R := hSR
    output_from_R := greedyOutput_iff.mpr hRg
    maxTrailCover := hmaxC
    R_eq_image := hReq
    spell_injOn := hinj
    overlap_R_le_one := hR1
    one_le_κ₁ := by simpa using h1_le
    κ₁_le_card := hR_card ▸ hR₁_le
    length_eq := hglen
  }⟩

/-! ### Lemma 5.2 (`lem:opt-lower`) -/

/-- Splitting a list of `3`-strings sorted by strictly increasing starting positions in `w`
at every consecutive jump `> 1` yields a trail cover of `𝒢(S)` of size `1 + (# jumps > 1)`. -/
private theorem exists_trailCover_of_sorted_occurrences
    {S : Finset (List α)} {w : List α} :
    ∀ (L : List (List α)) (p : List α → ℕ) (hL : L ≠ []),
      L.Nodup → (∀ s ∈ L, s ∈ S) →
      (∀ s ∈ L, s.length = 3) →
      (∀ s ∈ L, p s + 3 ≤ w.length ∧ substr 3 w (p s) = s) →
      L.IsChain (fun a b ↦ p a < p b) →
      ∃ C : Finset (List (List α)),
        (∀ P ∈ C, (deBruijnSubgraph 3 S).IsTrail P) ∧
        (∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → P.Disjoint Q) ∧
        (∀ s ∈ L, ∃ P ∈ C, s ∈ P) ∧
        (∀ P ∈ C, ∀ s ∈ P, s ∈ L) ∧
        (∃ P₀ ∈ C, P₀.head? = some (L.head hL)) ∧
        L.length + C.card + 1 ≤ p (L.getLast hL) - p (L.head hL) + 3 := by
  classical
  intro L p
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hnd hsub hlen hpos hlt
    cases rest with
    | nil =>
      refine ⟨{[a]}, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro P hP
        rw [Finset.mem_singleton.mp hP]
        exact (deBruijnSubgraph 3 S).isTrail_singleton
          (by simpa [deBruijnSubgraph_edges] using hsub a List.mem_cons_self)
      · intro P hP Q hQ hPQ
        rw [Finset.mem_singleton.mp hP, Finset.mem_singleton.mp hQ] at hPQ
        exact absurd rfl hPQ
      · intro s hs
        exact ⟨[a], Finset.mem_singleton_self _, hs⟩
      · intro P hP s hs
        rw [Finset.mem_singleton.mp hP] at hs
        exact hs
      · exact ⟨[a], Finset.mem_singleton_self _, rfl⟩
      · simp
    | cons b bs =>
      have hab_lt : p a < p b := (List.isChain_cons_cons.mp hlt).1
      have hrest_lt : (b :: bs).IsChain (fun x y ↦ p x < p y) := (List.isChain_cons_cons.mp hlt).2
      have ha_not_rest : a ∉ b :: bs := (List.nodup_cons.mp hnd).1
      obtain ⟨C, hCtr, hCdisj, hCcov, hCsub, ⟨P₀, hP₀C, hP₀hd⟩, hCineq⟩ :=
        ih (List.cons_ne_nil b bs) (List.nodup_cons.mp hnd).2
          (fun x hx ↦ hsub x (List.mem_cons_of_mem a hx))
          (fun x hx ↦ hlen x (List.mem_cons_of_mem a hx))
          (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
          hrest_lt
      have hmono : ∀ x ∈ b :: bs, p b ≤ p x := by
        have htrans : ∀ (M : List (List α)) (x₀ : List α),
            (x₀ :: M).IsChain (fun u v ↦ p u < p v) → ∀ x ∈ x₀ :: M, p x₀ ≤ p x := by
          intro M
          induction M with
          | nil => intro x₀ _ x hx; rw [List.mem_singleton.mp hx]
          | cons y ys ihM =>
            intro x₀ hch x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact (Nat.le_of_lt (List.isChain_cons_cons.mp hch).1).trans
                (ihM y (List.isChain_cons_cons.mp hch).2 x hx')
        exact htrans bs b hrest_lt
      have hlast_ge : p b ≤ p ((b :: bs).getLast (List.cons_ne_nil b bs)) :=
        hmono _ (List.getLast_mem (List.cons_ne_nil b bs))
      have ha_not_in_C : ∀ P ∈ C, a ∉ P := fun P hP haP ↦ ha_not_rest (hCsub P hP a haP)
      by_cases hstep1 : p b = p a + 1
      · have hP₀tr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hCtr P₀ hP₀C)
        cases P₀ with
        | nil => exact absurd rfl hP₀tr.1
        | cons x₀ xs₀ =>
          simp only [List.head?_cons, List.head_cons, Option.some.injEq] at hP₀hd
          subst x₀
          have hab_ov : a.drop 1 = b.take 2 := by
            have hpa := hpos a List.mem_cons_self
            have hpb := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
            rw [← hpa.2, ← hpb.2]
            apply List.ext_getElem
            · rw [List.length_drop, List.length_take, substr_length hpa.1, substr_length hpb.1]
              rfl
            · intro j hj1 hj2
              rw [List.length_drop, substr_length hpa.1] at hj1
              simp only [List.getElem_drop, List.getElem_take, substr_eq_take_drop, hstep1]
              congr 1; omega
          have haP₀_tr : (deBruijnSubgraph 3 S).IsTrail (a :: b :: xs₀) := by
            rw [(deBruijnSubgraph 3 S).isTrail_iff]
            simp only [deBruijnSubgraph_edges, deBruijnSubgraph_src,
              deBruijnSubgraph_tgt] at hP₀tr ⊢
            refine ⟨List.cons_ne_nil _ _,
              List.nodup_cons.mpr ⟨ha_not_in_C (b :: xs₀) hP₀C, hP₀tr.2.1⟩, ?_, ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact hsub s List.mem_cons_self
              · exact hP₀tr.2.2.1 s hs'
            · rw [List.isChain_cons_cons]
              exact ⟨hab_ov, hP₀tr.2.2.2⟩
          let C' := insert (a :: b :: xs₀) (C.erase (b :: xs₀))
          have hcard' : C'.card ≤ C.card := by
            have hnot : a :: b :: xs₀ ∉ C.erase (b :: xs₀) := fun hm ↦
              ha_not_in_C (a :: b :: xs₀) (Finset.mem_of_mem_erase hm) List.mem_cons_self
            rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hP₀C]
            have hposC : 0 < C.card := Finset.card_pos.mpr ⟨b :: xs₀, hP₀C⟩
            omega
          refine ⟨C', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro P hP
            simp only [C', Finset.mem_insert, Finset.mem_erase] at hP
            rcases hP with rfl | ⟨_, hPC⟩
            · exact haP₀_tr
            · exact hCtr P hPC
          · intro P hP Q hQ hPQ e heP heQ
            simp only [C', Finset.mem_insert, Finset.mem_erase] at hP hQ
            rcases hP with rfl | ⟨hPne, hPC⟩
            · rcases hQ with rfl | ⟨hQne, hQC⟩
              · exact hPQ rfl
              · rcases List.mem_cons.mp heP with rfl | heP'
                · exact ha_not_in_C Q hQC heQ
                · exact hCdisj (b :: xs₀) hP₀C Q hQC (Ne.symm hQne) heP' heQ
            · rcases hQ with rfl | ⟨_, hQC⟩
              · rcases List.mem_cons.mp heQ with rfl | heQ'
                · exact ha_not_in_C P hPC heP
                · exact hCdisj P hPC (b :: xs₀) hP₀C hPne heP heQ'
              · exact hCdisj P hPC Q hQC hPQ heP heQ
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨s :: b :: xs₀, Finset.mem_insert_self _ _, List.mem_cons_self⟩
            · obtain ⟨P, hPC, hsP⟩ := hCcov s hs'
              by_cases hPe : P = b :: xs₀
              · exact ⟨a :: b :: xs₀, Finset.mem_insert_self _ _,
                  List.mem_cons_of_mem a (hPe ▸ hsP)⟩
              · exact ⟨P, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hPe, hPC⟩), hsP⟩
          · intro P hP s hs
            simp only [C', Finset.mem_insert, Finset.mem_erase] at hP
            rcases hP with rfl | ⟨_, hPC⟩
            · rcases List.mem_cons.mp hs with rfl | hs'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (hCsub (b :: xs₀) hP₀C s hs')
            · exact List.mem_cons_of_mem a (hCsub P hPC s hs)
          · exact ⟨a :: b :: xs₀, Finset.mem_insert_self _ _, rfl⟩
          · simp only [List.length_cons, List.head_cons,
              List.getLast_cons (List.cons_ne_nil b bs)] at hCineq ⊢
            omega
      · have hgap : p a + 2 ≤ p b := by omega
        let C' := insert [a] C
        have ha_fresh : [a] ∉ C := fun hm ↦ ha_not_in_C [a] hm List.mem_cons_self
        have hcard' : C'.card = C.card + 1 := Finset.card_insert_of_notMem ha_fresh
        refine ⟨C', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro P hP
          rcases Finset.mem_insert.mp hP with rfl | hPC
          · exact (deBruijnSubgraph 3 S).isTrail_singleton
              (by simpa [deBruijnSubgraph_edges] using hsub a List.mem_cons_self)
          · exact hCtr P hPC
        · intro P hP Q hQ hPQ e heP heQ
          rcases Finset.mem_insert.mp hP with rfl | hPC
          · rcases Finset.mem_insert.mp hQ with rfl | hQC
            · exact hPQ rfl
            · rw [List.mem_singleton.mp heP] at heQ
              exact ha_not_in_C Q hQC heQ
          · rcases Finset.mem_insert.mp hQ with rfl | hQC
            · rw [List.mem_singleton.mp heQ] at heP
              exact ha_not_in_C P hPC heP
            · exact hCdisj P hPC Q hQC hPQ heP heQ
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨[s], Finset.mem_insert_self _ _, List.mem_singleton.mpr rfl⟩
          · obtain ⟨P, hPC, hsP⟩ := hCcov s hs'
            exact ⟨P, Finset.mem_insert_of_mem hPC, hsP⟩
        · intro P hP s hs
          rcases Finset.mem_insert.mp hP with rfl | hPC
          · rw [List.mem_singleton.mp hs]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hCsub P hPC s hs)
        · exact ⟨[a], Finset.mem_insert_self _ _, rfl⟩
        · rw [hcard']
          simp only [List.length_cons, List.head_cons,
            List.getLast_cons (List.cons_ne_nil b bs)] at hCineq ⊢
          omega

/-- **Lemma 5.2 (`lem:opt-lower`)**: for any `3`-SCS instance `S`,
`OPT(S) ≥ |S| + τ(𝒢(S)) + 1`. -/
theorem optLen_ge_card_add_tau_add_one {S : Finset (List α)}
    (hS : IsKInstance 3 S) :
    S.card + (deBruijnSubgraph 3 S).trailCoverNum + 1 ≤ optLen S := by
  classical
  obtain ⟨w, hw, hw_len⟩ := exists_isCommonSuperstring_optLen S
  have hex : ∀ s : List α, s ∈ S → ∃ i : ℕ, i + 3 ≤ w.length ∧ substr 3 w i = s := fun s hs ↦
    (isInfix_iff_exists_substr (hS.length_eq hs)).mp ((isCommonSuperstring_iff.mp hw) s hs)
  let p : List α → ℕ := fun s ↦ if h : s ∈ S then Classical.choose (hex s h) else 0
  have hp_spec : ∀ s ∈ S, p s + 3 ≤ w.length ∧ substr 3 w (p s) = s := by
    intro s hs
    simp only [p, hs, ↓reduceDIte]
    exact Classical.choose_spec (hex s hs)
  have hp_inj : Set.InjOn p (S : Set (List α)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [← (hp_spec s₁ hs₁).2, ← (hp_spec s₂ hs₂).2, heq]
  let Pset : Finset ℕ := S.image p
  let inv : ℕ → List α := fun i ↦ substr 3 w i
  let L : List (List α) := (Pset.sort (· ≤ ·)).map inv
  have hPset_sorted : (Pset.sort (· ≤ ·)).IsChain (· < ·) := by
    have hle := Finset.pairwise_sort Pset (· ≤ ·)
    have hnd := Pset.sort_nodup (· ≤ ·)
    rw [List.isChain_iff_pairwise]
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun h ↦ absurd h (List.pairwise_iff_getElem.mp hnd i j hi hj hij))
  have hL_len : L.length = S.card := by
    simp only [L, List.length_map, Finset.length_sort, Pset, Finset.card_image_of_injOn hp_inj]
  have hL_ne : L ≠ [] := by
    intro h
    have : S.card = 0 := by rw [← hL_len, h]; rfl
    exact absurd (Finset.card_eq_zero.mp this) hS.nonempty.ne_empty
  have hinv_mem : ∀ i ∈ Pset, inv i ∈ S ∧ p (inv i) = i := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
    have heq : inv (p s) = s := (hp_spec s hs).2
    exact ⟨heq.symm ▸ hs, congrArg p heq⟩
  have hL_mem : ∀ s, s ∈ L ↔ s ∈ S := by
    intro s
    simp only [L, List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (hinv_mem i hi).1
    · intro hs; exact ⟨p s, Finset.mem_image_of_mem p hs, (hp_spec s hs).2⟩
  have hL_nd : L.Nodup := by
    simp only [L]
    rw [List.nodup_map_iff_inj_on (Pset.sort_nodup (· ≤ ·))]
    intro i hi j hj heq
    rw [Finset.mem_sort] at hi hj
    rw [← (hinv_mem i hi).2, ← (hinv_mem j hj).2, heq]
  have hL_chain : L.IsChain (fun a b ↦ p a < p b) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk' : k + 1 < (Pset.sort (· ≤ ·)).length := by simpa [L] using hk
    have hP_lt := List.isChain_iff_getElem.mp hPset_sorted k hk'
    simp only [L, List.getElem_map]
    have hi1 : (Pset.sort (· ≤ ·))[k]'(by omega) ∈ Pset :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hi2 : (Pset.sort (· ≤ ·))[k + 1]'hk' ∈ Pset :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    rw [(hinv_mem _ hi1).2, (hinv_mem _ hi2).2]
    exact hP_lt
  obtain ⟨C, hCtr, hCdisj, hCcov, _, _, hCineq⟩ :=
    exists_trailCover_of_sorted_occurrences L p hL_ne hL_nd
      (fun s hs ↦ (hL_mem s).mp hs)
      (fun s hs ↦ hS.length_eq ((hL_mem s).mp hs))
      (fun s hs ↦ hp_spec s ((hL_mem s).mp hs))
      hL_chain
  have hC_cov : (deBruijnSubgraph 3 S).IsTrailCover C := by
    rw [(deBruijnSubgraph 3 S).isTrailCover_iff]
    exact ⟨hCtr, hCdisj, fun s hs ↦
      hCcov s ((hL_mem s).mpr (by simpa [deBruijnSubgraph_edges] using hs))⟩
  have htau : (deBruijnSubgraph 3 S).trailCoverNum ≤ C.card :=
    (deBruijnSubgraph 3 S).trailCoverNum_le_card hC_cov
  have hlast_le : p (L.getLast hL_ne) + 3 ≤ w.length :=
    (hp_spec _ ((hL_mem _).mp (List.getLast_mem hL_ne))).1
  rw [← hw_len, ← hL_len]
  omega

/-! ### Proposition 5.3 -/

/-- **Proposition 5.3**: if every closed trail in `D.C` has at least `3` edges, then
`|g| / OPT(S) < 5 / 3`. -/
theorem ratio_lt_five_thirds_of_closed_ge_three [DecidableEq α]
    {S : Finset (List α)} {g : List α} (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g)
    (hclosed : ∀ P ∈ D.C, (deBruijnSubgraph 3 S).IsClosedTrail P → 3 ≤ P.length) :
    (g.length : ℝ) / (optLen S : ℝ) < 5 / 3 := by
  classical
  set G := deBruijnSubgraph 3 S
  have hcov := (G.isMaximalTrailCover_iff.mp D.maxTrailCover).1
  have hcov' := G.isTrailCover_iff.mp hcov
  let C_cl := D.C.filter fun P ↦ G.IsClosedTrail P
  have hdisj : Disjoint (G.openTrails D.C) C_cl := by
    rw [Finset.disjoint_left]
    intro P hPo hPc
    have hPC : P ∈ D.C := (G.mem_openTrails_iff.mp hPo).1
    have htr := G.isTrail_iff.mp (hcov'.1 P hPC)
    exact ((G.isOpenTrail_iff_not_isClosedTrail htr.1).mp (G.mem_openTrails_iff.mp hPo).2)
      (Finset.mem_filter.mp hPc).2
  have hunion : G.openTrails D.C ∪ C_cl = D.C := by
    ext P
    simp only [Finset.mem_union, G.mem_openTrails_iff, C_cl, Finset.mem_filter]
    constructor
    · rintro (⟨hPC, _⟩ | ⟨hPC, _⟩) <;> exact hPC
    · intro hPC
      have htr := G.isTrail_iff.mp (hcov'.1 P hPC)
      by_cases hcl : G.IsClosedTrail P
      · exact Or.inr ⟨hPC, hcl⟩
      · exact Or.inl ⟨hPC, (G.isOpenTrail_iff_not_isClosedTrail htr.1).mpr hcl⟩
  have hpart : (G.openTrails D.C).card + C_cl.card = D.C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_edges : ∑ P ∈ D.C, P.length = S.card :=
    sum_length_eq_card_of_isTrailCover hcov
  have hn_ge : (G.openTrails D.C).card + 3 * C_cl.card ≤ S.card := by
    have hsum_split : ∑ P ∈ D.C, P.length =
        (∑ P ∈ G.openTrails D.C, P.length) + ∑ P ∈ C_cl, P.length := by
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    have h1 : (G.openTrails D.C).card ≤ ∑ P ∈ G.openTrails D.C, P.length := by
      calc (G.openTrails D.C).card = ∑ _P ∈ G.openTrails D.C, 1 := by simp
        _ ≤ ∑ P ∈ G.openTrails D.C, P.length := Finset.sum_le_sum fun P hP ↦ by
            have htr := G.isTrail_iff.mp (hcov'.1 P (G.mem_openTrails_iff.mp hP).1)
            exact List.length_pos_of_ne_nil htr.1
    have h2 : 3 * C_cl.card ≤ ∑ P ∈ C_cl, P.length := by
      calc 3 * C_cl.card = ∑ _P ∈ C_cl, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ P ∈ C_cl, P.length := Finset.sum_le_sum fun P hP ↦
            hclosed P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2
    omega
  have hβ_le_tau : (G.openTrails D.C).card ≤ G.trailCoverNum := by
    rw [G.card_openTrails_eq_posImbalance_of_maximal D.maxTrailCover]
    exact G.posImbalance_le_trailCoverNum
  have hopt_ge : S.card + (G.openTrails D.C).card + 1 ≤ optLen S := by
    have h := optLen_ge_card_add_tau_add_one hS
    change S.card + G.trailCoverNum + 1 ≤ optLen S at h
    omega
  have hg_bound : 3 * g.length ≤ 5 * S.card + 4 * (G.openTrails D.C).card := by
    have h1 := D.length_eq
    have h2 := D.κ₁_le_card
    omega
  have hopt_pos : (0 : ℝ) < (optLen S : ℝ) := Nat.cast_pos.mpr (hS.optLen_pos (by omega))
  rw [div_lt_div_iff₀ hopt_pos (by norm_num : (0 : ℝ) < 3)]
  have hnat : g.length * 3 < 5 * optLen S := by omega
  exact_mod_cast hnat

/-! ### Lemma 5.4 (`lem:terminal-packing`) -/

/-- Spell a trail `Q` in `ℳ = trailGraphM a₀ C` into a string by overlapping consecutive
`spellDeBruijnTrail P` strings by one character. -/
private def spellMTrail : List (List (List α)) → List α
  | [] => []
  | [P] => spellDeBruijnTrail P
  | P :: P' :: rest => (spellDeBruijnTrail P).dropLast ++ spellMTrail (P' :: rest)

private theorem spellMTrail_ne_nil {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} (hC : (deBruijnSubgraph 3 S).IsTrailCover C) :
    ∀ {Q : List (List (List α))}, Q ≠ [] → (∀ P ∈ Q, P ∈ C) → spellMTrail Q ≠ []
  | [], h, _ => absurd rfl h
  | [P], _, hmem => by
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp
      (((deBruijnSubgraph 3 S).isTrailCover_iff.mp hC).1 P (hmem P List.mem_cons_self))
    have hlen := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
      (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hs))
    exact List.ne_nil_of_length_pos (by simp [spellMTrail]; omega)
  | P :: P' :: rest, _, hmem => by
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp
      (((deBruijnSubgraph 3 S).isTrailCover_iff.mp hC).1 P (hmem P List.mem_cons_self))
    have hlen := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
      (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hs))
    simp only [spellMTrail, ne_eq, List.append_eq_nil_iff, not_and]
    intro hdrop
    have : (spellDeBruijnTrail P).dropLast.length = 0 := by rw [hdrop]; rfl
    rw [List.length_dropLast] at this
    omega

private theorem spellMTrail_headD {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} (hC : (deBruijnSubgraph 3 S).IsTrailCover C) :
    ∀ {P : List (List α)} {rest : List (List (List α))},
      (∀ X ∈ P :: rest, X ∈ C) →
      (spellMTrail (P :: rest)).headD a₀ = (spellDeBruijnTrail P).headD a₀
  | P, [], _ => rfl
  | P, P' :: rest, hmem => by
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp
      (((deBruijnSubgraph 3 S).isTrailCover_iff.mp hC).1 P (hmem P List.mem_cons_self))
    have hlen := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
      (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hs))
    have hge2 : 2 ≤ (spellDeBruijnTrail P).length := by omega
    simp only [spellMTrail]
    cases hw : spellDeBruijnTrail P with
    | nil => simp [hw] at hge2
    | cons c cs =>
      cases cs with
      | nil => simp [hw] at hge2
      | cons c' cs' => simp [List.dropLast_cons_of_ne_nil]

private theorem spellMTrail_length {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} (hC : (deBruijnSubgraph 3 S).IsTrailCover C) :
    ∀ {Q : List (List (List α))}, Q ≠ [] → (∀ P ∈ Q, P ∈ C) →
      (spellMTrail Q).length + Q.length =
        (Q.map fun P ↦ (spellDeBruijnTrail P).length).sum + 1
  | [], h, _ => absurd rfl h
  | [P], _, _ => by simp [spellMTrail]
  | P :: P' :: rest, _, hmem => by
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp
      (((deBruijnSubgraph 3 S).isTrailCover_iff.mp hC).1 P (hmem P List.mem_cons_self))
    have hlen := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
      (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr.2.2.1 s hs))
    have ih := spellMTrail_length hS hC (Q := P' :: rest) (List.cons_ne_nil _ _)
      (fun X hX ↦ hmem X (List.mem_cons_of_mem _ hX))
    simp only [spellMTrail, List.length_append, List.length_dropLast, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem mem_isInfix_spellMTrail {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} (hC : (deBruijnSubgraph 3 S).IsTrailCover C) :
    ∀ {Q : List (List (List α))},
      (trailGraphM a₀ C).IsTrail Q →
      ∀ P ∈ Q, spellDeBruijnTrail P <:+: spellMTrail Q
  | [], _, _, h => absurd h List.not_mem_nil
  | [P₀], _, P, hP => by
    rw [List.mem_singleton.mp hP]
    exact List.infix_refl _
  | P₀ :: P₁ :: rest, hQ, P, hP => by
    have hQ' := (trailGraphM a₀ C).isTrail_iff.mp hQ
    have hQ1 : (trailGraphM a₀ C).IsTrail (P₁ :: rest) := by
      rw [(trailGraphM a₀ C).isTrail_iff]
      exact ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hQ'.2.1).2,
        fun X hX ↦ hQ'.2.2.1 X (List.mem_cons_of_mem _ hX),
        (List.isChain_cons_cons.mp hQ'.2.2.2).2⟩
    rcases List.mem_cons.mp hP with rfl | hP'
    · have hjoin : (spellDeBruijnTrail P).getLastD a₀ = (spellDeBruijnTrail P₁).headD a₀ :=
        (List.isChain_cons_cons.mp hQ'.2.2.2).1
      have hhd_tail : (spellMTrail (P₁ :: rest)).headD a₀ = (spellDeBruijnTrail P₁).headD a₀ :=
        spellMTrail_headD hS hC (fun X hX ↦ hQ'.2.2.1 X (List.mem_cons_of_mem _ hX))
      have hne_tail : spellMTrail (P₁ :: rest) ≠ [] :=
        spellMTrail_ne_nil hS hC (List.cons_ne_nil _ _)
          (fun X hX ↦ hQ'.2.2.1 X (List.mem_cons_of_mem _ hX))
      have htr0 := (deBruijnSubgraph 3 S).isTrail_iff.mp
        (((deBruijnSubgraph 3 S).isTrailCover_iff.mp hC).1 P (hQ'.2.2.1 P List.mem_cons_self))
      have hne0 : spellDeBruijnTrail P ≠ [] := List.ne_nil_of_length_pos (by
        have := spellDeBruijnTrail_length (k := 3) (by omega) htr0.1
          (fun s hs ↦ hS.length_eq (by simpa [deBruijnSubgraph_edges] using htr0.2.2.1 s hs))
        omega)
      cases htail : spellMTrail (P₁ :: rest) with
      | nil => exact absurd htail hne_tail
      | cons c cs =>
        rw [htail] at hhd_tail
        simp only [List.headD_cons] at hhd_tail
        have hlast0 : (spellDeBruijnTrail P).getLast hne0 = c := by
          have hld : (spellDeBruijnTrail P).getLastD a₀ = (spellDeBruijnTrail P).getLast hne0 := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne0]; rfl
          rw [← hld, hjoin, ← hhd_tail]
        refine ⟨[], cs, ?_⟩
        simp only [List.nil_append, spellMTrail, htail]
        have hsplit := List.dropLast_append_getLast hne0
        rw [hlast0] at hsplit
        conv_lhs => rw [← hsplit]
        rw [List.append_assoc]
        rfl
    · have ih := mem_isInfix_spellMTrail hS hC hQ1 P hP'
      exact ih.trans (List.suffix_append _ _).isInfix

/-- **Lemma 5.4 (`lem:terminal-packing`)**: `2 * D.κ₁ ≤ D.C.card + D.M.trailCoverNum`. -/
theorem two_mul_kappa1_le_kappa2_add_tau_M [DecidableEq α]
    {S : Finset (List α)} {g : List α} (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) :
    2 * D.κ₁ ≤ D.C.card + D.M.trailCoverNum := by
  classical
  have hcovG := ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).1
  obtain ⟨T, hTcov, hTcard⟩ := D.M.exists_isTrailCover_min
  have hT' := D.M.isTrailCover_iff.mp hTcov
  let w : List α := (T.toList.map spellMTrail).flatten
  have hsup : IsCommonSuperstring D.R w := by
    rw [isCommonSuperstring_iff]
    intro r hr
    rw [D.R_eq_image] at hr
    obtain ⟨P, hPC, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨Q, hQT, hPQ⟩ := hT'.2.2 P hPC
    have hinf1 : spellDeBruijnTrail P <:+: spellMTrail Q :=
      mem_isInfix_spellMTrail hS hcovG (hT'.1 Q hQT) P hPQ
    obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem (List.mem_map_of_mem (f := spellMTrail)
      (Finset.mem_toList.mpr hQT))
    have hinf2 : spellMTrail Q <:+: w := by
      refine ⟨L₁.flatten, L₂.flatten, ?_⟩
      simp only [w, hL, List.flatten_append, List.flatten_cons, List.append_assoc]
    exact hinf1.trans hinf2
  have hw_len : w.length + D.C.card = totalLength D.R + T.card := by
    have hw_sum : w.length = ∑ Q ∈ T, (spellMTrail Q).length := by
      simp only [w, List.length_flatten, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hC_sum : D.C.card = ∑ Q ∈ T, Q.length := by
      have hcard_each : ∀ Q ∈ T, Q.length = Q.toFinset.card := fun Q hQ ↦
        (List.toFinset_card_of_nodup (D.M.isTrail_iff.mp (hT'.1 Q hQ)).2.1).symm
      rw [Finset.sum_congr rfl hcard_each, ← Finset.card_biUnion]
      · congr 1
        ext P
        simp only [Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨fun hPC ↦ hT'.2.2 P hPC,
          fun ⟨Q, hQT, hPQ⟩ ↦ (D.M.isTrail_iff.mp (hT'.1 Q hQT)).2.2.1 P hPQ⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        change Disjoint Q₁.toFinset Q₂.toFinset
        rw [Finset.disjoint_left]
        intro P hP₁ hP₂
        exact hT'.2.1 Q₁ hQ₁ Q₂ hQ₂ hne (List.mem_toFinset.mp hP₁) (List.mem_toFinset.mp hP₂)
    have htot_sum : totalLength D.R =
        ∑ Q ∈ T, (Q.map fun P ↦ (spellDeBruijnTrail P).length).sum := by
      rw [D.R_eq_image, totalLength_eq_sum,
        Finset.sum_image (fun P hP Q hQ ↦ D.spell_injOn hP hQ)]
      have hpart : D.C = T.biUnion List.toFinset := by
        ext P
        simp only [Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨fun hPC ↦ hT'.2.2 P hPC,
          fun ⟨Q, hQT, hPQ⟩ ↦ (D.M.isTrail_iff.mp (hT'.1 Q hQT)).2.2.1 P hPQ⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        have hnd := (D.M.isTrail_iff.mp (hT'.1 Q hQ)).2.1
        rw [List.sum_toFinset _ hnd]
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        change Disjoint Q₁.toFinset Q₂.toFinset
        rw [Finset.disjoint_left]
        intro P hP₁ hP₂
        exact hT'.2.1 Q₁ hQ₁ Q₂ hQ₂ hne (List.mem_toFinset.mp hP₁) (List.mem_toFinset.mp hP₂)
    rw [hw_sum, hC_sum, htot_sum, ← Finset.sum_add_distrib]
    have hadd : ∑ Q ∈ T, ((spellMTrail Q).length + Q.length) =
        ∑ Q ∈ T, ((Q.map fun P ↦ (spellDeBruijnTrail P).length).sum + 1) := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have hQtr := D.M.isTrail_iff.mp (hT'.1 Q hQ)
      exact spellMTrail_length hS hcovG hQtr.1 hQtr.2.2.1
    rw [hadd, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hopt_le : optLen D.R ≤ w.length := optLen_le_of_isCommonSuperstring hsup
  have hR_free : IsSubstringFree D.R := D.reaches_R.isSubstringFree hS.isSubstringFree
  have hhalf := half_compression_nat hR_free D.output_from_R
  have htotR := D.totalLength_R hS
  have hopt_tot : optLen D.R ≤ totalLength D.R := optLen_le_totalLength D.R
  have hglen := D.length_eq
  have hκ := D.κ₁_le_card
  omega

end

end Papers.arxiv_2608_20018
