module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24259.CFG
public import Papers.arxiv_2608_24259.WordCombinatorics

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Tactic.Linarith

/-!
# Left- and Right-Pump Context-Free Grammars and Non-Commuting Obstructions

This module constructs computable CFGs generating the left-pump language `U_A` and right-pump
language `V_A` of every active nonterminal `A` in a reduced CFG `G.reduceCFG`, and proves the
necessity direction of Ginsburg–Spanier (1964) Theorem 5.2:

- `leftPumpCFG`, `rightPumpCFG`: computable CFGs over `PumpNT NT`.
- `leftPumpCFG_langFrom_spine_iff`, `rightPumpCFG_langFrom_spine_iff`: exact derivation
  characterizations of `U_A` and `V_A`.
- `not_isWordBounded_of_noncomm_leftPump`, `not_isWordBounded_of_noncomm_rightPump`: if `U_A` or
  `V_A` contains two non-commuting words for any active nonterminal `A`, then `L(G)` is not
  word-bounded.
-/

public section

namespace Papers.arxiv_2608_24259

/-- Nonterminal type for `leftPumpCFG` and `rightPumpCFG`. -/
inductive PumpNT (NT : Type)
  /-- Copy of original nonterminal deriving terminal words of `R`. -/
  | orig (B : NT)
  /-- Spine nonterminal tracking the unique path to the target nonterminal `A`. -/
  | spine (B : NT)
  deriving DecidableEq, Fintype

/-- Lift a grammar symbol into the `orig` copy of `PumpNT NT`. -/
def mapOrig {T NT : Type} : Symbol T NT → Symbol T (PumpNT NT)
  | .terminal a => .terminal a
  | .nonterminal B => .nonterminal (.orig B)

/-- All decompositions `s = pre ++ [.nonterminal C] ++ suf` of a symbol list. -/
def ntSplits {T NT : Type} :
    List (Symbol T NT) → List (List (Symbol T NT) × NT × List (Symbol T NT))
  | [] => []
  | .terminal a :: rest =>
      (ntSplits rest).map fun x ↦ (.terminal a :: x.1, x.2.1, x.2.2)
  | .nonterminal C :: rest =>
      ([], C, rest) :: (ntSplits rest).map fun x ↦ (.nonterminal C :: x.1, x.2.1, x.2.2)

private lemma mem_ntSplits_iff {T NT : Type} (s : List (Symbol T NT))
    (pre : List (Symbol T NT)) (C : NT) (suf : List (Symbol T NT)) :
    (pre, C, suf) ∈ ntSplits s ↔ s = pre ++ .nonterminal C :: suf := by
  induction s generalizing pre with
  | nil =>
    simp only [ntSplits, List.not_mem_nil, false_iff]
    intro h
    have := congrArg List.length h
    simp at this
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      simp only [ntSplits, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨pre', C', suf'⟩, hmem, rfl, rfl, rfl⟩
        rw [(ih pre').1 hmem]; rfl
      · intro hEq
        cases pre with
        | nil => simp at hEq
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, hrest⟩
          exact ⟨(pre', C, suf), (ih pre').2 hrest, rfl, rfl, rfl⟩
    | nonterminal B =>
      simp only [ntSplits, List.mem_cons, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨pre', C', suf'⟩, hmem, rfl, rfl, rfl⟩)
        · rfl
        · rw [(ih pre').1 hmem]; rfl
      · intro hEq
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Symbol.nonterminal.injEq] at hEq
          exact Or.inl ⟨rfl, hEq.1.symm, hEq.2.symm⟩
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, hrest⟩
          exact Or.inr ⟨(pre', C, suf), (ih pre').2 hrest, rfl, rfl, rfl⟩

/-- Computable CFG generating the left-pump language
`U_A = {u | ∃ v, R.Derives [A] (u ++ [A] ++ v)}` for an active nonterminal `A`. -/
def leftPumpCFG {T NT : Type} [DecidableEq T] [DecidableEq NT]
    (R : FinCFG T NT) (A : NT) : FinCFG T (PumpNT NT) where
  initial := .spine A
  rules :=
    insert ⟨.spine A, []⟩ <|
      (R.rules.image fun r ↦ ⟨.orig r.input, r.output.map mapOrig⟩) ∪
      (R.rules.biUnion fun r ↦
        (ntSplits r.output).toFinset.image fun x ↦
          ⟨.spine r.input, x.1.map mapOrig ++ [.nonterminal (.spine x.2.1)]⟩)

/-- Computable CFG generating the right-pump language
`V_A = {v | ∃ u, R.Derives [A] (u ++ [A] ++ v)}` for an active nonterminal `A`. -/
def rightPumpCFG {T NT : Type} [DecidableEq T] [DecidableEq NT]
    (R : FinCFG T NT) (A : NT) : FinCFG T (PumpNT NT) where
  initial := .spine A
  rules :=
    insert ⟨.spine A, []⟩ <|
      (R.rules.image fun r ↦ ⟨.orig r.input, r.output.map mapOrig⟩) ∪
      (R.rules.biUnion fun r ↦
        (ntSplits r.output).toFinset.image fun x ↦
          ⟨.spine r.input, .nonterminal (.spine x.2.1) :: x.2.2.map mapOrig⟩)

@[simp] theorem leftPumpCFG_initial {T NT : Type} [DecidableEq T] [DecidableEq NT]
    (R : FinCFG T NT) (A : NT) : (leftPumpCFG R A).initial = .spine A := by rfl

@[simp] theorem rightPumpCFG_initial {T NT : Type} [DecidableEq T] [DecidableEq NT]
    (R : FinCFG T NT) (A : NT) : (rightPumpCFG R A).initial = .spine A := by rfl

private lemma derivesN_append {T NT : Type} {R : FinCFG T NT} {a b : ℕ}
    {p₁ p₂ q₁ q₂ : List (Symbol T NT)}
    (ha : R.DerivesN a p₁ q₁) (hb : R.DerivesN b p₂ q₂) :
    R.DerivesN (a + b) (p₁ ++ p₂) (q₁ ++ q₂) := by
  induction ha with
  | refl _ =>
    induction hb with
    | refl _ => exact .refl _
    | step h1 _ ihb =>
      rcases h1 with ⟨r, hr, hrw⟩
      exact .step ⟨r, hr, hrw.append_left _⟩ ihb
  | step h1 _ iha =>
    rcases h1 with ⟨r, hr, hrw⟩
    rw [Nat.succ_add]
    exact .step ⟨r, hr, hrw.append_right _⟩ iha

private lemma derivesN_split_mid {T NT : Type} (R : FinCFG T NT) (A : NT) :
    ∀ (s : List (Symbol T NT)) (n : ℕ) (u v : List T),
      R.DerivesN n s (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) →
      ∃ pre C suf n₁ n₂ n₃ u₁ u₂ v₁ v₂,
        s = pre ++ .nonterminal C :: suf ∧ n₁ + n₂ + n₃ = n ∧ u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧
        R.DerivesN n₁ pre (u₁.map .terminal) ∧
        R.DerivesN n₂ [.nonterminal C] (u₂.map .terminal ++ [.nonterminal A] ++ v₁.map .terminal) ∧
        R.DerivesN n₃ suf (v₂.map .terminal)
  | [], n, u, v, hder => by
    have h1 := (ContextFreeGrammar.derives_map_terminal_iff (g := R.toCFG) (w := [])).1 hder.derives
    have hlen := congrArg List.length h1
    simp at hlen
  | sym :: rest, n, u, v, hder => by
    have hsplit : sym :: rest = [sym] ++ rest := rfl
    rw [hsplit] at hder
    rcases FinCFG.derivesN_append_split hder with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
    by_cases hlen : x.length ≤ u.length
    · have hx_eq : x = (u.take x.length).map .terminal := by
        have h1 := congrArg (List.take x.length) hxy
        rw [List.take_left, List.append_assoc,
          List.take_append_of_le_length (by simp; omega), ← List.map_take] at h1
        exact h1.symm
      have hy_eq : y = (u.drop x.length).map .terminal ++ [.nonterminal A] ++ v.map .terminal := by
        have h1 : x ++ y = x ++ ((u.drop x.length).map .terminal ++ [.nonterminal A] ++
            v.map .terminal) := by
          rw [← hxy]
          conv_rhs => arg 1; rw [hx_eq]
          simp only [← List.append_assoc, ← List.map_append, List.take_append_drop]
        exact List.append_cancel_left h1
      rw [hy_eq] at hy
      rcases derivesN_split_mid R A rest n₂ (u.drop x.length) v hy with
        ⟨pre, C, suf, m₁, m₂, m₃, u₁, u₂, v₁, v₂, rfl, hmsum, hu_drop, hv_eq, hm₁, hm₂, hm₃⟩
      refine ⟨sym :: pre, C, suf, n₁ + m₁, m₂, m₃, u.take x.length ++ u₁, u₂, v₁, v₂,
        rfl, by omega, ?_, hv_eq, ?_, hm₂, hm₃⟩
      · rw [List.append_assoc, ← hu_drop, List.take_append_drop]
      · have happ := derivesN_append (hx_eq ▸ hx) hm₁
        simpa [List.map_append] using happ
    · have hgt : u.length < x.length := by omega
      have hlen_xy : x.length + y.length = u.length + 1 + v.length := by
        have h1 := congrArg List.length hxy
        simp only [List.length_append, List.length_map, List.length_singleton] at h1
        omega
      have hyle : y.length ≤ v.length := by omega
      let k := v.length - y.length
      have hx_eq : x = u.map .terminal ++ [.nonterminal A] ++ (v.take k).map .terminal := by
        have h1 := congrArg (List.take x.length) hxy
        rw [List.take_left, List.take_append, List.length_append, List.length_map,
          List.length_singleton, List.take_of_length_le (by simp; omega), ← List.map_take] at h1
        have hsub : x.length - (u.length + 1) = k := by omega
        rw [hsub] at h1
        exact h1.symm
      let v₂ := v.drop k
      have hy_eq : y = v₂.map .terminal := by
        have h1 : x ++ y = x ++ v₂.map .terminal := by
          rw [← hxy]
          conv_rhs => rw [hx_eq]
          rw [List.append_assoc, List.append_assoc, ← List.map_append,
            List.take_append_drop, List.append_assoc]
        exact List.append_cancel_left h1
      have hv_eq : v = v.take k ++ v₂ := (List.take_append_drop k v).symm
      cases sym with
      | terminal a =>
        have h1 :=
          (ContextFreeGrammar.derives_map_terminal_iff (g := R.toCFG) (w := [a])).1 hx.derives
        rw [hx_eq, List.map_singleton] at h1
        have hmem : Symbol.nonterminal A ∈ [Symbol.terminal a] := by
          rw [← h1]
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        simp at hmem
      | nonterminal C =>
        refine ⟨[], C, rest, 0, n₁, n₂, [], u, v.take k, v₂,
          rfl, by omega, rfl, hv_eq, .refl _, hx_eq ▸ hx, hy_eq ▸ hy⟩

private lemma derives_mapOrig_of_derives {T NT : Type}
    {R : FinCFG T NT} {P : FinCFG T (PumpNT NT)}
    (hsub : ∀ r ∈ R.rules, (⟨.orig r.input, r.output.map mapOrig⟩ :
      ContextFreeRule T (PumpNT NT)) ∈ P.rules)
    {u v : List (Symbol T NT)} (h : R.toCFG.Derives u v) :
    P.toCFG.Derives (u.map mapOrig) (v.map mapOrig) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head h1 _ ih =>
    rcases h1 with ⟨r, hr, hrw⟩
    rcases hrw.exists_parts with ⟨p, q, rfl, rfl⟩
    refine Relation.ReflTransGen.head ⟨⟨.orig r.input, r.output.map mapOrig⟩, hsub r hr, ?_⟩ ih
    simpa [List.map_append, mapOrig] using
      ContextFreeRule.rewrites_of_exists_parts ⟨.orig r.input, r.output.map mapOrig⟩
        (p.map mapOrig) (q.map mapOrig)

private lemma orig_langFrom_eq_of_rules {T NT : Type}
    {R : FinCFG T NT} {P : FinCFG T (PumpNT NT)}
    (hsub : ∀ r ∈ R.rules, (⟨.orig r.input, r.output.map mapOrig⟩ :
      ContextFreeRule T (PumpNT NT)) ∈ P.rules)
    (hinv : ∀ r ∈ P.rules, ∀ B, r.input = .orig B →
      ∃ r' ∈ R.rules, r'.input = B ∧ r.output = r'.output.map mapOrig)
    (B : NT) :
    P.langFrom (.orig B) = R.langFrom B := by
  ext w
  rw [FinCFG.mem_langFrom_iff, FinCFG.mem_langFrom_iff]
  constructor
  · intro hw
    have hgen : ∀ (n : ℕ) (s : List (Symbol T NT)),
        P.DerivesN n (s.map mapOrig) (w.map .terminal) → R.toCFG.Derives s (w.map .terminal) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro s hn
        generalize hu_eq : s.map mapOrig = u at hn
        generalize hv_eq : w.map Symbol.terminal = target at hn
        cases hn with
        | refl =>
          have hEq : s.map mapOrig = w.map .terminal := hu_eq.trans hv_eq.symm
          have hs : s = w.map .terminal := by
            have hmap : ∀ (l : List (Symbol T NT)) (v : List T),
                l.map mapOrig = v.map .terminal → l = v.map .terminal := by
              intro l
              induction l with
              | nil =>
                intro v h
                cases v with
                | nil => rfl
                | cons _ _ => simp at h
              | cons sym rest ihl =>
                intro v h
                cases v with
                | nil => simp at h
                | cons a v' =>
                  cases sym with
                  | terminal b =>
                    simp only [List.map_cons, mapOrig, List.cons.injEq, Symbol.terminal.injEq] at h
                    rw [h.1, ihl v' h.2]
                    rfl
                  | nonterminal _ => simp [mapOrig] at h
            exact hmap s w hEq
          rw [hs]
        | @step m _ mid _ h1 h2 =>
          subst hu_eq hv_eq
          rcases h1 with ⟨r, hr, hrw⟩
          rcases hrw.exists_parts with ⟨p, q, hEq, hOut⟩
          have hlen_lt : p.length < s.length := by
            have := congrArg List.length hEq
            simp only [List.length_map, List.length_append, List.length_singleton] at this
            omega
          have hp_eq : p = (s.take p.length).map mapOrig := by
            have h1 := congrArg (List.take p.length) hEq
            rw [← List.map_take, List.append_assoc, List.take_left] at h1
            exact h1.symm
          have hget : mapOrig (s[p.length]'hlen_lt) = .nonterminal r.input := by
            have h1 := congrArg (fun l ↦ l[p.length]?) hEq
            have hL : (s.map mapOrig)[p.length]? = some (mapOrig (s[p.length]'hlen_lt)) := by
              simp [hlen_lt]
            have hR : (p ++ [Symbol.nonterminal r.input] ++ q)[p.length]? =
                some (Symbol.nonterminal r.input) := by
              rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
              rfl
            rw [hL, hR] at h1
            exact Option.some.inj h1
          have hq_eq : q = (s.drop (p.length + 1)).map mapOrig := by
            have h1 := congrArg (List.drop (p.length + 1)) hEq
            rw [← List.map_drop,
              List.drop_left' (by simp : (p ++ [Symbol.nonterminal r.input]).length = p.length + 1)]
              at h1
            exact h1.symm
          cases hsym : s[p.length]'hlen_lt with
          | terminal a => rw [hsym] at hget; cases hget
          | nonterminal B' =>
            rw [hsym] at hget
            have hrin : r.input = .orig B' := (Symbol.nonterminal.inj hget).symm
            rcases hinv r hr B' hrin with ⟨r', hr', hr'in, hr'out⟩
            have hs_split : s = s.take p.length ++ [.nonterminal B'] ++ s.drop (p.length + 1) := by
              have h1 := (List.take_append_drop p.length s).symm
              have h2 := (List.cons_getElem_drop_succ (h := hlen_lt)).symm
              rw [hsym] at h2
              rw [h2] at h1
              simpa [List.append_assoc] using h1
            have hmid :
                mid = (s.take p.length ++ r'.output ++ s.drop (p.length + 1)).map mapOrig := by
              conv_lhs => rw [hOut, hp_eq, hq_eq, hr'out]
              simp only [List.map_append]
            rw [hmid] at h2
            have hrest := ih m (Nat.lt_succ_self m) _ h2
            refine Relation.ReflTransGen.head ⟨r', hr', ?_⟩ hrest
            conv_lhs => rw [hs_split, ← hr'in]
            exact ContextFreeRule.rewrites_of_exists_parts r'
              (s.take p.length) (s.drop (p.length + 1))
    rcases FinCFG.derives_iff_exists_derivesN.1 hw with ⟨n, hn⟩
    exact hgen n [.nonterminal B] hn
  · intro hw
    have hd := derives_mapOrig_of_derives hsub hw
    have hmap : (w.map Symbol.terminal).map (mapOrig (NT := NT)) = w.map Symbol.terminal := by
      rw [List.map_map]; rfl
    simpa [mapOrig, hmap] using hd

/-- Exact characterization of spine nonterminals in `leftPumpCFG G.reduceCFG A`. -/
theorem leftPumpCFG_langFrom_spine_iff {T NT : Type} [Fintype NT] [DecidableEq NT]
    [DecidableEq T] (G : FinCFG T NT) (A : NT) (B : NT) (u : List T) :
    u ∈ (leftPumpCFG G.reduceCFG A).langFrom (.spine B) ↔
      ∃ v : List T, G.reduceCFG.toCFG.Derives [.nonterminal B]
        (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) := by
  let R := G.reduceCFG
  let P := leftPumpCFG R A
  have horig : ∀ X, P.langFrom (.orig X) = R.langFrom X := fun X ↦
    orig_langFrom_eq_of_rules
      (fun r hr ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨r, hr, rfl⟩)))
      (fun r hr B' hB' ↦ by
        simp only [P, leftPumpCFG, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_biUnion, List.mem_toFinset] at hr
        rcases hr with rfl | ⟨r', hr', rfl⟩ | ⟨r', _, x, _, rfl⟩
        · cases hB'
        · cases hB'; exact ⟨r', hr', rfl, rfl⟩
        · cases hB') X
  constructor
  · intro hu
    rw [FinCFG.mem_langFrom_iff, FinCFG.derives_iff_exists_derivesN] at hu
    rcases hu with ⟨n, hn⟩
    revert B u
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B u hn
      generalize hsrc : [Symbol.nonterminal (PumpNT.spine B)] = src at hn
      generalize htgt : u.map Symbol.terminal = tgt at hn
      cases hn with
      | refl =>
        rw [← hsrc] at htgt
        cases u <;> simp at htgt
      | @step m _ mid _ h1 h2 =>
        subst hsrc htgt
        rcases h1 with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hEq
          rcases hEq with ⟨hrin, hnil⟩
          have hl2 : l₂ = [] := hnil.symm
          subst hl2
          simp only [List.nil_append, List.append_nil] at hOut
          rw [hOut] at h2
          simp only [leftPumpCFG, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_biUnion, List.mem_toFinset] at hr
          rcases hr with rfl | ⟨r', _, rfl⟩ | ⟨r', hr', ⟨pre, C, suf⟩, hsplit, rfl⟩
          · cases hrin
            have hu_nil := (ContextFreeGrammar.derives_map_terminal_iff
              (g := P.toCFG) (w := [])).1 h2.derives
            have hnilu : u = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hu_nil
            subst hnilu
            exact ⟨[], by simpa using Relation.ReflTransGen.refl⟩
          · cases hrin
          · cases hrin
            dsimp only at h2
            rcases FinCFG.derivesN_append_split h2 with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
            obtain ⟨u₁, u₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
            rcases ih n₂ (by omega) C u₂ hy with ⟨v₂, hv₂⟩
            have hpre : R.toCFG.Derives pre (u₁.map .terminal) := by
              rw [FinCFG.derives_list_terminal_iff]
              have hx' := (P.derives_list_terminal_iff _ _).1 hx.derives
              rcases hx' with ⟨ws, hlen, rfl, hws⟩
              refine ⟨ws, by simpa using hlen, rfl, fun i hi ↦ ?_⟩
              have hi' : i < (pre.map mapOrig).length := by simpa using hi
              have hwi := hws i hi'
              simp only [List.getElem_map] at hwi
              cases hsym : pre[i] with
              | terminal a => simpa [hsym, mapOrig] using hwi
              | nonterminal D =>
                rw [hsym, mapOrig] at hwi
                dsimp only at hwi ⊢
                rwa [horig D] at hwi
            have hsuf_prod :
                ∀ D, .nonterminal D ∈ suf → (R.langFrom D : Set (List T)).Nonempty := by
              intro D hD
              have hmem : .nonterminal D ∈ r'.output := by
                rw [(mem_ntSplits_iff _ _ _ _).1 hsplit]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ hD)
              exact FinCFG.reduceCFG_active_productive G
                ((FinCFG.reduceCFG_rule_mem_active G hr').2 D hmem)
            rcases R.exists_derives_of_forall_langFrom suf hsuf_prod with ⟨v₁, hv₁⟩
            have hstepR : R.toCFG.Derives [.nonterminal r'.input] r'.output :=
              Relation.ReflTransGen.single ⟨r', hr', ContextFreeRule.Rewrites.input_output⟩
            have hmidR : R.toCFG.Derives r'.output
                ((u₁ ++ u₂).map .terminal ++ [.nonterminal A] ++ (v₂ ++ v₁).map .terminal) := by
              rw [(mem_ntSplits_iff _ _ _ _).1 hsplit]
              have h1' := ContextFreeGrammar.Derives.append hpre hv₂
              have h2' := ContextFreeGrammar.Derives.append h1' hv₁
              simpa [List.map_append, List.append_assoc] using h2'
            exact ⟨v₂ ++ v₁, hstepR.trans hmidR⟩
        | cons _ xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
          simp at this
  · rintro ⟨v, hv⟩
    rw [FinCFG.derives_iff_exists_derivesN] at hv
    rcases hv with ⟨n, hn⟩
    revert B u v
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B u v hn
      generalize hsrc : [Symbol.nonterminal B] = src at hn
      generalize htgt :
        u.map Symbol.terminal ++ [.nonterminal A] ++ v.map Symbol.terminal = tgt at hn
      cases hn with
      | refl =>
        rw [← hsrc] at htgt
        have hlen := congrArg List.length htgt
        simp only [List.length_append, List.length_map, List.length_singleton] at hlen
        have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu0 hv0
        simp only [List.map_nil, List.nil_append, List.append_nil, List.cons.injEq,
          Symbol.nonterminal.injEq, and_true] at htgt
        subst htgt
        rw [FinCFG.mem_langFrom_iff]
        have hr_mem : (⟨.spine A, []⟩ : ContextFreeRule T (PumpNT NT)) ∈ P.rules :=
          Finset.mem_insert_self _ _
        exact Relation.ReflTransGen.single ⟨_, hr_mem, ContextFreeRule.Rewrites.input_output⟩
      | @step m _ mid _ h1 h2 =>
        subst hsrc htgt
        rcases h1 with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hEq
          rcases hEq with ⟨hrin, hnil⟩
          have hl2 : l₂ = [] := hnil.symm
          subst hl2
          simp only [List.nil_append, List.append_nil] at hOut
          rw [hOut] at h2
          rcases derivesN_split_mid R A r.output m u v h2 with
            ⟨pre, C, suf, n₁, n₂, n₃, u₁, u₂, v₁, v₂, hsplit, hsum, rfl, rfl, hn₁, hn₂, _⟩
          have hC : P.toCFG.Derives [.nonterminal (.spine C)] (u₂.map .terminal) :=
            (FinCFG.mem_langFrom_iff P _ _).1 (ih n₂ (by omega) C u₂ v₁ hn₂)
          have hpre_P : P.toCFG.Derives (pre.map mapOrig) (u₁.map .terminal) := by
            have hd := derives_mapOrig_of_derives
              (P := P) (fun r' hr' ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.2 ⟨r', hr', rfl⟩))) hn₁.derives
            have hmap : (u₁.map Symbol.terminal).map (mapOrig (NT := NT)) = u₁.map .terminal := by
              rw [List.map_map]; rfl
            rwa [hmap] at hd
          have hrP : (⟨.spine B, pre.map mapOrig ++ [.nonterminal (.spine C)]⟩ :
              ContextFreeRule T (PumpNT NT)) ∈ P.rules := by
            simp only [P, leftPumpCFG, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
              List.mem_toFinset, Finset.mem_image]
            right; right
            refine ⟨r, hr, (pre, C, suf), (mem_ntSplits_iff _ _ _ _).2 hsplit, ?_⟩
            simp [hrin]
          rw [FinCFG.mem_langFrom_iff]
          have hstepP : P.toCFG.Derives [.nonterminal (.spine B)]
              (pre.map mapOrig ++ [.nonterminal (.spine C)]) :=
            Relation.ReflTransGen.single ⟨_, hrP, ContextFreeRule.Rewrites.input_output⟩
          have happ := ContextFreeGrammar.Derives.append hpre_P hC
          exact hstepP.trans (by simpa [List.map_append] using happ)
        | cons _ xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
          simp at this

/-- Exact characterization of spine nonterminals in `rightPumpCFG G.reduceCFG A`. -/
theorem rightPumpCFG_langFrom_spine_iff {T NT : Type} [Fintype NT] [DecidableEq NT]
    [DecidableEq T] (G : FinCFG T NT) (A : NT) (B : NT) (v : List T) :
    v ∈ (rightPumpCFG G.reduceCFG A).langFrom (.spine B) ↔
      ∃ u : List T, G.reduceCFG.toCFG.Derives [.nonterminal B]
        (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) := by
  let R := G.reduceCFG
  let P := rightPumpCFG R A
  have horig : ∀ X, P.langFrom (.orig X) = R.langFrom X := fun X ↦
    orig_langFrom_eq_of_rules
      (fun r hr ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨r, hr, rfl⟩)))
      (fun r hr B' hB' ↦ by
        simp only [P, rightPumpCFG, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_biUnion, List.mem_toFinset] at hr
        rcases hr with rfl | ⟨r', hr', rfl⟩ | ⟨r', _, x, _, rfl⟩
        · cases hB'
        · cases hB'; exact ⟨r', hr', rfl, rfl⟩
        · cases hB') X
  constructor
  · intro hv
    rw [FinCFG.mem_langFrom_iff, FinCFG.derives_iff_exists_derivesN] at hv
    rcases hv with ⟨n, hn⟩
    revert B v
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B v hn
      generalize hsrc : [Symbol.nonterminal (PumpNT.spine B)] = src at hn
      generalize htgt : v.map Symbol.terminal = tgt at hn
      cases hn with
      | refl =>
        rw [← hsrc] at htgt
        cases v <;> simp at htgt
      | @step m _ mid _ h1 h2 =>
        subst hsrc htgt
        rcases h1 with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hEq
          rcases hEq with ⟨hrin, hnil⟩
          have hl2 : l₂ = [] := hnil.symm
          subst hl2
          simp only [List.nil_append, List.append_nil] at hOut
          rw [hOut] at h2
          simp only [rightPumpCFG, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_biUnion, List.mem_toFinset] at hr
          rcases hr with rfl | ⟨r', _, rfl⟩ | ⟨r', hr', ⟨pre, C, suf⟩, hsplit, rfl⟩
          · cases hrin
            have hv_nil := (ContextFreeGrammar.derives_map_terminal_iff
              (g := P.toCFG) (w := [])).1 h2.derives
            have hnilv : v = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hv_nil
            subst hnilv
            exact ⟨[], by simpa using Relation.ReflTransGen.refl⟩
          · cases hrin
          · cases hrin
            dsimp only at h2
            have hcons : Symbol.nonterminal (PumpNT.spine C) :: suf.map mapOrig =
                [Symbol.nonterminal (PumpNT.spine C)] ++ suf.map mapOrig := rfl
            rw [hcons] at h2
            rcases FinCFG.derivesN_append_split h2 with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
            obtain ⟨v₁, v₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
            rcases ih n₁ (by omega) C v₁ hx with ⟨u₂, hu₂⟩
            have hsuf : R.toCFG.Derives suf (v₂.map .terminal) := by
              rw [FinCFG.derives_list_terminal_iff]
              have hy' := (P.derives_list_terminal_iff _ _).1 hy.derives
              rcases hy' with ⟨ws, hlen, rfl, hws⟩
              refine ⟨ws, by simpa using hlen, rfl, fun i hi ↦ ?_⟩
              have hi' : i < (suf.map mapOrig).length := by simpa using hi
              have hwi := hws i hi'
              simp only [List.getElem_map] at hwi
              cases hsym : suf[i] with
              | terminal a => simpa [hsym, mapOrig] using hwi
              | nonterminal D =>
                rw [hsym, mapOrig] at hwi
                dsimp only at hwi ⊢
                rwa [horig D] at hwi
            have hpre_prod :
                ∀ D, .nonterminal D ∈ pre → (R.langFrom D : Set (List T)).Nonempty := by
              intro D hD
              have hmem : .nonterminal D ∈ r'.output := by
                rw [(mem_ntSplits_iff _ _ _ _).1 hsplit]
                exact List.mem_append_left _ hD
              exact FinCFG.reduceCFG_active_productive G
                ((FinCFG.reduceCFG_rule_mem_active G hr').2 D hmem)
            rcases R.exists_derives_of_forall_langFrom pre hpre_prod with ⟨u₁, hu₁⟩
            have hstepR : R.toCFG.Derives [.nonterminal r'.input] r'.output :=
              Relation.ReflTransGen.single ⟨r', hr', ContextFreeRule.Rewrites.input_output⟩
            have hmidR : R.toCFG.Derives r'.output
                ((u₁ ++ u₂).map .terminal ++ [.nonterminal A] ++ (v₁ ++ v₂).map .terminal) := by
              rw [(mem_ntSplits_iff _ _ _ _).1 hsplit]
              have h1' := ContextFreeGrammar.Derives.append hu₁ hu₂
              have h2' := ContextFreeGrammar.Derives.append h1' hsuf
              simpa [List.map_append, List.append_assoc] using h2'
            exact ⟨u₁ ++ u₂, hstepR.trans hmidR⟩
        | cons _ xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
          simp at this
  · rintro ⟨u, hu⟩
    rw [FinCFG.derives_iff_exists_derivesN] at hu
    rcases hu with ⟨n, hn⟩
    revert B v u
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B v u hn
      generalize hsrc : [Symbol.nonterminal B] = src at hn
      generalize htgt :
        u.map Symbol.terminal ++ [.nonterminal A] ++ v.map Symbol.terminal = tgt at hn
      cases hn with
      | refl =>
        rw [← hsrc] at htgt
        have hlen := congrArg List.length htgt
        simp only [List.length_append, List.length_map, List.length_singleton] at hlen
        have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu0 hv0
        simp only [List.map_nil, List.nil_append, List.append_nil, List.cons.injEq,
          Symbol.nonterminal.injEq, and_true] at htgt
        subst htgt
        rw [FinCFG.mem_langFrom_iff]
        have hr_mem : (⟨.spine A, []⟩ : ContextFreeRule T (PumpNT NT)) ∈ P.rules :=
          Finset.mem_insert_self _ _
        exact Relation.ReflTransGen.single ⟨_, hr_mem, ContextFreeRule.Rewrites.input_output⟩
      | @step m _ mid _ h1 h2 =>
        subst hsrc htgt
        rcases h1 with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hEq
          rcases hEq with ⟨hrin, hnil⟩
          have hl2 : l₂ = [] := hnil.symm
          subst hl2
          simp only [List.nil_append, List.append_nil] at hOut
          rw [hOut] at h2
          rcases derivesN_split_mid R A r.output m u v h2 with
            ⟨pre, C, suf, n₁, n₂, n₃, u₁, u₂, v₁, v₂, hsplit, hsum, rfl, rfl, _, hn₂, hn₃⟩
          have hC : P.toCFG.Derives [.nonterminal (.spine C)] (v₁.map .terminal) :=
            (FinCFG.mem_langFrom_iff P _ _).1 (ih n₂ (by omega) C v₁ u₂ hn₂)
          have hsuf_P : P.toCFG.Derives (suf.map mapOrig) (v₂.map .terminal) := by
            have hd := derives_mapOrig_of_derives
              (P := P) (fun r' hr' ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.2 ⟨r', hr', rfl⟩))) hn₃.derives
            have hmap : (v₂.map Symbol.terminal).map (mapOrig (NT := NT)) = v₂.map .terminal := by
              rw [List.map_map]; rfl
            rwa [hmap] at hd
          have hrP : (⟨.spine B, .nonterminal (.spine C) :: suf.map mapOrig⟩ :
              ContextFreeRule T (PumpNT NT)) ∈ P.rules := by
            simp only [P, rightPumpCFG, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
              List.mem_toFinset, Finset.mem_image]
            right; right
            refine ⟨r, hr, (pre, C, suf), (mem_ntSplits_iff _ _ _ _).2 hsplit, ?_⟩
            simp [hrin]
          rw [FinCFG.mem_langFrom_iff]
          have hstepP : P.toCFG.Derives [.nonterminal (.spine B)]
              (.nonterminal (.spine C) :: suf.map mapOrig) :=
            Relation.ReflTransGen.single ⟨_, hrP, ContextFreeRule.Rewrites.input_output⟩
          have happ := ContextFreeGrammar.Derives.append hC hsuf_P
          exact hstepP.trans (by simpa [List.map_append] using happ)
        | cons _ xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
          simp at this

/-! ### Necessity: non-commuting left or right pump implies non-word-boundedness -/

private lemma derives_pump_compose {T NT : Type} {R : FinCFG T NT} {A : NT} {u₁ v₁ u₂ v₂ : List T}
    (h₁ : R.toCFG.Derives [.nonterminal A]
      (u₁.map .terminal ++ [.nonterminal A] ++ v₁.map .terminal))
    (h₂ : R.toCFG.Derives [.nonterminal A]
      (u₂.map .terminal ++ [.nonterminal A] ++ v₂.map .terminal)) :
    R.toCFG.Derives [.nonterminal A]
      ((u₁ ++ u₂).map .terminal ++ [.nonterminal A] ++ (v₂ ++ v₁).map .terminal) := by
  have hmid := ContextFreeGrammar.Derives.append (.refl (u₁.map Symbol.terminal)) h₂
  have hwrap := ContextFreeGrammar.Derives.append hmid (.refl (v₁.map Symbol.terminal))
  exact h₁.trans (by simpa [List.map_append, List.append_assoc] using hwrap)

private lemma derives_pump_chain {T NT : Type} {R : FinCFG T NT} {A : NT}
    {lp lq rp rq : List T}
    (hp : R.toCFG.Derives [.nonterminal A]
      (lp.map .terminal ++ [.nonterminal A] ++ rp.map .terminal))
    (hq : R.toCFG.Derives [.nonterminal A]
      (lq.map .terminal ++ [.nonterminal A] ++ rq.map .terminal)) :
    ∀ (k : ℕ) (bs : Fin k → Bool),
      R.toCFG.Derives [.nonterminal A]
        ((((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten).map .terminal ++
          [.nonterminal A] ++
          (((List.ofFn bs).reverse.map fun b ↦ if b then rp else rq).flatten).map .terminal)
  | 0, _ => by simpa using Relation.ReflTransGen.refl
  | k + 1, bs => by
    have hrest := derives_pump_chain hp hq k (fun i ↦ bs i.succ)
    have h0 : R.toCFG.Derives [.nonterminal A]
        ((if bs 0 then lp else lq).map .terminal ++ [.nonterminal A] ++
          (if bs 0 then rp else rq).map .terminal) := by
      cases hb : bs 0
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hq
      · simpa only [↓reduceIte] using hp
    have hcomp := derives_pump_compose h0 hrest
    simpa [List.ofFn_succ, List.reverse_cons, List.map_append, List.flatten_append,
      List.append_assoc] using hcomp

private lemma length_block_flatten {T : Type*} {p q : List T} (hlen : p.length = q.length) :
    ∀ (l : List Bool), ((l.map fun b ↦ if b then p else q).flatten).length = l.length * p.length
  | [] => by simp
  | b :: rest => by
    rw [List.map_cons, List.flatten_cons, List.length_append, length_block_flatten hlen rest,
      List.length_cons, Nat.succ_mul]
    cases b <;> simp [hlen] <;> omega

/-- If `leftPumpCFG G.reduceCFG A` contains two non-commuting words for some active `A`, then
`L(G)` is not word-bounded. -/
theorem not_isWordBounded_of_noncomm_leftPump {T NT : Type} [Fintype NT] [DecidableEq NT]
    [DecidableEq T] (G : FinCFG T NT) {A : NT} (hA : A ∈ G.activeNT)
    {w₀ w₁ : List T} (hw₀ : w₀ ∈ (leftPumpCFG G.reduceCFG A).toCFG.language)
    (hw₁ : w₁ ∈ (leftPumpCFG G.reduceCFG A).toCFG.language) (hnc : w₀ ++ w₁ ≠ w₁ ++ w₀) :
    ¬ IsWordBounded G.toCFG.language := by
  let R := G.reduceCFG
  rw [← FinCFG.reduceCFG_language G]
  rw [FinCFG.mem_language_iff_mem_langFrom] at hw₀ hw₁
  rcases (leftPumpCFG_langFrom_spine_iff G A A w₀).1 hw₀ with ⟨v₀, hv₀⟩
  rcases (leftPumpCFG_langFrom_spine_iff G A A w₁).1 hw₁ with ⟨v₁, hv₁⟩
  rcases FinCFG.reduceCFG_active_reachable G hA with ⟨x, y, hxy⟩
  rcases FinCFG.reduceCFG_active_productive G hA with ⟨z, hz⟩
  let lp := w₀ ++ w₁
  let lq := w₁ ++ w₀
  let rp := v₁ ++ v₀
  let rq := v₀ ++ v₁
  have hlpq : lp.length = lq.length := by simp [lp, lq]; omega
  have hrpq : rp.length = rq.length := by simp [rp, rq]; omega
  have hp : R.toCFG.Derives [.nonterminal A]
      (lp.map .terminal ++ [.nonterminal A] ++ rp.map .terminal) :=
    derives_pump_compose hv₀ hv₁
  have hq : R.toCFG.Derives [.nonterminal A]
      (lq.map .terminal ++ [.nonterminal A] ++ rq.map .terminal) :=
    derives_pump_compose hv₁ hv₀
  refine not_isWordBounded_of_exp_family (lp.length + rp.length)
    (x.length + z.length + y.length) fun k ↦ ?_
  let f : (Fin k → Bool) → List T := fun bs ↦
    x ++ ((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten ++ z ++
      ((List.ofFn bs).reverse.map fun b ↦ if b then rp else rq).flatten ++ y
  refine ⟨f, ?_, fun bs ↦ ?_⟩
  · intro bs₁ bs₂ hEq
    have hdrop := congrArg (fun w ↦ (w.drop x.length).take (k * lp.length)) hEq
    have hextract : ∀ bs : Fin k → Bool,
        ((f bs).drop x.length).take (k * lp.length) =
          ((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten := by
      intro bs
      dsimp only [f]
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left]
      have hlen_l : (((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten).length =
          k * lp.length := by
        rw [length_block_flatten hlpq, List.length_ofFn]
      rw [← hlen_l, List.take_left]
    rw [hextract bs₁, hextract bs₂] at hdrop
    exact blockCode_injective hlpq hnc k hdrop
  · refine ⟨?_, ?_⟩
    · rw [FinCFG.mem_language_iff_mem_langFrom, FinCFG.mem_langFrom_iff]
      have hch := derives_pump_chain hp hq k bs
      have hplug : R.toCFG.Derives [.nonterminal A]
          ((((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten ++ z ++
            ((List.ofFn bs).reverse.map fun b ↦ if b then rp else rq).flatten).map .terminal) := by
        have h1 := ContextFreeGrammar.Derives.append
          (.refl ((((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten).map Symbol.terminal))
          ((FinCFG.mem_langFrom_iff R A z).1 hz)
        have h2 := ContextFreeGrammar.Derives.append h1
          (.refl ((((List.ofFn bs).reverse.map fun b ↦ if b then rp else rq).flatten).map
            Symbol.terminal))
        exact hch.trans (by simpa [List.map_append, List.append_assoc] using h2)
      have h1 := ContextFreeGrammar.Derives.append (.refl (x.map Symbol.terminal)) hplug
      have h2 := ContextFreeGrammar.Derives.append h1 (.refl (y.map Symbol.terminal))
      exact hxy.trans (by simpa [f, List.map_append, List.append_assoc] using h2)
    · have hlen_l : (((List.ofFn bs).map fun b ↦ if b then lp else lq).flatten).length =
          k * lp.length := by
        rw [length_block_flatten hlpq, List.length_ofFn]
      have hlen_r : (((List.ofFn bs).reverse.map fun b ↦ if b then rp else rq).flatten).length =
          k * rp.length := by
        rw [length_block_flatten hrpq, List.length_reverse, List.length_ofFn]
      simp only [f, List.length_append, hlen_l, hlen_r]
      nlinarith

/-- If `rightPumpCFG G.reduceCFG A` contains two non-commuting words for some active `A`, then
`L(G)` is not word-bounded. -/
theorem not_isWordBounded_of_noncomm_rightPump {T NT : Type} [Fintype NT] [DecidableEq NT]
    [DecidableEq T] (G : FinCFG T NT) {A : NT} (hA : A ∈ G.activeNT)
    {v₀ v₁ : List T} (hv₀ : v₀ ∈ (rightPumpCFG G.reduceCFG A).toCFG.language)
    (hv₁ : v₁ ∈ (rightPumpCFG G.reduceCFG A).toCFG.language) (hnc : v₀ ++ v₁ ≠ v₁ ++ v₀) :
    ¬ IsWordBounded G.toCFG.language := by
  let R := G.reduceCFG
  rw [← FinCFG.reduceCFG_language G]
  rw [FinCFG.mem_language_iff_mem_langFrom] at hv₀ hv₁
  rcases (rightPumpCFG_langFrom_spine_iff G A A v₀).1 hv₀ with ⟨u₀, hu₀⟩
  rcases (rightPumpCFG_langFrom_spine_iff G A A v₁).1 hv₁ with ⟨u₁, hu₁⟩
  rcases FinCFG.reduceCFG_active_reachable G hA with ⟨x, y, hxy⟩
  rcases FinCFG.reduceCFG_active_productive G hA with ⟨z, hz⟩
  let lp := u₁ ++ u₀
  let lq := u₀ ++ u₁
  let rp := v₀ ++ v₁
  let rq := v₁ ++ v₀
  have hlpq : lp.length = lq.length := by simp [lp, lq]; omega
  have hrpq : rp.length = rq.length := by simp [rp, rq]; omega
  have hp : R.toCFG.Derives [.nonterminal A]
      (lp.map .terminal ++ [.nonterminal A] ++ rp.map .terminal) :=
    derives_pump_compose hu₁ hu₀
  have hq : R.toCFG.Derives [.nonterminal A]
      (lq.map .terminal ++ [.nonterminal A] ++ rq.map .terminal) :=
    derives_pump_compose hu₀ hu₁
  refine not_isWordBounded_of_exp_family (lp.length + rp.length)
    (x.length + z.length + y.length) fun k ↦ ?_
  let f : (Fin k → Bool) → List T := fun bs ↦
    x ++ ((List.ofFn bs).reverse.map fun b ↦ if b then lp else lq).flatten ++ z ++
      ((List.ofFn bs).map fun b ↦ if b then rp else rq).flatten ++ y
  refine ⟨f, ?_, fun bs ↦ ?_⟩
  · intro bs₁ bs₂ hEq
    let prefLen := x.length + k * lp.length + z.length
    have hdrop := congrArg (fun w ↦ (w.drop prefLen).take (k * rp.length)) hEq
    have hextract : ∀ bs : Fin k → Bool,
        ((f bs).drop prefLen).take (k * rp.length) =
          ((List.ofFn bs).map fun b ↦ if b then rp else rq).flatten := by
      intro bs
      dsimp only [f]
      have hlen_l : (((List.ofFn bs).reverse.map fun b ↦ if b then lp else lq).flatten).length =
          k * lp.length := by
        rw [length_block_flatten hlpq, List.length_reverse, List.length_ofFn]
      have hlen_p :
          (x ++ ((List.ofFn bs).reverse.map fun b ↦ if b then lp else lq).flatten ++ z).length =
            prefLen := by
        simp only [prefLen, List.length_append, hlen_l]
      rw [List.append_assoc (x ++ _ ++ z), ← hlen_p, List.drop_left]
      have hlen_r : (((List.ofFn bs).map fun b ↦ if b then rp else rq).flatten).length =
          k * rp.length := by
        rw [length_block_flatten hrpq, List.length_ofFn]
      rw [← hlen_r, List.take_left]
    rw [hextract bs₁, hextract bs₂] at hdrop
    exact blockCode_injective hrpq hnc k hdrop
  · refine ⟨?_, ?_⟩
    · rw [FinCFG.mem_language_iff_mem_langFrom, FinCFG.mem_langFrom_iff]
      let bsRev : Fin k → Bool := fun i ↦ bs i.rev
      have hofFn_rev : List.ofFn bsRev = (List.ofFn bs).reverse := by
        refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_reverse, bsRev]
        congr 1
        ext
        simp only [Fin.val_rev, List.length_ofFn]
        simp only [List.length_ofFn, List.length_reverse] at hi₁ hi₂
        omega
      have hch := derives_pump_chain hp hq k bsRev
      rw [hofFn_rev, List.reverse_reverse] at hch
      have hplug : R.toCFG.Derives [.nonterminal A]
          ((((List.ofFn bs).reverse.map fun b ↦ if b then lp else lq).flatten ++ z ++
            ((List.ofFn bs).map fun b ↦ if b then rp else rq).flatten).map .terminal) := by
        have h1 := ContextFreeGrammar.Derives.append
          (.refl ((((List.ofFn bs).reverse.map fun b ↦ if b then lp else lq).flatten).map
            Symbol.terminal))
          ((FinCFG.mem_langFrom_iff R A z).1 hz)
        have h2 := ContextFreeGrammar.Derives.append h1
          (.refl ((((List.ofFn bs).map fun b ↦ if b then rp else rq).flatten).map
            Symbol.terminal))
        exact hch.trans (by simpa [List.map_append, List.append_assoc] using h2)
      have h1 := ContextFreeGrammar.Derives.append (.refl (x.map Symbol.terminal)) hplug
      have h2 := ContextFreeGrammar.Derives.append h1 (.refl (y.map Symbol.terminal))
      exact hxy.trans (by simpa [f, List.map_append, List.append_assoc] using h2)
    · have hlen_l : (((List.ofFn bs).reverse.map fun b ↦ if b then lp else lq).flatten).length =
          k * lp.length := by
        rw [length_block_flatten hlpq, List.length_reverse, List.length_ofFn]
      have hlen_r : (((List.ofFn bs).map fun b ↦ if b then rp else rq).flatten).length =
          k * rp.length := by
        rw [length_block_flatten hrpq, List.length_ofFn]
      simp only [f, List.length_append, hlen_l, hlen_r]
      nlinarith

end Papers.arxiv_2608_24259
