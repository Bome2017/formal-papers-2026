module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.Backreferences
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Backreference Translation Examples (`main.tex:894-918`)

This module verifies the four worked examples in Section 7.1 (`main.tex:894-918`):

* `example_backref_1` (`main.tex:894-897`): `⟨a^*⟩_1 ⟨b \1 c^*⟩_2 \2` ↔ pure sregex
  `a^{*_1} (b a^{*_1} c^{*_2}) (b a^{*_1} c^{*_2})`.
* `example_backref_2` (`main.tex:899-905`): `⟨aaa^*⟩_1 \1 \1^*` ↔ full sregex
  `(a a a^{*_1}) (a a a^{*_1}) (a a a^{*_1})_\uparrow^{*_2}` = `{ a^{mn} | m, n ≥ 2 }`
  = `{ a^k | k > 1 ∧ ¬ Nat.Prime k }`.
* `example_backref_3` (`main.tex:909-912`): `(a | ⟨b⟩_1) c \1^*` ↔ full sregex
  `(a |_1 b) c (∅ |_1 b)_\uparrow^{*_2}` = `ac | bcb^*`.
* `example_backref_4` (`main.tex:916-918`): pure sregex `a^{*_1} b^{*_1}` recognizes
  `{ a^n b^n | n ≥ 0 }` (noting the typo `n ≤ 0` for `n ≥ 0` in `main.tex:917`).

## Main results

* `Papers.arxiv_2608_18007.example_backref_1`, `Papers.arxiv_2608_18007.example_backref_2`,
  `Papers.arxiv_2608_18007.example_backref_3`, `Papers.arxiv_2608_18007.example_backref_4`.
-/

public section

namespace Papers.arxiv_2608_18007

universe u

section BackrefExamples

private theorem evalBackrefReset_star_char {α : Type u} (a : α) (m m' : ℕ → Option (List α))
    (w : List α) :
    BackrefEvalReset (.star (.char a)) m w m' ↔ m' = m ∧ ∃ n : ℕ, w = List.replicate n a := by
  constructor
  · intro h
    cases h with
    | star_zero => exact ⟨rfl, 0, rfl⟩
    | @star_succ _ _ _ n us ms w_last hws hlast =>
      cases hlast
      have hres : resetEnv (BackrefRegex.char a).groups m = m := rfl
      rw [hres]
      have hws_eq : List.ofFn us = List.replicate n [a] := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        have hi : i < n := by simpa using h1
        have h := hws ⟨i, hi⟩
        generalize hu_eq : us ⟨i, hi⟩ = ui at h
        generalize hm_eq : ms ⟨i, hi⟩ = mi at h
        cases h
        simp [← hu_eq]
      have hflat : (List.replicate n [a]).flatten = List.replicate n a := by
        induction n with
        | zero => rfl
        | succ k _ => simp [List.replicate_succ]
      refine ⟨rfl, n + 1, ?_⟩
      rw [hws_eq, hflat, List.replicate_succ']
  · rintro ⟨rfl, n, rfl⟩
    cases n with
    | zero => exact .star_zero
    | succ k =>
      rw [List.replicate_succ']
      have hflat : (List.ofFn (fun _ : Fin k => [a])).flatten = List.replicate k a := by
        have : List.ofFn (fun _ : Fin k => [a]) = List.replicate k [a] := by
          refine List.ext_getElem (by simp) fun i h1 h2 => by simp
        rw [this]
        induction k with
        | zero => rfl
        | succ k _ => simp [List.replicate_succ]
      rw [← hflat]
      exact .star_succ (ms := fun _ => _) (fun _ => .char a _) (.char a _)

/-- **Section 7.1, Example 1 (`main.tex:894-897`)**: the backreference regex
`⟨a^*⟩_1 ⟨b \1 c^*⟩_2 \2` satisfies `NoStarCrossingBackref`, has identical iteration-reset and
persistent-memory languages, and is equivalent to the pure sregex
`a^{*_1} (b a^{*_1} c^{*_2}) (b a^{*_1} c^{*_2})`. -/
theorem example_backref_1 {α : Type u} (a b c : α) :
    let e : BackrefRegex α :=
      .concat (.group 1 (.star (.char a)))
        (.concat (.group 2 (.concat (.char b) (.concat (.ref 1) (.star (.char c))))) (.ref 2))
    let s : PureSRegex α ℕ :=
      let g2 : PureSRegex α ℕ :=
        .concat (.char b) (.concat (.star 1 (.char a)) (.star 2 (.char c)))
      .concat (.star 1 (.char a)) (.concat g2 g2)
    e.NoStarCrossingBackref ∧ e.langReset = e.langPersist ∧ s.lang = e.langReset := by
  intro e s
  have hnsc : e.NoStarCrossingBackref := by
    simp [e, BackrefRegex.noStarCrossingBackref_iff, BackrefRegex.noStarCrossingAux_concat,
      BackrefRegex.noStarCrossingAux_group, BackrefRegex.noStarCrossingAux_star,
      BackrefRegex.noStarCrossingAux_ref]
  have hng : e.NoGroupInStar := by
    simp [e, BackrefRegex.noGroupInStar_concat, BackrefRegex.noGroupInStar_group,
      BackrefRegex.noGroupInStar_star]
  refine ⟨hnsc, BackrefRegex.langReset_eq_langPersist_of_noGroupInStar hng, ?_⟩
  ext w
  rw [PureSRegex.mem_lang_iff, BackrefRegex.mem_langReset_iff]
  constructor
  · rintro ⟨I, C, hev⟩
    simp only [s, Concretization.evalPure_concat_eq_some, Concretization.evalPure_char,
      evalPure_star_char, Option.some.injEq] at hev
    rcases hev with ⟨w₁, w₂, rfl, ⟨u₁, u₂, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩,
      ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    set n := (C.star 1 C.init).length
    set m := (C.star 2 C.init).length
    have h1 : BackrefEvalReset (.star (.char a)) (fun _ => none) (List.replicate n a)
        (fun _ => none) := (evalBackrefReset_star_char a _ _ _).mpr ⟨rfl, n, rfl⟩
    have h1g := BackrefEvalReset.group (k := 1) h1
    have h3 : BackrefEvalReset (.star (.char c)) (Function.update (fun _ => none) 1
        (some (List.replicate n a))) (List.replicate m c)
        (Function.update (fun _ => none) 1 (some (List.replicate n a))) :=
      (evalBackrefReset_star_char c _ _ _).mpr ⟨rfl, m, rfl⟩
    have h2b : BackrefEvalReset (.concat (.char b) (.concat (.ref 1) (.star (.char c))))
        (Function.update (fun _ => none) 1 (some (List.replicate n a)))
        ([b] ++ (List.replicate n a ++ List.replicate m c))
        (Function.update (fun _ => none) 1 (some (List.replicate n a))) :=
      .concat (.char b _) (.concat (.ref (by simp)) h3)
    have h2g := BackrefEvalReset.group (k := 2) h2b
    exact ⟨_, .concat h1g (.concat h2g (.ref (by simp)))⟩
  · rintro ⟨mf, hev⟩
    dsimp only [e] at hev
    cases hev with
    | concat h1 hrest =>
      cases h1 with
      | group h1' =>
        obtain ⟨rfl, n, rfl⟩ := (evalBackrefReset_star_char a _ _ _).mp h1'
        cases hrest with
        | concat h2 href2 =>
          cases h2 with
          | group h2' =>
            cases h2' with
            | concat hb hbc =>
              cases hb
              cases hbc with
              | concat href1 hc =>
                cases href1 with
                | ref hk1 =>
                  simp only [Function.update_self, Option.some.injEq] at hk1
                  subst hk1
                  obtain ⟨rfl, m, rfl⟩ := (evalBackrefReset_star_char c _ _ _).mp hc
                  cases href2 with
                  | ref hk2 =>
                    simp only [Function.update_self, Option.some.injEq] at hk2
                    subst hk2
                    let C : Concretization ℕ ℕ :=
                      { init := 0
                        alt := fun _ _ => .left
                        star := fun l _ =>
                          if l = 1 then List.replicate n 0
                          else if l = 2 then List.replicate m 0
                          else [] }
                    refine ⟨ℕ, C, ?_⟩
                    simp [s, Concretization.evalPure_concat_eq_some, Concretization.evalPure_char,
                      evalPure_star_char, C]

/-- **Section 7.1, Example 2 (`main.tex:899-905`)**: the backreference regex
`⟨aaa^*⟩_1 \1 \1^*` has identical iteration-reset and persistent-memory languages, is equivalent
to the full sregex `(a a a^{*_1}) (a a a^{*_1}) (a a a^{*_1})_\uparrow^{*_2}`, and recognizes
`{ a^{mn} | m, n ≥ 2 } = { a^k | k > 1 ∧ ¬ Nat.Prime k }`. -/
theorem example_backref_2 {α : Type u} (a : α) :
    let e : BackrefRegex α :=
      .concat (.group 1 (.concat (.char a) (.concat (.char a) (.star (.char a)))))
        (.concat (.ref 1) (.star (.ref 1)))
    let blk : FullSRegex α ℕ := .concat (.char a) (.concat (.char a) (.star 1 (.char a)))
    let s : FullSRegex α ℕ := .concat blk (.concat blk (.star 2 (.up blk)))
    e.langReset = e.langPersist ∧
    s.lang = e.langReset ∧
    s.lang = { w | ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ w = List.replicate (m * n) a } ∧
    s.lang = { w | ∃ k : ℕ, 1 < k ∧ ¬ Nat.Prime k ∧ w = List.replicate k a } := by
  intro e blk s
  have hng : e.NoGroupInStar := by
    simp [e, BackrefRegex.noGroupInStar_concat, BackrefRegex.noGroupInStar_group,
      BackrefRegex.noGroupInStar_star]
  have hrep_flat : ∀ (k d : ℕ), (List.replicate k (List.replicate d a)).flatten =
      List.replicate (k * d) a := by
    intro k d
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm,
        List.replicate_add]
  have h_s_eq : s.lang = { w | ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ w = List.replicate (m * n) a } := by
    ext w
    rw [FullSRegex.mem_lang_iff]
    constructor
    · rintro ⟨I, C, hfull, hinj, hev⟩
      have hblk : ∀ x, C.evalFull hfull blk x =
          some (List.replicate ((C.star 1 x).length + 2) a) := by
        intro x
        have h1 : C.evalFull hfull (.star 1 (.char a)) x =
            some (List.replicate (C.star 1 x).length a) := by
          rw [show FullSRegex.star 1 (.char a) = FullSRegex.ofPure (.star 1 (.char a)) from rfl,
            Concretization.evalFull_ofPure, evalPure_star_char]
        rw [Concretization.evalFull_concat_eq_some]
        refine ⟨[a], [a] ++ List.replicate (C.star 1 x).length a,
          Concretization.evalFull_char _ _ _ _, ?_, by simp [List.replicate_succ]⟩
        rw [Concretization.evalFull_concat_eq_some]
        exact ⟨[a], List.replicate (C.star 1 x).length a,
          Concretization.evalFull_char _ _ _ _, h1, rfl⟩
      simp only [s, Concretization.evalFull_concat_eq_some, hblk, Option.some.injEq] at hev
      rcases hev with ⟨_, w₂, rfl, ⟨_, w₃, rfl, hstar, rfl⟩, rfl⟩
      rw [Concretization.evalFull_star_eq_some] at hstar
      rcases hstar with ⟨ws, hmapM, rfl⟩
      rw [Concretization.list_mapM_option_eq_some] at hmapM
      rcases hmapM with ⟨hlen, hget⟩
      set m := (C.star 1 C.init).length + 2
      set k := (C.star 2 C.init).length
      have hws : ws = List.replicate k (List.replicate m a) := by
        refine List.ext_getElem (by simp [hlen, k]) fun idx hidx1 hidx2 => ?_
        have hidx' : idx < (C.star 2 C.init).length := by omega
        have hpar : C.parent hfull ((C.star 2 C.init)[idx]'hidx') = C.init :=
          C.parent_eq_of_edge hfull hinj (by
            rw [Concretization.edge_iff]; exact ⟨2, List.getElem_mem hidx'⟩)
        have hg := hget idx hidx'
        rw [Concretization.evalFull_up, hpar, hblk] at hg
        simp only [Option.some.injEq] at hg
        rw [List.getElem_replicate]
        exact hg.symm
      refine ⟨m, k + 2, by omega, by omega, ?_⟩
      rw [hws, hrep_flat, ← List.replicate_add, ← List.replicate_add]
      congr 1; ring
    · rintro ⟨m, n, hm, hn, rfl⟩
      let deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ := fun _ _ l =>
        if l = 1 then m - 2 else if l = 2 then n - 2 else 0
      let C := spineConcr (Function.Embedding.refl ℕ) (fun _ _ => .left) deg
      have hfull := spineConcr_isFull (Function.Embedding.refl ℕ) (fun _ _ => .left) deg
      have hinj := spineConcr_isInjective (Function.Embedding.refl ℕ) (fun _ _ => .left) deg
      refine ⟨SpinePathWorld deg, C, hfull, hinj, ?_⟩
      have hblk : ∀ x : SpinePathWorld deg, C.evalFull hfull blk x = some (List.replicate m a) := by
        intro x
        have h1 : C.evalFull hfull (.star 1 (.char a)) x =
            some (List.replicate (m - 2) a) := by
          rw [show FullSRegex.star 1 (.char a) = FullSRegex.ofPure (.star 1 (.char a)) from rfl,
            Concretization.evalFull_ofPure, evalPure_star_char]
          have hs1 := spineConcr_star_pos (Function.Embedding.refl ℕ) (fun _ _ => .left) deg
            (l := 1) le_rfl x
          simp only [Function.Embedding.refl_apply] at hs1
          simp [C, hs1, deg]
        rw [Concretization.evalFull_concat_eq_some]
        refine ⟨[a], [a] ++ List.replicate (m - 2) a, Concretization.evalFull_char _ _ _ _, ?_, ?_⟩
        · rw [Concretization.evalFull_concat_eq_some]
          exact ⟨[a], List.replicate (m - 2) a, Concretization.evalFull_char _ _ _ _, h1, rfl⟩
        · have hm' : m = (m - 2) + 1 + 1 := by omega
          conv_lhs => rw [hm']
          simp [List.replicate_succ]
      rw [Concretization.evalFull_concat_eq_some]
      refine ⟨List.replicate m a, List.replicate m a ++ List.replicate ((n - 2) * m) a,
        hblk C.init, ?_, ?_⟩
      · rw [Concretization.evalFull_concat_eq_some]
        refine ⟨List.replicate m a, List.replicate ((n - 2) * m) a, hblk C.init, ?_, rfl⟩
        rw [Concretization.evalFull_star_eq_some]
        refine ⟨List.replicate (n - 2) (List.replicate m a), ?_, (hrep_flat (n - 2) m).symm⟩
        rw [Concretization.list_mapM_option_eq_some]
        have hstar_len : (C.star 2 C.init).length = n - 2 := by
          have hs2 := spineConcr_star_pos (Function.Embedding.refl ℕ) (fun _ _ => .left) deg
            (l := 2) (by omega) C.init
          simp only [Function.Embedding.refl_apply] at hs2
          simp [C, hs2, deg]
        refine ⟨by simp [hstar_len], fun idx hidx => ?_⟩
        rw [Concretization.evalFull_up, hblk, List.getElem_replicate]
      · rw [← List.replicate_add, ← List.replicate_add]
        congr 1
        rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
        simp only [Nat.add_sub_cancel_left]
        ring
  have h_e_eq : e.langReset = { w | ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ w = List.replicate (m * n) a } := by
    ext w
    rw [BackrefRegex.mem_langReset_iff]
    constructor
    · rintro ⟨mf, hev⟩
      dsimp only [e] at hev
      cases hev with
      | concat h1 hrest =>
        cases h1 with
        | group h1' =>
          cases h1' with
          | concat ha1 h1'' =>
            cases ha1
            cases h1'' with
            | concat ha2 hs1 =>
              cases ha2
              obtain ⟨rfl, k, rfl⟩ := (evalBackrefReset_star_char a _ _ _).mp hs1
              set u := [a] ++ ([a] ++ List.replicate k a)
              have hu_eq : u = List.replicate (k + 2) a := by simp [u, List.replicate_succ]
              cases hrest with
              | concat href1 hstar =>
                cases href1 with
                | ref hk1 =>
                  simp only [Function.update_self, Option.some.injEq] at hk1
                  subst hk1
                  cases hstar with
                  | star_zero =>
                    refine ⟨k + 2, 2, by omega, le_rfl, ?_⟩
                    simp [hu_eq, Nat.mul_two]
                  | @star_succ _ _ _ cnt us ms w_last hws hlast =>
                    cases hlast with
                    | ref hkl =>
                      simp only [resetEnv_apply, BackrefRegex.groups_ref, List.not_mem_nil,
                        ↓reduceIte,
                        Function.update_self, Option.some.injEq] at hkl
                      subst hkl
                      have hws' : List.ofFn us = List.replicate cnt u := by
                        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
                        have hi : i < cnt := by simpa using h1
                        have h := hws ⟨i, hi⟩
                        generalize hu_eq : us ⟨i, hi⟩ = ui at h
                        generalize hm_eq : ms ⟨i, hi⟩ = mi at h
                        cases h with
                        | ref hkx =>
                          simp only [resetEnv_apply, BackrefRegex.groups_ref, List.not_mem_nil,
                        ↓reduceIte,
                            Function.update_self, Option.some.injEq] at hkx
                          simp [← hu_eq, hkx]
                      refine ⟨k + 2, cnt + 3, by omega, by omega, ?_⟩
                      rw [hws', hu_eq, hrep_flat, ← List.replicate_add, ← List.replicate_add,
                        ← List.replicate_add]
                      congr 1; ring
    · rintro ⟨m, n, hm, hn, rfl⟩
      have h1' : BackrefEvalReset (.concat (.char a) (.concat (.char a) (.star (.char a))))
          (fun _ => none) (List.replicate m a) (fun _ => none) := by
        have hm' : List.replicate m a = [a] ++ ([a] ++ List.replicate (m - 2) a) := by
          have : m = (m - 2) + 1 + 1 := by omega
          conv_lhs => rw [this]
          simp [List.replicate_succ]
        rw [hm']
        exact .concat (.char a _) (.concat (.char a _)
          ((evalBackrefReset_star_char a _ _ _).mpr ⟨rfl, m - 2, rfl⟩))
      have h1g := BackrefEvalReset.group (k := 1) h1'
      set env₁ : ℕ → Option (List α) :=
        Function.update (fun _ => none) 1 (some (List.replicate m a))
      have hstar : BackrefEvalReset (.star (.ref 1)) env₁
          (List.replicate ((n - 2) * m) a) env₁ := by
        cases hnm : n - 2 with
        | zero => simpa using BackrefEvalReset.star_zero
        | succ k =>
          have hof : List.ofFn (fun _ : Fin k => List.replicate m a) =
              List.replicate k (List.replicate m a) :=
            List.ext_getElem (by simp) fun _ _ _ => by simp
          rw [show (k + 1) * m = k * m + m by ring, List.replicate_add, ← hrep_flat k m, ← hof]
          exact .star_succ (ms := fun _ => env₁)
            (fun _ => .ref (by simp [env₁]))
            (.ref (by simp [env₁]))
      refine ⟨env₁, ?_⟩
      have hmul : List.replicate (m * n) a =
          List.replicate m a ++ (List.replicate m a ++ List.replicate ((n - 2) * m) a) := by
        rw [← List.replicate_add, ← List.replicate_add]
        congr 1
        rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
        simp only [Nat.add_sub_cancel_left]
        ring
      rw [hmul]
      exact .concat h1g (.concat (.ref (by simp [env₁])) hstar)
  refine ⟨BackrefRegex.langReset_eq_langPersist_of_noGroupInStar hng, h_s_eq.trans h_e_eq.symm,
    h_s_eq, ?_⟩
  rw [h_s_eq]
  ext w
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    refine ⟨m * n, by nlinarith, ?_, rfl⟩
    intro hp
    rcases (Nat.dvd_prime hp).mp ⟨n, rfl⟩ with h1 | h2
    · omega
    · nlinarith
  · rintro ⟨k, hk1, hnp, rfl⟩
    obtain ⟨m, hmdvd, hm2, hm_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    rcases hmdvd with ⟨n, rfl⟩
    have hn2 : 2 ≤ n := by nlinarith
    exact ⟨m, n, hm2, hn2, rfl⟩

/-- **Section 7.1, Example 3 (`main.tex:909-912`)**: the backreference regex
`(a | ⟨b⟩_1) c \1^*` has identical iteration-reset and persistent-memory languages, is equivalent
to the full sregex `(a |_1 b) c (∅ |_1 b)_\uparrow^{*_2}`, and recognizes `ac | bcb^*`. -/
theorem example_backref_3 {α : Type u} (a b c : α) :
    let e : BackrefRegex α :=
      .concat (.alt (.char a) (.group 1 (.char b))) (.concat (.char c) (.star (.ref 1)))
    let s : FullSRegex α ℕ :=
      .concat (.alt 1 (.char a) (.char b))
        (.concat (.char c) (.star 2 (.up (.alt 1 .empty (.char b)))))
    e.langReset = e.langPersist ∧
    s.lang = e.langReset ∧
    s.lang = { w | w = [a, c] ∨ ∃ n : ℕ, w = b :: c :: List.replicate n b } := by
  intro e s
  have hng : e.NoGroupInStar := by
    simp [e, BackrefRegex.noGroupInStar_concat, BackrefRegex.noGroupInStar_alt,
      BackrefRegex.noGroupInStar_group, BackrefRegex.noGroupInStar_star]
  have hrep1 : ∀ n : ℕ, (List.replicate n [b]).flatten = List.replicate n b := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have h_s_eq : s.lang = { w | w = [a, c] ∨ ∃ n : ℕ, w = b :: c :: List.replicate n b } := by
    ext w
    rw [FullSRegex.mem_lang_iff]
    constructor
    · rintro ⟨I, C, hfull, hinj, hev⟩
      simp only [s, Concretization.evalFull_concat_eq_some, Concretization.evalFull_alt_eq,
        Concretization.evalFull_char, Concretization.evalFull_star_eq_some] at hev
      rcases hev with ⟨w₁, w₂, hw₁, ⟨w_c, w₃, hwc, ⟨ws, hmapM, rfl⟩, rfl⟩, rfl⟩
      simp only [Option.some.injEq] at hwc
      subst hwc
      rw [Concretization.list_mapM_option_eq_some] at hmapM
      rcases hmapM with ⟨hlen, hget⟩
      cases halt : C.alt 1 C.init with
      | left =>
        simp only [halt, Choice.apply_left, Option.some.injEq] at hw₁
        subst hw₁
        have hws_nil : ws = [] := by
          cases hst : C.star 2 C.init with
          | nil =>
            rw [hst] at hlen; exact List.eq_nil_of_length_eq_zero hlen.symm
          | cons ci rest =>
            have h0 : 0 < (C.star 2 C.init).length := by simp [hst]
            have hg := hget 0 h0
            have hpar : C.parent hfull ((C.star 2 C.init)[0]'h0) = C.init :=
              C.parent_eq_of_edge hfull hinj (by
                rw [Concretization.edge_iff]; exact ⟨2, List.getElem_mem h0⟩)
            rw [Concretization.evalFull_up, hpar, Concretization.evalFull_alt_eq, halt] at hg
            simp at hg
        exact Or.inl (by simp [hws_nil])
      | right =>
        simp only [halt, Choice.apply_right, Option.some.injEq] at hw₁
        subst hw₁
        have hws : ws = List.replicate (C.star 2 C.init).length [b] := by
          refine List.ext_getElem (by simp [hlen]) fun idx hidx1 hidx2 => ?_
          have hidx' : idx < (C.star 2 C.init).length := by omega
          have hpar : C.parent hfull ((C.star 2 C.init)[idx]'hidx') = C.init :=
            C.parent_eq_of_edge hfull hinj (by
              rw [Concretization.edge_iff]; exact ⟨2, List.getElem_mem hidx'⟩)
          have hg := hget idx hidx'
          rw [Concretization.evalFull_up, hpar, Concretization.evalFull_alt_eq, halt] at hg
          simp only [Choice.apply_right, Concretization.evalFull_char, Option.some.injEq] at hg
          simp [hg]
        exact Or.inr ⟨(C.star 2 C.init).length, by simp [hws, hrep1]⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · let deg0 : ℕ → List (ℕ × ℕ) → ℕ → ℕ := fun _ _ _ => 0
        let C := spineConcr (Function.Embedding.refl ℕ) (fun _ _ => .left) deg0
        have hfull := spineConcr_isFull (Function.Embedding.refl ℕ) (fun _ _ => .left) deg0
        have hinj := spineConcr_isInjective (Function.Embedding.refl ℕ) (fun _ _ => .left) deg0
        refine ⟨SpinePathWorld deg0, C, hfull, hinj, ?_⟩
        have halt1 : ∀ x, C.alt 1 x = .left := fun x => by
          have := spineConcr_alt_apply (Function.Embedding.refl ℕ) (fun _ _ => .left) deg0 1 x
          simpa only [Function.Embedding.refl_apply] using this
        have hst2 : C.star 2 C.init = [] := by
          have := spineConcr_star_pos (Function.Embedding.refl ℕ) (fun _ _ => .left) deg0
            (l := 2) (by omega) C.init
          simpa only [Function.Embedding.refl_apply, deg0, List.finRange_zero, List.map_nil]
            using this
        rw [Concretization.evalFull_concat_eq_some]
        refine ⟨[a], [c], ?_, ?_, rfl⟩
        · rw [Concretization.evalFull_alt_eq, halt1]; simp
        · rw [Concretization.evalFull_concat_eq_some]
          refine ⟨[c], [], Concretization.evalFull_char _ _ _ _, ?_, by simp⟩
          rw [Concretization.evalFull_star_eq_some]
          refine ⟨[], ?_, rfl⟩
          simp [hst2]
      · let deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ := fun _ _ l => if l = 2 then n else 0
        let C := spineConcr (Function.Embedding.refl ℕ) (fun _ _ => .right) deg
        have hfull := spineConcr_isFull (Function.Embedding.refl ℕ) (fun _ _ => .right) deg
        have hinj := spineConcr_isInjective (Function.Embedding.refl ℕ) (fun _ _ => .right) deg
        refine ⟨SpinePathWorld deg, C, hfull, hinj, ?_⟩
        have halt1 : ∀ x, C.alt 1 x = .right := fun x => by
          have := spineConcr_alt_apply (Function.Embedding.refl ℕ) (fun _ _ => .right) deg 1 x
          simpa only [Function.Embedding.refl_apply] using this
        rw [Concretization.evalFull_concat_eq_some]
        refine ⟨[b], [c] ++ List.replicate n b, ?_, ?_, by simp⟩
        · rw [Concretization.evalFull_alt_eq, halt1]; simp
        · rw [Concretization.evalFull_concat_eq_some]
          refine ⟨[c], List.replicate n b, Concretization.evalFull_char _ _ _ _, ?_, rfl⟩
          rw [Concretization.evalFull_star_eq_some]
          refine ⟨List.replicate n [b], ?_, (hrep1 n).symm⟩
          rw [Concretization.list_mapM_option_eq_some]
          have hlen : (C.star 2 C.init).length = n := by
            have := spineConcr_star_pos (Function.Embedding.refl ℕ) (fun _ _ => .right) deg
              (l := 2) (by omega) C.init
            simp only [Function.Embedding.refl_apply] at this
            simp [C, this, deg]
          refine ⟨by simp [hlen], fun idx hidx => ?_⟩
          rw [Concretization.evalFull_up, Concretization.evalFull_alt_eq, halt1]
          simp
  have h_e_eq : e.langReset = { w | w = [a, c] ∨ ∃ n : ℕ, w = b :: c :: List.replicate n b } := by
    ext w
    rw [BackrefRegex.mem_langReset_iff]
    constructor
    · rintro ⟨mf, hev⟩
      dsimp only [e] at hev
      cases hev with
      | concat h1 hrest =>
        cases hrest with
        | concat hc hstar =>
          cases hc
          cases h1 with
          | alt_left ha =>
            cases ha
            cases hstar with
            | star_zero => exact Or.inl rfl
            | star_succ _ hlast => cases hlast with | ref h => simp at h
          | alt_right hb =>
            cases hb with
            | group hb' =>
              cases hb'
              cases hstar with
              | star_zero => exact Or.inr ⟨0, rfl⟩
              | @star_succ _ _ _ cnt us ms w_last hws hlast =>
                cases hlast with
                | ref hkl =>
                  simp only [resetEnv_apply, BackrefRegex.groups_ref, List.not_mem_nil,
                        ↓reduceIte,
                    Function.update_self, Option.some.injEq] at hkl
                  subst hkl
                  have hws_rep : List.ofFn us = List.replicate cnt [b] := by
                    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
                    have hi : i < cnt := by simpa using h1
                    have h := hws ⟨i, hi⟩
                    generalize hu_eq : us ⟨i, hi⟩ = ui at h
                    generalize hm_eq : ms ⟨i, hi⟩ = mi at h
                    cases h with
                    | ref hkx =>
                      simp only [resetEnv_apply, BackrefRegex.groups_ref, List.not_mem_nil,
                        ↓reduceIte,
                        Function.update_self, Option.some.injEq] at hkx
                      simp [← hu_eq, hkx]
                  refine Or.inr ⟨cnt + 1, ?_⟩
                  simp [hws_rep, hrep1, List.replicate_succ']
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨fun _ => none, .concat (.alt_left (.char a _)) (.concat (.char c _) .star_zero)⟩
      · set env₁ : ℕ → Option (List α) := Function.update (fun _ => none) 1 (some [b])
        refine ⟨env₁, ?_⟩
        have hstar : BackrefEvalReset (.star (.ref 1)) env₁ (List.replicate n b) env₁ := by
          cases n with
          | zero => exact .star_zero
          | succ k =>
            have hof : List.ofFn (fun _ : Fin k => [b]) = List.replicate k [b] :=
              List.ext_getElem (by simp) fun _ _ _ => by simp
            rw [List.replicate_succ', ← hrep1 k, ← hof]
            exact .star_succ (ms := fun _ => env₁)
              (fun _ => .ref (by simp [env₁]))
              (.ref (by simp [env₁]))
        simpa using BackrefEvalReset.concat (.alt_right (.group (.char b _)))
          (.concat (.char c _) hstar)
  exact ⟨BackrefRegex.langReset_eq_langPersist_of_noGroupInStar hng, h_s_eq.trans h_e_eq.symm,
    h_s_eq⟩

/-- **Section 7.1, Example 4 (`main.tex:916-918`)**: the pure sregex `a^{*_1} b^{*_1}` recognizes
`{ a^n b^n | n ≥ 0 }` (note: `main.tex:917` prints `n ≤ 0`, a clear typographical error for
`n ≥ 0`). -/
theorem example_backref_4 {α : Type u} (a b : α) :
    (PureSRegex.concat (.star 1 (.char a)) (.star 1 (.char b))).lang =
      { w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b } := by
  ext w
  rw [PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hev⟩
    simp only [Concretization.evalPure_concat_eq_some, evalPure_star_char, Option.some.injEq] at hev
    rcases hev with ⟨_, _, rfl, rfl, rfl⟩
    exact ⟨(C.star 1 C.init).length, rfl⟩
  · rintro ⟨n, rfl⟩
    let C : Concretization ℕ ℕ :=
      { init := 0
        alt := fun _ _ => .left
        star := fun _ _ => List.replicate n 0 }
    refine ⟨ℕ, C, ?_⟩
    simp [Concretization.evalPure_concat_eq_some, evalPure_star_char, C]

end BackrefExamples

end Papers.arxiv_2608_18007

end
