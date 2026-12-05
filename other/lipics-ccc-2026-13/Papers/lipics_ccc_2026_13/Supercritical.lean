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

public import Papers.lipics_ccc_2026_13.Lifting
public import Papers.lipics_ccc_2026_13.SupercriticalFormula

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supercritical Size–Depth Tradeoffs for `Res(⊕)` (§6.2)

Formalizes Section 6.2 (Theorem 6.4 / Theorem 1.4 and Corollary 6.5 / Corollary 1.5):

- `exists_resRefutation_liftCNF_maj3`: lifting a width-`W`, size-`S` resolution refutation of `φ`
  to a resolution refutation of `(φ.map List.dedup) ∘ MAJ₃` of size at most `8 * 3 ^ W * S`.
- `ResXorRefutation.pullback`: projecting a `Res(⊕)` refutation of a relabeled formula along an
  injective variable embedding without increasing size or depth.
- **Theorem 6.4 / Theorem 1.4 (`exists_supercritical_resXor_size_depth`)**: polynomial-size
  `n`-variable formulas `ψ_n` admitting polynomial-size resolution refutations such that every
  `Res(⊕)` refutation of size at most `S` has depth at least `Ω(n^2 / (log^2 n * log S))`.
- **Corollary 6.5 / Corollary 1.5 (`depth_bounded_resXor_not_pSimulates_resolution`)**: for every
  `d(n) = o(n^2 / log^4 n)`, Depth-`d(n)` `Res(⊕)` requires superpolynomial size on `ψ_n` and
  does not polynomially simulate resolution.
-/

public section

namespace Papers.lipics_ccc_2026_13

open Cslib.Logic.PL

/-! ### Deduplication, relabeling, and lifting resolution refutations across `MAJ₃` -/

/-- Deduplicating clauses of `φ` does not change `RefutableInWidthDepth`. -/
private theorem resDerivesWD_of_dedup {V : Type*} [DecidableEq V] {φ : CNF V} {w d : ℕ}
    {c : Clause V} (h : ResDerivesWD (φ.map List.dedup) w d c) :
    ∃ c' : Clause V, (∀ l, l ∈ c' ↔ l ∈ c) ∧ ResDerivesWD φ w d c' := by
  induction h with
  | mem hc hw =>
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have hiff : ∀ l, l ∈ c₀ ↔ l ∈ c₀.dedup := fun l => (List.mem_dedup).symm
    have hweq : Clause.width c₀ = Clause.width c₀.dedup := by
      simp only [Clause.width]
      congr 1; ext l; simp only [List.mem_toFinset, hiff]
    exact ⟨c₀, hiff, .mem hc₀ (hweq ▸ hw)⟩
  | @resolvent d₀ c₁ c₂ v _ _ hv₁ hv₂ hw ih₁ ih₂ =>
    obtain ⟨c₁', h₁, hd₁⟩ := ih₁
    obtain ⟨c₂', h₂, hd₂⟩ := ih₂
    have hiff : ∀ l, l ∈ c₁'.resolvent c₂' v ↔ l ∈ c₁.resolvent c₂ v := fun l => by
      simp only [Clause.mem_resolvent, h₁, h₂]
    have hweq : (c₁'.resolvent c₂' v).width = (c₁.resolvent c₂ v).width := by
      simp only [Clause.width]
      congr 1; ext l; simp [hiff]
    exact ⟨c₁'.resolvent c₂' v, hiff,
      .resolvent v hd₁ hd₂ ((h₁ _).2 hv₁) ((h₂ _).2 hv₂) (hweq ▸ hw)⟩

private theorem refutableInWidthDepth_of_dedup {V : Type*} [DecidableEq V] {φ : CNF V} {w h : ℕ}
    (hder : RefutableInWidthDepth (φ.map List.dedup) w h) : RefutableInWidthDepth φ w h := by
  obtain ⟨c', hc', hd⟩ := resDerivesWD_of_dedup hder
  have hnil : c' = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil ((hc' l).1 hl)
  change ResDerivesWD φ w h []
  rwa [hnil] at hd

/-- Length of `liftClause maj3CNF C` is `3 ^ C.length`. -/
theorem length_liftClause_maj3 {m : ℕ} (C : Clause (Fin m)) :
    (liftClause maj3CNF C).length = 3 ^ C.length := by
  induction C with
  | nil => simp [liftClause_nil]
  | cons l rest ih =>
    simp only [liftClause_cons, length_cnfOr, List.length_cons, pow_succ']
    have h3 : ((maj3CNF.cnf l.2).relabel (fun j => (l.1, j))).length = 3 := by
      simp [CNF.relabel, maj3CNF_cnf]
    rw [h3]
    exact congrArg (3 * ·) ih

/-- Helper: every clause `d ∈ liftClause gc C` arises from a choice `pick : Literal → Clause`
picking one clause of `(gc.cnf l.2).relabel (fun j => (l.1, j))` for each literal `l ∈ C`. -/
private theorem exists_pick_of_mem_liftClause {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    {C : Clause (Fin m)} {d : Clause (Fin m × Fin ℓ)} (hd : d ∈ liftClause gc C)
    (hnd : C.Nodup) :
    ∃ pick : Literal (Fin m) → Clause (Fin m × Fin ℓ),
      (∀ l ∈ C, pick l ∈ (gc.cnf l.2).relabel (fun j => (l.1, j))) ∧
      (∀ l ∈ C, ∀ lit ∈ pick l, lit ∈ d) ∧
      (∀ lit ∈ d, ∃ l ∈ C, lit ∈ pick l) := by
  induction C generalizing d with
  | nil =>
    simp only [liftClause_nil, List.mem_singleton] at hd
    subst hd
    exact ⟨fun _ => [], by simp, by simp, by simp⟩
  | cons l₀ rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [liftClause_cons, mem_cnfOr] at hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := hd
    obtain ⟨pick₀, hpmem, hpin, hpout⟩ := ih hd₂ hnd.2
    let pick : Literal (Fin m) → Clause (Fin m × Fin ℓ) :=
      fun l => if l = l₀ then d₁ else pick₀ l
    refine ⟨pick, ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · simpa [pick] using hd₁
      · have hne : l ≠ l₀ := fun h => hnd.1 (h ▸ hl)
        simpa [pick, hne] using hpmem l hl
    · intro l hl lit hlit
      rcases List.mem_cons.1 hl with rfl | hl
      · simp only [pick, ↓reduceIte] at hlit
        exact List.mem_append_left _ hlit
      · have hne : l ≠ l₀ := fun h => hnd.1 (h ▸ hl)
        simp only [pick, hne, ↓reduceIte] at hlit
        exact List.mem_append_right _ (hpin l hl lit hlit)
    · intro lit hlit
      rcases List.mem_append.1 hlit with h1 | h2
      · exact ⟨l₀, List.mem_cons_self, by simpa [pick] using h1⟩
      · obtain ⟨l, hl, hlmem⟩ := hpout lit h2
        have hne : l ≠ l₀ := fun h => hnd.1 (h ▸ hl)
        exact ⟨l, List.mem_cons_of_mem _ hl, by simpa [pick, hne] using hlmem⟩

/-- Helper: building a clause in `liftClause gc C` from any literal-to-clause choice function. -/
private theorem exists_mem_liftClause_of_pick {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (C : Clause (Fin m)) (pick : Literal (Fin m) → Clause (Fin m × Fin ℓ))
    (hpmem : ∀ l ∈ C, pick l ∈ (gc.cnf l.2).relabel (fun j => (l.1, j))) :
    ∃ d ∈ liftClause gc C, ∀ lit ∈ d, ∃ l ∈ C, lit ∈ pick l := by
  induction C with
  | nil => exact ⟨[], by simp [liftClause_nil], by simp⟩
  | cons l₀ rest ih =>
    obtain ⟨d₂, hd₂, hd₂out⟩ := ih fun l hl => hpmem l (List.mem_cons_of_mem _ hl)
    refine ⟨pick l₀ ++ d₂, ?_, fun lit hlit => ?_⟩
    · simp only [liftClause_cons, mem_cnfOr]
      exact ⟨pick l₀, hpmem l₀ List.mem_cons_self, d₂, hd₂, rfl⟩
    · rcases List.mem_append.1 hlit with h1 | h2
      · exact ⟨l₀, List.mem_cons_self, h1⟩
      · obtain ⟨l, hl, hlmem⟩ := hd₂out lit h2
        exact ⟨l, List.mem_cons_of_mem _ hl, hlmem⟩

/-- Lifting any `ResRefutation φ` to a `ResRefutation (liftCNF maj3CNF (φ.map List.dedup))` of
size at most `R.size * (8 * 3 ^ R.width)`. -/
theorem exists_resRefutation_liftCNF_maj3 {m : ℕ} {φ : CNF (Fin m)} (R : ResRefutation φ) :
    ∃ R' : ResRefutation (liftCNF maj3CNF (φ.map List.dedup)),
      R'.size ≤ R.size * (8 * 3 ^ R.width) := by
  set ψ := liftCNF maj3CNF (φ.map List.dedup)
  -- Invariant at step `k ≤ R.size`: for every `i < k` and every `d ∈ liftClause maj3CNF (R.lines
  -- i).dedup`,
  -- `ls` contains a subclause `d' ⊆ d`.
  have hbuild : ∀ k : ℕ, k ≤ R.size →
      ∃ ls : List (Clause (Fin m × Fin 3)),
        ψ.IsProof ls ∧
        ls.length ≤ k * (8 * 3 ^ R.width) ∧
        ∀ (i : Fin R.size), i.val < k →
          ∀ d ∈ liftClause maj3CNF (R.lines i).dedup, ∃ d' ∈ ls, ∀ l ∈ d', l ∈ d := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨[], CNF.IsProof.nil, by simp, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ls, hp, hlen, hcov⟩ := ih (by omega)
      let i : Fin R.size := ⟨k, hk⟩
      have hlen_dedup : (R.lines i).dedup.length ≤ R.width := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
        have hto : (R.lines i).dedup.toFinset = (R.lines i).toFinset := by
          ext l; simp
        rw [hto]
        exact R.line_width_le i
      have hlift_len : (liftClause maj3CNF (R.lines i).dedup).length ≤ 3 ^ R.width := by
        rw [length_liftClause_maj3]
        exact Nat.pow_le_pow_right (by norm_num) hlen_dedup
      cases hst : R.steps i with
      | axiomClause hc =>
        -- Load every clause `d ∈ liftClause maj3CNF (R.lines i).dedup` as an axiom of `ψ`.
        have hload : ∀ (Ds : List (Clause (Fin m × Fin 3))),
            (∀ d ∈ Ds, d ∈ ψ) →
            ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
              ls'.length ≤ ls.length + Ds.length ∧ ∀ d ∈ Ds, d ∈ ls' := by
          intro Ds
          induction Ds with
          | nil => intro _; exact ⟨ls, hp, fun _ h => h, by simp, by simp⟩
          | cons d rest ihD =>
            intro hsub
            obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hin₁⟩ :=
              ihD fun x hx => hsub x (List.mem_cons_of_mem _ hx)
            refine ⟨d :: ls₁, hp₁.mem (hsub d List.mem_cons_self),
              fun c hc => List.mem_cons_of_mem _ (hsub₁ c hc), by simp; omega, fun x hx => ?_⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hin₁ x hx)
        have hsub_ψ : ∀ d ∈ liftClause maj3CNF (R.lines i).dedup, d ∈ ψ := fun d hd => by
          simp only [ψ, liftCNF_eq_flatMap]
          exact List.mem_flatMap.2 ⟨(R.lines i).dedup, List.mem_map.2 ⟨R.lines i, hc, rfl⟩, hd⟩
        obtain ⟨ls', hp', hsub', hlen', hin'⟩ := hload _ hsub_ψ
        refine ⟨ls', hp', ?_, fun j hj d hd => ?_⟩
        · rw [Nat.succ_mul]; omega
        · by_cases hjk : j.val < k
          · obtain ⟨d', hd', hdsub⟩ := hcov j hjk d hd
            exact ⟨d', hsub' d' hd', hdsub⟩
          · have hi_val : i.val = k := rfl
            have hji : j = i := Fin.ext (by omega)
            subst hji
            exact ⟨d, hin' d hd, fun _ h => h⟩
      | resolve j₁ j₂ hj₁ hj₂ v hv₁ hv₂ heq =>
        -- For each `d ∈ liftClause maj3CNF (R.lines i).dedup`, eliminate the 3 variables of block
        -- `v`.
        let blockV : List (Fin m × Fin 3) := [(v, 0), (v, 1), (v, 2)]
        have hndV : blockV.Nodup := by simp [blockV]
        have hstep_d : ∀ (Ds : List (Clause (Fin m × Fin 3))),
            (∀ d ∈ Ds, d ∈ liftClause maj3CNF (R.lines i).dedup) →
            ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
              ls'.length ≤ ls.length + Ds.length * 7 ∧
              ∀ d ∈ Ds, ∃ d' ∈ ls', ∀ l ∈ d', l ∈ d := by
          intro Ds
          induction Ds with
          | nil => intro _; exact ⟨ls, hp, fun _ h => h, by simp, by simp⟩
          | cons d rest ihD =>
            intro hsub
            obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hin₁⟩ :=
              ihD fun x hx => hsub x (List.mem_cons_of_mem _ hx)
            have hd_mem : d ∈ liftClause maj3CNF (R.lines i).dedup := hsub d List.mem_cons_self
            obtain ⟨pick, hpmem, hpin, _⟩ :=
              exists_pick_of_mem_liftClause maj3CNF hd_mem (List.nodup_dedup _)
            have hall : ∀ a : Fin m × Fin 3 → Bool, ∃ D ∈ ls₁,
                ∀ lit ∈ D, (lit.1 ∈ blockV ∧ lit.2 = !(a lit.1)) ∨ lit ∈ d := by
              intro a
              cases hmaj : maj3 (fun j : Fin 3 => a (v, j)) with
              | false =>
                -- `(maj3CNF.cnf true)` is falsified by `fun j => a (v, j)`.
                have hev := maj3CNF.eval_cnf true (fun j => a (v, j))
                rw [hmaj] at hev
                have hfalse : ¬ ∀ c ∈ maj3CNF.cnf true, c.eval (fun j => a (v, j)) = true := by
                  rw [← CNF.eval_eq_true_iff, hev]; decide
                push Not at hfalse
                obtain ⟨cv, hcv, hcv_ne⟩ := hfalse
                have hcv_f : cv.eval (fun j => a (v, j)) = false := Bool.eq_false_iff.2 hcv_ne
                let cv_rel : Clause (Fin m × Fin 3) := cv.map fun l => ((v, l.1), l.2)
                have hcv_rel_mem : cv_rel ∈ (maj3CNF.cnf true).relabel (fun j => (v, j)) :=
                  List.mem_map.2 ⟨cv, hcv, rfl⟩
                let pick1 : Literal (Fin m) → Clause (Fin m × Fin 3) :=
                  fun l => if l = (v, true) then cv_rel else pick l
                have hpick1 : ∀ l ∈ (R.lines j₁).dedup,
                    pick1 l ∈ (maj3CNF.cnf l.2).relabel (fun j => (l.1, j)) := by
                  intro l hl
                  by_cases hlv : l = (v, true)
                  · subst hlv; simpa [pick1] using hcv_rel_mem
                  · have hl_in_i : l ∈ (R.lines i).dedup := by
                      rw [List.mem_dedup, heq, Clause.mem_resolvent]
                      exact Or.inl ⟨List.mem_dedup.1 hl, hlv⟩
                    simpa [pick1, hlv] using hpmem l hl_in_i
                obtain ⟨d₁, hd₁, hd₁out⟩ := exists_mem_liftClause_of_pick maj3CNF
                  (R.lines j₁).dedup pick1 hpick1
                obtain ⟨d₁', hd₁', hd₁'sub⟩ := hcov j₁ hj₁ d₁ hd₁
                refine ⟨d₁', hsub₁ d₁' hd₁', fun lit hlit => ?_⟩
                obtain ⟨l, hl, hlmem⟩ := hd₁out lit (hd₁'sub lit hlit)
                by_cases hlv : l = (v, true)
                · subst hlv
                  simp only [pick1, ↓reduceIte, cv_rel, List.mem_map] at hlmem
                  obtain ⟨⟨j, b⟩, hjb, rfl⟩ := hlmem
                  left
                  refine ⟨by fin_cases j <;> simp [blockV], ?_⟩
                  have hnot : ¬ (a (v, j) = b) := fun heq => by
                    have htrue : cv.eval (fun j => a (v, j)) = true :=
                      (Clause.eval_eq_true_iff _ cv).2 ⟨(j, b), hjb, heq⟩
                    simp [htrue] at hcv_f
                  cases h1 : a (v, j) <;> cases b <;> simp_all
                · simp only [pick1, hlv, ↓reduceIte] at hlmem
                  have hl_in_i : l ∈ (R.lines i).dedup := by
                    rw [List.mem_dedup, heq, Clause.mem_resolvent]
                    exact Or.inl ⟨List.mem_dedup.1 hl, hlv⟩
                  exact Or.inr (hpin l hl_in_i lit hlmem)
              | true =>
                have hev := maj3CNF.eval_cnf false (fun j => a (v, j))
                rw [hmaj] at hev
                have hfalse : ¬ ∀ c ∈ maj3CNF.cnf false, c.eval (fun j => a (v, j)) = true := by
                  rw [← CNF.eval_eq_true_iff, hev]; decide
                push Not at hfalse
                obtain ⟨cv, hcv, hcv_ne⟩ := hfalse
                have hcv_f : cv.eval (fun j => a (v, j)) = false := Bool.eq_false_iff.2 hcv_ne
                let cv_rel : Clause (Fin m × Fin 3) := cv.map fun l => ((v, l.1), l.2)
                have hcv_rel_mem : cv_rel ∈ (maj3CNF.cnf false).relabel (fun j => (v, j)) :=
                  List.mem_map.2 ⟨cv, hcv, rfl⟩
                let pick2 : Literal (Fin m) → Clause (Fin m × Fin 3) :=
                  fun l => if l = (v, false) then cv_rel else pick l
                have hpick2 : ∀ l ∈ (R.lines j₂).dedup,
                    pick2 l ∈ (maj3CNF.cnf l.2).relabel (fun j => (l.1, j)) := by
                  intro l hl
                  by_cases hlv : l = (v, false)
                  · subst hlv; simpa [pick2] using hcv_rel_mem
                  · have hl_in_i : l ∈ (R.lines i).dedup := by
                      rw [List.mem_dedup, heq, Clause.mem_resolvent]
                      exact Or.inr ⟨List.mem_dedup.1 hl, hlv⟩
                    simpa [pick2, hlv] using hpmem l hl_in_i
                obtain ⟨d₂, hd₂, hd₂out⟩ := exists_mem_liftClause_of_pick maj3CNF
                  (R.lines j₂).dedup pick2 hpick2
                obtain ⟨d₂', hd₂', hd₂'sub⟩ := hcov j₂ hj₂ d₂ hd₂
                refine ⟨d₂', hsub₁ d₂' hd₂', fun lit hlit => ?_⟩
                obtain ⟨l, hl, hlmem⟩ := hd₂out lit (hd₂'sub lit hlit)
                by_cases hlv : l = (v, false)
                · subst hlv
                  simp only [pick2, ↓reduceIte, cv_rel, List.mem_map] at hlmem
                  obtain ⟨⟨j, b⟩, hjb, rfl⟩ := hlmem
                  left
                  refine ⟨by fin_cases j <;> simp [blockV], ?_⟩
                  have hnot : ¬ (a (v, j) = b) := fun heq => by
                    have htrue : cv.eval (fun j => a (v, j)) = true :=
                      (Clause.eval_eq_true_iff _ cv).2 ⟨(j, b), hjb, heq⟩
                    simp [htrue] at hcv_f
                  cases h1 : a (v, j) <;> cases b <;> simp_all
                · simp only [pick2, hlv, ↓reduceIte] at hlmem
                  have hl_in_i : l ∈ (R.lines i).dedup := by
                    rw [List.mem_dedup, heq, Clause.mem_resolvent]
                    exact Or.inr ⟨List.mem_dedup.1 hl, hlv⟩
                  exact Or.inr (hpin l hl_in_i lit hlmem)
            obtain ⟨ls₂, d', hp₂, hsub₂, hd', hlen₂, _, hd'sub⟩ :=
              res_eliminate_list blockV hndV d ls₁ hp₁ hall
            refine ⟨ls₂, hp₂, fun c hc => hsub₂ c (hsub₁ c hc), ?_, fun x hx => ?_⟩
            · have hblen : 2 ^ blockV.length - 1 = 7 := by simp [blockV]
              rw [hblen] at hlen₂
              simp only [List.length_cons, Nat.succ_mul]
              omega
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact ⟨d', hd', hd'sub⟩
              · obtain ⟨d'', hd'', hd''sub⟩ := hin₁ x hx
                exact ⟨d'', hsub₂ d'' hd'', hd''sub⟩
        obtain ⟨ls', hp', hsub', hlen', hin'⟩ := hstep_d _ (fun _ h => h)
        refine ⟨ls', hp', ?_, fun j hj d hd => ?_⟩
        · rw [Nat.succ_mul]; omega
        · by_cases hjk : j.val < k
          · obtain ⟨d', hd', hdsub⟩ := hcov j hjk d hd
            exact ⟨d', hsub' d' hd', hdsub⟩
          · have hi_val : i.val = k := rfl
            have hji : j = i := Fin.ext (by omega)
            subst hji
            exact hin' d hd
  obtain ⟨ls, hp, hlen, hcov⟩ := hbuild R.size le_rfl
  let last : Fin R.size := ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩
  have hnil_mem : [] ∈ liftClause maj3CNF (R.lines last).dedup := by
    simp [last, R.last_empty, liftClause_nil]
  obtain ⟨d', hd', hd'sub⟩ := hcov last (Nat.sub_lt R.size_pos Nat.one_pos) [] hnil_mem
  have hd'nil : d' = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hd'sub l hl)
  subst hd'nil
  -- Convert `hp : ψ.IsProof ls` into a `ResRefutation ψ` using `W := ls.foldr (fun c acc => max
  -- c.width acc) 0`.
  let Wmax := ls.foldr (fun c acc => max c.width acc) 0
  have hw : ∀ c ∈ ls, c.width ≤ Wmax := by
    have hfold : ∀ (L : List (Clause (Fin m × Fin 3))) (c : Clause (Fin m × Fin 3)),
        c ∈ L → c.width ≤ L.foldr (fun c acc => max c.width acc) 0 := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact le_max_left _ _
        · exact (ih c hc).trans (le_max_right _ _)
    exact hfold ls
  obtain ⟨R', hR'size, _⟩ := exists_resRefutation_of_isProof_width hp hd' hw
  exact ⟨R', hR'size.trans hlen⟩

/-- Relabeling a `ResRefutation` along an injective variable map preserves size and width. -/
private theorem exists_resRefutation_relabel {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {φ : CNF X} (f : X → Y) (hf : Function.Injective f) (R : ResRefutation φ) :
    ∃ R' : ResRefutation (φ.relabel f), R'.size = R.size := by
  let lines' : Fin R.size → Clause Y := fun i => (R.lines i).relabel f
  have hfilt : ∀ (c : Clause X) (v : X) (b : Bool),
      (c.filter (· ≠ (v, b))).map (Prod.map f id) =
        (c.map (Prod.map f id)).filter (· ≠ (f v, b)) := fun c v b => by
    induction c with
    | nil => rfl
    | cons l rest ih =>
      have hiff : (l ≠ (v, b)) ↔ (Prod.map f id l ≠ (f v, b)) := by
        rcases l with ⟨u, p⟩
        simp [hf.eq_iff]
      by_cases hl : l ≠ (v, b)
      · have hl' : Prod.map f id l ≠ (f v, b) := hiff.1 hl
        simp only [List.map_cons, List.filter_cons, decide_eq_true hl, decide_eq_true hl',
          ↓reduceIte, ih]
      · have hl' : ¬ (Prod.map f id l ≠ (f v, b)) := fun h => hl (hiff.2 h)
        simp only [List.map_cons, List.filter_cons, decide_eq_false hl, decide_eq_false hl',
          Bool.false_eq_true, ↓reduceIte, ih]
  have hres : ∀ (c₁ c₂ : Clause X) (v : X),
      (c₁.resolvent c₂ v).relabel f = (c₁.relabel f).resolvent (c₂.relabel f) (f v) := by
    intro c₁ c₂ v
    simp only [Clause.resolvent, Clause.relabel, List.map_append, hfilt]
  let steps' : ∀ i : Fin R.size, ResStep (φ.relabel f) lines' i := fun i =>
    match R.steps i with
    | .axiomClause hc => ResStep.axiomClause (List.mem_map.2 ⟨R.lines i, hc, rfl⟩)
    | .resolve j k hj hk v hv₁ hv₂ heq =>
      ResStep.resolve j k hj hk (f v)
        (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩)
        (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)
        (by dsimp only [lines']; rw [heq, hres])
  exact ⟨⟨R.size, R.size_pos, lines', steps', by simp [lines', R.last_empty, Clause.relabel]⟩, rfl⟩

/-- Pulling back a `Res(⊕)` refutation of `φ.relabel f` along an injective map `f : X → Y`
(setting variables outside `range f` to `0`) preserves size and depth. -/
private theorem exists_resXorRefutation_pullback {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {φ : CNF X} (f : X → Y) (hf : Function.Injective f)
    (R : ResXorRefutation (φ.relabel f)) :
    ∃ R' : ResXorRefutation φ, R'.size = R.size ∧ R'.depth = R.depth := by
  classical
  let pbForm (g : LinForm Y) : LinForm X := fun x => g (f x)
  let pbEq (e : LinEq Y) : LinEq X := (pbForm e.1, e.2)
  let pbClause (C : LinClause Y) : LinClause X := C.map pbEq
  let pushZ (x : X → ZMod 2) : Y → ZMod 2 :=
    fun y => if h : ∃ a, f a = y then x h.choose else 0
  have hpush_f : ∀ (x : X → ZMod 2) (a : X), pushZ x (f a) = x a := fun x a => by
    have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [pushZ, hex, ↓reduceDIte]
    exact congrArg x (hf hex.choose_spec)
  have heval_pb : ∀ (g : LinForm Y) (x : X → ZMod 2),
      evalForm (pbForm g) x = evalForm g (pushZ x) := fun g x => by
    simp only [evalForm_eq_sum, pbForm]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hf h)]
      refine Finset.sum_congr rfl fun a _ => by rw [hpush_f]
    · intro y _ hy
      have hnot : ¬ ∃ a, f a = y := fun ⟨a, ha⟩ =>
        hy (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
      simp [pushZ, hnot]
  have hsat_pbClause : ∀ (C : LinClause Y) (x : X → ZMod 2),
      (pbClause C).Satisfies x ↔ C.Satisfies (pushZ x) := fun C x => by
    constructor
    · rintro ⟨e', he', hsat⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      exact ⟨e, he, by rw [LinEq.satisfies_iff, ← heval_pb]; exact (LinEq.satisfies_iff _ _).1 hsat⟩
    · rintro ⟨e, he, hsat⟩
      refine ⟨pbEq e, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
      rw [LinEq.satisfies_iff] at hsat ⊢
      rwa [heval_pb]
  have hpb_toLin : ∀ c : Clause X,
      pbClause (Clause.toLinClause (c.relabel f)) = Clause.toLinClause c := fun c => by
    induction c with
    | nil => rfl
    | cons l rest ih =>
      refine List.cons_eq_cons.2 ⟨?_, ih⟩
      refine Prod.ext ?_ rfl
      ext a
      simp only [pbEq, pbForm, Pi.single_apply, Prod.map_fst, hf.eq_iff]
  let hmap : ∀ (c : Clause Y), c ∈ φ.relabel f → ∃ c₀ ∈ φ, c₀.relabel f = c :=
    fun _ hc => List.mem_map.1 hc
  let lines' : Fin R.size → LinClause X := fun i => pbClause (R.lines i)
  let steps' : ∀ i : Fin R.size, ResXorStep φ lines' i := fun i =>
    match R.steps i with
    | .axiomClause c hc heq =>
      let c₀ := (hmap c hc).choose
      have hc₀ : c₀ ∈ φ ∧ c₀.relabel f = c := (hmap c hc).choose_spec
      ResXorStep.axiomClause c₀ hc₀.1 (by
        dsimp only [lines']; rw [heq, ← hc₀.2, hpb_toLin])
    | .resolve j k hj hk g a C D hC hD hCD =>
      ResXorStep.resolve j k hj hk (pbForm g) a (pbClause C) (pbClause D)
        (fun e => by
          simp only [lines', pbClause, List.mem_map]
          constructor
          · rintro ⟨e₀, he₀, rfl⟩
            rcases (hC e₀).1 he₀ with h1 | rfl
            · exact Or.inl ⟨e₀, h1, rfl⟩
            · exact Or.inr rfl
          · rintro (⟨e₀, h1, rfl⟩ | rfl)
            · exact ⟨e₀, (hC e₀).2 (Or.inl h1), rfl⟩
            · exact ⟨(g, a), (hC (g, a)).2 (Or.inr rfl), rfl⟩)
        (fun e => by
          simp only [lines', pbClause, List.mem_map]
          constructor
          · rintro ⟨e₀, he₀, rfl⟩
            rcases (hD e₀).1 he₀ with h1 | rfl
            · exact Or.inl ⟨e₀, h1, rfl⟩
            · exact Or.inr rfl
          · rintro (⟨e₀, h1, rfl⟩ | rfl)
            · exact ⟨e₀, (hD e₀).2 (Or.inl h1), rfl⟩
            · exact ⟨(g, a + 1), (hD (g, a + 1)).2 (Or.inr rfl), rfl⟩)
        (fun e => by
          simp only [lines', pbClause, List.mem_map]
          constructor
          · rintro ⟨e₀, he₀, rfl⟩
            rcases (hCD e₀).1 he₀ with h1 | h2
            · exact Or.inl ⟨e₀, h1, rfl⟩
            · exact Or.inr ⟨e₀, h2, rfl⟩
          · rintro (⟨e₀, h1, rfl⟩ | ⟨e₀, h2, rfl⟩)
            · exact ⟨e₀, (hCD e₀).2 (Or.inl h1), rfl⟩
            · exact ⟨e₀, (hCD e₀).2 (Or.inr h2), rfl⟩)
    | .weaken j hj himp =>
      ResXorStep.weaken j hj (fun x hx =>
        (hsat_pbClause _ x).2 (himp (pushZ x) ((hsat_pbClause _ x).1 hx)))
  let R' : ResXorRefutation φ :=
    ⟨R.size, R.size_pos, lines', steps', by simp [lines', R.last_empty, pbClause]⟩
  have hdepth_eq : ∀ i : Fin R.size, R'.stepDepth i = R.stepDepth i := by
    have haux : ∀ n : ℕ, ∀ i : Fin R.size, i.val = n → R'.stepDepth i = R.stepDepth i := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi
        cases hst : R.steps i with
        | axiomClause c hc heq =>
          have hst' : R'.steps i = steps' i := rfl
          simp only [steps', hst] at hst'
          rw [R'.stepDepth_axiomClause hst', R.stepDepth_axiomClause hst]
        | resolve j k hj hk g a C D hC hD hCD =>
          have hst' : R'.steps i = steps' i := rfl
          simp only [steps', hst] at hst'
          rw [R'.stepDepth_resolve hst', R.stepDepth_resolve hst,
            ih j.val (hi ▸ hj) j rfl, ih k.val (hi ▸ hk) k rfl]
        | weaken j hj himp =>
          have hst' : R'.steps i = steps' i := rfl
          simp only [steps', hst] at hst'
          rw [R'.stepDepth_weaken hst', R.stepDepth_weaken hst,
            ih j.val (hi ▸ hj) j rfl]
    exact fun i => haux i.val i rfl
  exact ⟨R', rfl, by
    rw [R'.depth_eq_stepDepth, R.depth_eq_stepDepth]
    exact hdepth_eq ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩⟩

/-- Any `Res(⊕)` refutation of a CNF containing no empty clause has depth at least `1`. -/
private theorem resXorRefutation_depth_pos_of_no_nil {X : Type*} [Fintype X] [DecidableEq X]
    {φ : CNF X} (hno : [] ∉ φ) (R : ResXorRefutation φ) : 1 ≤ R.depth := by
  have hsat_zero : ∀ i : Fin R.size, R.stepDepth i = 0 →
      ∃ x : X → ZMod 2, (R.lines i).Satisfies x := by
    have haux : ∀ n : ℕ, ∀ i : Fin R.size, i.val = n → R.stepDepth i = 0 →
        ∃ x : X → ZMod 2, (R.lines i).Satisfies x := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi h0
        cases hst : R.steps i with
        | axiomClause c hc heq =>
          have hne : c ≠ [] := fun h => hno (h ▸ hc)
          obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hne
          refine ⟨fun v => if v = l.1 then boolToF2 l.2 else 0, ?_⟩
          rw [heq, Clause.satisfies_toLinClause_iff, Clause.eval_eq_true_iff]
          exact ⟨l, hl, by simp⟩
        | resolve j k hj hk _ _ _ _ _ _ _ =>
          rw [R.stepDepth_resolve hst] at h0
          omega
        | weaken j hj himp =>
          rw [R.stepDepth_weaken hst] at h0
          obtain ⟨x, hx⟩ := ih j.val (hi ▸ hj) j rfl h0
          exact ⟨x, himp x hx⟩
    exact fun i => haux i.val i rfl
  by_contra h0
  have hd0 : R.stepDepth ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩ = 0 := by
    rw [← R.depth_eq_stepDepth]; omega
  obtain ⟨x, hx⟩ := hsat_zero ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩ hd0
  rw [R.last_empty] at hx
  obtain ⟨_, hmem, _⟩ := hx
  exact List.not_mem_nil hmem

/-- Injective embedding of `Fin (n / 3) × Fin 3` into `Fin n`. -/
def embed3 (n : ℕ) (p : Fin (n / 3) × Fin 3) : Fin n :=
  ⟨3 * p.1.val + p.2.val, by omega⟩

private theorem embed3_injective (n : ℕ) : Function.Injective (embed3 n) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv : 3 * i₁.val + j₁.val = 3 * i₂.val + j₂.val := congrArg Fin.val h
  have hi : i₁.val = i₂.val := by omega
  have hj : j₁.val = j₂.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-! ### Theorem 6.4 / Theorem 1.4 -/

/-- Elementary `3 / 5 < Real.log 2` helper. -/
private theorem three_fifths_lt_log_two_sc : (3 : ℝ) / 5 < Real.log 2 := by
  have h1 : (4 : ℝ) / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 5 : ℝ)); linarith
  have h2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : Real.exp (3 / 5 : ℝ) < 2 := by
    have heq : Real.exp (3 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
    linarith [show (5 / 4 : ℝ) ^ 3 < 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) h3
  rwa [Real.log_exp] at hlog

/-- Bound `3 ^ k ≤ E * m ^ D` whenever `(k : ℝ) ≤ C * (Real.log m + 1)`. -/
private theorem three_pow_le_poly {m k : ℕ} {C : ℝ} (hm : 1 ≤ m)
    (hk : (k : ℝ) ≤ C * (Real.log (m : ℝ) + 1)) :
    3 ^ k ≤ (Nat.ceil (Real.exp (2 * (Nat.ceil C : ℝ)))) * m ^ (2 * Nat.ceil C) := by
  set K := Nat.ceil C
  have hCK : C ≤ (K : ℝ) := Nat.le_ceil C
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h3le : (3 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]; nlinarith
  have hkK : (k : ℝ) ≤ (K : ℝ) * (Real.log (m : ℝ) + 1) :=
    hk.trans (mul_le_mul_of_nonneg_right hCK (by linarith))
  have hr : ((3 ^ k : ℕ) : ℝ) ≤
      ((Nat.ceil (Real.exp (2 * (K : ℝ))) * m ^ (2 * K) : ℕ) : ℝ) := by
    push_cast
    calc
      (3 : ℝ) ^ k ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) h3le k
      _ = Real.exp ((k : ℝ) * 2) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((K : ℝ) * (Real.log (m : ℝ) + 1) * 2) :=
        Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (2 * (K : ℝ)) * Real.exp ((2 * K : ℕ) * Real.log (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      _ = Real.exp (2 * (K : ℝ)) * (Real.exp (Real.log (m : ℝ))) ^ (2 * K) := by
        rw [Real.exp_nat_mul]
      _ = Real.exp (2 * (K : ℝ)) * (m : ℝ) ^ (2 * K) := by rw [Real.exp_log hm_pos]
      _ ≤ (Nat.ceil (Real.exp (2 * (K : ℝ))) : ℝ) * (m : ℝ) ^ (2 * K) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hr

/-- **Theorem 6.4 (Theorem 1.4)**: there exists a family `{ψ_n}` of unsatisfiable CNF formulas on
`Fin n` of polynomial size `O(n^D)` admitting polynomial-size resolution refutations such that,
for an explicit constant `c_d > 0`, for every `n ≥ 1`, every `S > 0`, and every `Res(⊕)`
refutation `R` of `ψ_n` of size at most `S`,
`c_d * (n^2 / ((Real.log n)^2 * Real.log S)) ≤ R.depth`. -/
theorem exists_supercritical_resXor_size_depth :
    ∃ (ψ : ∀ n : ℕ, CNF (Fin n)) (C_s deg : ℕ) (c_d : ℝ),
      0 < C_s ∧ 0 < c_d ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ (ψ n).Satisfiable ∧
        (ψ n).length ≤ C_s * n ^ deg ∧
        (∃ R : ResRefutation (ψ n), R.size ≤ C_s * n ^ deg) ∧
        ∀ (S : ℕ), 0 < S → ∀ (R : ResXorRefutation (ψ n)), R.size ≤ S →
          c_d * ((n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ))) ≤ (R.depth : ℝ) := by
  obtain ⟨Ψ, C_w, C_s0, deg0, _, hCs0_pos, hΨ⟩ := exists_supercritical_resolution_width_depth
  -- Define `ψ n`: `completeCNF n` for `n < 6`, and `((Ψ (n/3)).map List.dedup ∘ MAJ₃).relabel
  -- (embed3 n)` for `n ≥ 6`.
  let ψ : ∀ n : ℕ, CNF (Fin n) := fun n =>
    if 6 ≤ n then (liftCNF maj3CNF ((Ψ (n / 3)).map List.dedup)).relabel (embed3 n)
    else completeCNF n
  set K := Nat.ceil C_w
  set E := Nat.ceil (Real.exp (2 * (K : ℝ)))
  have hE_pos : 1 ≤ E := by
    have : (0 : ℝ) < Real.exp (2 * (K : ℝ)) := Real.exp_pos _
    exact Nat.ceil_pos.2 this
  let deg : ℕ := deg0 + 2 * K
  let C_s : ℕ := max (8 * C_s0 * E) (2 ^ 7)
  let c_d : ℝ := min ((1 : ℝ) / 100) (1 / (102400 * liftDepthDenom 3))
  have hc_pos : 0 < c_d := by
    have hden := liftDepthDenom_pos isOneStifling_maj3.1
    positivity
  refine ⟨ψ, C_s, deg, c_d, by omega, hc_pos, fun n hn1 => ?_⟩
  by_cases hn6 : 6 ≤ n
  · set m := n / 3
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := Nat.div_le_self n 3
    obtain ⟨hunsat_m, hwidth_m, hlen_m, ⟨R_m, hRm_size, hRm_width⟩, htrade_m⟩ := hΨ m hm1
    have hψ_eq : ψ n = (liftCNF maj3CNF ((Ψ m).map List.dedup)).relabel (embed3 n) := by
      simp [ψ, hn6, m]
    rw [hψ_eq]
    have hunsat_dedup : ¬ CNF.Satisfiable ((Ψ m).map List.dedup) := by
      rintro ⟨x, hx⟩
      refine hunsat_m ⟨x, ?_⟩
      rw [CNF.eval_eq_true_iff] at hx ⊢
      intro c hc
      have hev := hx c.dedup (List.mem_map.2 ⟨c, hc, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hev ⊢
      obtain ⟨l, hl, hle⟩ := hev
      exact ⟨l, List.mem_dedup.1 hl, hle⟩
    have hunsat_lift : ¬ (liftCNF maj3CNF ((Ψ m).map List.dedup)).Satisfiable :=
      not_satisfiable_liftCNF maj3CNF hunsat_dedup
    have hunsat_rel :
        ¬ ((liftCNF maj3CNF ((Ψ m).map List.dedup)).relabel (embed3 n)).Satisfiable := by
      rintro ⟨x, hx⟩
      rw [CNF.eval_relabel] at hx
      exact hunsat_lift ⟨x ∘ embed3 n, hx⟩
    -- Length bound for `ψ n`.
    have hlen_lift : ((liftCNF maj3CNF ((Ψ m).map List.dedup)).relabel (embed3 n)).length ≤
        C_s * n ^ deg := by
      rw [CNF.relabel, List.length_map]
      set B : ℕ := E * m ^ (2 * K)
      have hflat : ∀ (L : CNF (Fin m)), (∀ c ∈ L, (c.length : ℝ) ≤ C_w * (Real.log (m : ℝ) + 1)) →
          (liftCNF maj3CNF L).length ≤ L.length * B := by
        intro L
        induction L with
        | nil => intro _; simp [liftCNF_eq_flatMap]
        | cons c rest ih =>
          intro hc
          rw [liftCNF_eq_flatMap, List.flatMap_cons, List.length_append, List.length_cons,
            Nat.succ_mul]
          have h1 : (liftClause maj3CNF c).length ≤ B := by
            rw [length_liftClause_maj3]
            exact three_pow_le_poly hm1 (hc c List.mem_cons_self)
          have h2 : (List.flatMap (liftClause maj3CNF) rest).length ≤ rest.length * B := by
            rw [← liftCNF_eq_flatMap]
            exact ih fun d hd => hc d (List.mem_cons_of_mem _ hd)
          omega
      have hdedup_len : ∀ c ∈ (Ψ m).map List.dedup, (c.length : ℝ) ≤
        C_w * (Real.log (m : ℝ) + 1) := by
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        have hleq : c₀.dedup.length = Clause.width c₀ := by
          rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), Clause.width]
          congr 1; ext l; simp
        rw [hleq]
        exact hwidth_m c₀ hc₀
      have h1 := hflat ((Ψ m).map List.dedup) hdedup_len
      rw [List.length_map] at h1
      have h18 : C_s0 * E ≤ 8 * C_s0 * E :=
        Nat.mul_le_mul_right E (Nat.le_mul_of_pos_left C_s0 (by norm_num))
      calc
        (liftCNF maj3CNF ((Ψ m).map List.dedup)).length
            ≤ (Ψ m).length * (E * m ^ (2 * K)) := h1
        _ ≤ (C_s0 * m ^ deg0) * (E * m ^ (2 * K)) := Nat.mul_le_mul_right _ hlen_m
        _ = (C_s0 * E) * m ^ deg := by simp only [deg, pow_add]; ring
        _ ≤ C_s * n ^ deg :=
          Nat.mul_le_mul (h18.trans (le_max_left _ _)) (Nat.pow_le_pow_left hmn deg)
    -- Resolution refutation size bound for `ψ n`.
    have href_res :
        ∃ R : ResRefutation ((liftCNF maj3CNF ((Ψ m).map List.dedup)).relabel (embed3 n)),
        R.size ≤ C_s * n ^ deg := by
      obtain ⟨R₁, hR₁size⟩ := exists_resRefutation_liftCNF_maj3 R_m
      obtain ⟨R₂, hR₂size⟩ := exists_resRefutation_relabel (embed3 n) (embed3_injective n) R₁
      refine ⟨R₂, ?_⟩
      rw [hR₂size]
      have h3w := three_pow_le_poly hm1 hRm_width
      calc
        R₁.size ≤ R_m.size * (8 * 3 ^ R_m.width) := hR₁size
        _ ≤ (C_s0 * m ^ deg0) * (8 * (E * m ^ (2 * K))) :=
          Nat.mul_le_mul hRm_size (Nat.mul_le_mul_left 8 h3w)
        _ = (8 * C_s0 * E) * m ^ deg := by simp only [deg, pow_add]; ring
        _ ≤ C_s * n ^ deg := Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left hmn deg)
    -- `Res(⊕)` depth lower bound from Theorem 1.2 + Theorem 6.3!
    refine ⟨hunsat_rel, hlen_lift, href_res, fun S hSpos R hRS => ?_⟩
    by_cases hS1 : S = 1
    · subst hS1
      simp only [Nat.cast_one, Real.log_one, mul_zero, div_zero, mul_zero]
      exact Nat.cast_nonneg _
    have hS2 : 2 ≤ S := by omega
    obtain ⟨R', hR'size, hR'depth⟩ :=
      exists_resXorRefutation_pullback (embed3 n) (embed3_injective n) R
    let w := Nat.floor ((m : ℝ) / (40 * Real.log (m : ℝ))) + 1
    let h := Nat.floor ((m : ℝ) ^ 2 / (400 * (Real.log (m : ℝ)) ^ 2)) + 1
    have hno_m : ∀ R₀ : ResRefutation ((Ψ m).map List.dedup), w ≤ R₀.width ∨ h ≤ R₀.depth := by
      intro R₀
      by_cases hw0 : w ≤ R₀.width
      · exact Or.inl hw0
      · right
        have hder : RefutableInWidthDepth (Ψ m) R₀.width R₀.depth :=
          refutableInWidthDepth_of_dedup R₀.refutableInWidthDepth
        obtain ⟨R₁, hR₁w, hR₁d⟩ := hder.exists_resRefutation
        have hlogm_pos : 0 < Real.log (m : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        have hR₁w_le : (R₁.width : ℝ) ≤ (m : ℝ) / (40 * Real.log (m : ℝ)) := by
          have hle_nat : R₁.width ≤ Nat.floor ((m : ℝ) / (40 * Real.log (m : ℝ))) := by omega
          exact (Nat.cast_le.2 hle_nat).trans (Nat.floor_le (by positivity))
        have hd_gt := htrade_m hm2 R₁ hR₁w_le
        have hfl_lt : Nat.floor ((m : ℝ) ^ 2 / (400 * (Real.log (m : ℝ)) ^ 2)) < R₁.depth :=
          (Nat.floor_lt (by positivity)).2 hd_gt
        omega
    have hmain := theorem_1_2 maj3CNF isOneStifling_maj3 hno_m R' (hR'size.symm ▸ hRS) hS2
    rw [hR'depth] at hmain
    -- Compare `(1 / (4 * liftDepthDenom 3)) * min h (w^2 / log S)` with `c_d * n^2 / (log^2 n * log
    -- S)`.
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogS_ge : (3 : ℝ) / 5 < Real.log (S : ℝ) :=
      lt_of_lt_of_le three_fifths_lt_log_two_sc
        (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
    have hlogS_pos : 0 < Real.log (S : ℝ) := by linarith
    have hw_gt : (m : ℝ) / (40 * Real.log (m : ℝ)) < (w : ℝ) := by
      simpa [w] using Nat.lt_floor_add_one ((m : ℝ) / (40 * Real.log (m : ℝ)))
    have hh_gt : (m : ℝ) ^ 2 / (400 * (Real.log (m : ℝ)) ^ 2) < (h : ℝ) := by
      simpa [h] using Nat.lt_floor_add_one ((m : ℝ) ^ 2 / (400 * (Real.log (m : ℝ)) ^ 2))
    have hm_ge_n4 : (n : ℝ) / 4 ≤ (m : ℝ) := by
      have : n ≤ 4 * m := by omega
      have hr : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast this
      linarith
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn)
    have hmin_ge : (n : ℝ) ^ 2 / (25600 * (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ)) ≤
        min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) := by
      have hm_div : (n : ℝ) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) ≤
          (m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2 := by
        have hsq1 : (n : ℝ) ^ 2 / 16 ≤ (m : ℝ) ^ 2 := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        have hsq2 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        calc
          (n : ℝ) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2)
              = ((n : ℝ) ^ 2 / 16) / (Real.log (n : ℝ)) ^ 2 := by ring
          _ ≤ (m : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hsq1 (by positivity)
          _ ≤ (m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq2
      rw [le_min_iff]
      constructor
      · calc
          (n : ℝ) ^ 2 / (25600 * (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ))
              = (1 / (1600 * Real.log (S : ℝ))) * ((n : ℝ) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2))
                := by
            ring
          _ ≤ (1 / 400 : ℝ) * ((m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2) := by
            refine mul_le_mul ?_ hm_div (by positivity) (by norm_num)
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          _ = (m : ℝ) ^ 2 / (400 * (Real.log (m : ℝ)) ^ 2) := by ring
          _ ≤ (h : ℝ) := hh_gt.le
      · have hw2 : (m : ℝ) ^ 2 / (1600 * (Real.log (m : ℝ)) ^ 2) ≤ (w : ℝ) ^ 2 := by
          have h1 : ((m : ℝ) / (40 * Real.log (m : ℝ))) ^ 2 ≤ (w : ℝ) ^ 2 := by
            have hnn : 0 ≤ (m : ℝ) / (40 * Real.log (m : ℝ)) := by positivity
            nlinarith
          have h2 : ((m : ℝ) / (40 * Real.log (m : ℝ))) ^ 2 =
              (m : ℝ) ^ 2 / (1600 * (Real.log (m : ℝ)) ^ 2) := by ring
          linarith
        calc
          (n : ℝ) ^ 2 / (25600 * (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ))
              = ((n : ℝ) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2)) / (1600 * Real.log (S : ℝ)) := by ring
          _ ≤ ((m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2) / (1600 * Real.log (S : ℝ)) :=
            div_le_div_of_nonneg_right hm_div (by positivity)
          _ = ((m : ℝ) ^ 2 / (1600 * (Real.log (m : ℝ)) ^ 2)) / Real.log (S : ℝ) := by ring
          _ ≤ (w : ℝ) ^ 2 / Real.log (S : ℝ) :=
            div_le_div_of_nonneg_right hw2 hlogS_pos.le
    refine le_trans ?_ hmain
    have hden3 : 0 < liftDepthDenom 3 := liftDepthDenom_pos isOneStifling_maj3.1
    calc
      c_d * ((n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ)))
          ≤ (1 / (102400 * liftDepthDenom 3)) *
              ((n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ))) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (1 / (4 * liftDepthDenom 3)) *
            ((n : ℝ) ^ 2 / (25600 * (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ))) := by ring
      _ ≤ (1 / (4 * liftDepthDenom 3)) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin_ge (by positivity)
  · -- Small `1 ≤ n < 6`: `ψ n = completeCNF n`.
    have hψ_eq : ψ n = completeCNF n := by simp [ψ, hn6]
    rw [hψ_eq]
    obtain ⟨R₀, hR₀s, _⟩ := completeCNF_exists_refutation n
    have h2n : 2 ^ (n + 1) ≤ C_s * n ^ deg := by
      have h1 : 2 ^ (n + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ 7 ≤ C_s := le_max_right _ _
      have h3 : 1 ≤ n ^ deg := Nat.one_le_pow deg n hn1
      calc 2 ^ (n + 1) ≤ C_s := h1.trans h2
      _ = C_s * 1 := (Nat.mul_one C_s).symm
      _ ≤ C_s * n ^ deg := Nat.mul_le_mul_left C_s h3
    refine ⟨completeCNF_unsat n, ?_, ⟨R₀, hR₀s.trans h2n⟩, fun S hSpos R _ => ?_⟩
    · rw [completeCNF_length]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)).trans h2n
    · by_cases htriv : n = 1 ∨ S = 1
      · rcases htriv with rfl | rfl <;> simp [Nat.cast_nonneg]
      push Not at htriv
      have hn2 : 2 ≤ n := by omega
      have hS2 : 2 ≤ S := by omega
      have hno_nil : [] ∉ completeCNF n := fun hmem => by
        have := completeCNF_width_eq n [] hmem
        simp at this; omega
      have hdepth1 : (1 : ℝ) ≤ (R.depth : ℝ) := by
        exact_mod_cast resXorRefutation_depth_pos_of_no_nil hno_nil R
      have hlogn : (3 : ℝ) / 5 < Real.log (n : ℝ) :=
        lt_of_lt_of_le three_fifths_lt_log_two_sc
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      have hlogS : (3 : ℝ) / 5 < Real.log (S : ℝ) :=
        lt_of_lt_of_le three_fifths_lt_log_two_sc
          (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
      have hfrac_le : (n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ)) ≤ 100 := by
        have hden : (27 : ℝ) / 125 ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ) := by
          have h1 : (9 : ℝ) / 25 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
          nlinarith
        have hnum : (n : ℝ) ^ 2 ≤ 25 := by
          have : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
          nlinarith
        have hden_pos : 0 < (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ) := by linarith
        rw [div_le_iff₀ hden_pos]
        -- `25 ≤ 100 * (27 / 125) = 21.6` — wait: use `c_d ≤ 1/120`! Check: `25 / (27/125) = 3125/27
        -- < 116`!
        -- Wait: `100 * (27/125) = 21.6 < 25`! Check `n ≤ 5`: for `n = 5`, `log 5 > 3 * log 2 >
        -- 1.8`? No, `5 > 4 = 2^2`,
        -- so `log 5 > 2 * log 2 > 6/5`! Let's split `n ≤ 3` vs `n ∈ {4, 5}`!
        by_cases hn4 : 4 ≤ n
        · have hlog4 : (6 : ℝ) / 5 < Real.log (n : ℝ) := by
            have h1 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (n : ℝ) :=
              Real.log_le_log (by norm_num) (by exact_mod_cast hn4)
            rw [Real.log_pow] at h1
            push_cast at h1
            linarith [three_fifths_lt_log_two_sc]
          have hden4 : (108 : ℝ) / 125 ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ) := by
            have h1 : (36 : ℝ) / 25 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
            nlinarith
          linarith
        · have hnum3 : (n : ℝ) ^ 2 ≤ 9 := by
            have : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
            nlinarith
          linarith
      refine le_trans ?_ hdepth1
      calc
        c_d * ((n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ)))
            ≤ ((1 : ℝ) / 100) * 100 :=
          mul_le_mul (min_le_left _ _) hfrac_le (by positivity) (by norm_num)
        _ = 1 := by norm_num

/-! ### Corollary 6.5 / Corollary 1.5 -/

/-- Little-`o` depth condition `d(n) = o(n^2 / log^4 n)`. -/
@[expose] def IsLittleODepth (d : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (d n : ℝ) ≤ ε * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4)

/-- Polynomial simulation of Resolution by Depth-`d(n)` `Res(⊕)`. -/
@[expose] def DepthBoundedResXorPSimulatesRes (d : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (φ : CNF (Fin n)) (_ : ResRefutation φ),
    ∃ R_xor : ResXorRefutation φ,
      R_xor.depth ≤ d n ∧ R_xor.size ≤ C * (φ.length + n + 1) ^ k

/-- Stronger (more standard) definition where polynomial simulation may depend on the resolution
refutation size `R_res.size` as well as formula size and variable count. -/
@[expose] def DepthBoundedResXorPSimulatesResRef (d : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (φ : CNF (Fin n)) (R_res : ResRefutation φ),
    ∃ R_xor : ResXorRefutation φ,
      R_xor.depth ≤ d n ∧ R_xor.size ≤ C * (R_res.size + φ.length + n + 1) ^ k

/-- Helper: `log n` grows without bound: for any `B : ℝ`, `∃ N, ∀ n ≥ N, B < Real.log n`. -/
private theorem exists_lt_log (B : ℝ) : ∃ N : ℕ, ∀ n ≥ N, B < Real.log (n : ℝ) := by
  refine ⟨Nat.ceil (Real.exp B) + 1, fun n hn => ?_⟩
  have hlt : Real.exp B < (n : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp B)
    have h2 : (Nat.ceil (Real.exp B) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos B) hlt
  rwa [Real.log_exp] at hlog

/-- **Corollary 6.5 (Corollary 1.5)**: if `d(n) = o(n^2 / log^4 n)`, then Depth-`d(n)` `Res(⊕)`
does not polynomially simulate resolution (in fact, on the polynomial-size resolution-refutable
family `ψ_n` from Theorem 6.4, every depth-`d(n)` `Res(⊕)` refutation has superpolynomial size
`> exp((log n)^2)` for all sufficiently large `n`). -/
theorem depth_bounded_resXor_not_pSimulates_resolution {d : ℕ → ℕ} (hd : IsLittleODepth d) :
    ¬ DepthBoundedResXorPSimulatesResRef d := by
  rintro ⟨C, k, hsim⟩
  obtain ⟨ψ, C_s, deg, c_d, hCs_pos, hcd_pos, hψ⟩ := exists_supercritical_resXor_size_depth
  -- Take `ε := c_d / 2` in `IsLittleODepth d`.
  obtain ⟨N₁, hN₁⟩ := hd (c_d / 2) (by linarith)
  -- Ensure `log n` is large enough that `exp((log n)^2) > C * (2 * C_s * n^deg + n + 1)^k`.
  let Kpoly : ℝ := (C : ℝ) * (2 * (C_s : ℝ) + 2) ^ k + 2
  let Dpoly : ℕ := deg * k + k + 1
  obtain ⟨N₂, hN₂⟩ := exists_lt_log (max 2 (Real.log Kpoly + (Dpoly : ℝ) + 1))
  let n := max (max N₁ N₂) 4
  have hn1 : 1 ≤ n := by omega
  have hn4 : 4 ≤ n := le_max_right _ _
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans (le_max_left _ _)
  have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans (le_max_left _ _)
  obtain ⟨_, hlen_ψ, ⟨R_res, hRres_size⟩, hdepth_lb⟩ := hψ n hn1
  obtain ⟨R_xor, hRx_depth, hRx_size⟩ := hsim n hn1 (ψ n) R_res
  have hlogn_gt : max 2 (Real.log Kpoly + (Dpoly : ℝ) + 1) < Real.log (n : ℝ) := hN₂ n hnN₂
  have hlogn_gt2 : 2 < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogn_gt
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Define `S := Nat.floor (Real.exp ((Real.log n)^2))`, which satisfies `R_xor.size ≤ S` and `log
  -- S ≤ (log n)^2`!
  set S : ℕ := Nat.floor (Real.exp ((Real.log (n : ℝ)) ^ 2))
  -- Show `R_xor.size ≤ S` because `R_xor.size ≤ Kpoly * n^Dpoly < exp((log n)^2)`.
  have hpoly_lt_exp : (R_xor.size : ℝ) + 1 < Real.exp ((Real.log (n : ℝ)) ^ 2) := by
    have hbase : ((R_res.size + (ψ n).length + n + 1 : ℕ) : ℝ) ≤
        (2 * (C_s : ℝ) + 2) * (n : ℝ) ^ (deg + 1) := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (deg + 1) := by
        have h1 : n ≤ n ^ (deg + 1) := Nat.le_self_pow (Nat.succ_ne_zero deg) n
        exact_mod_cast h1
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (deg + 1) := by
        have : 1 ≤ n ^ (deg + 1) := Nat.one_le_pow _ n hn1
        exact_mod_cast this
      have hpow_le : (n : ℝ) ^ deg ≤ (n : ℝ) ^ (deg + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hn1) (Nat.le_succ deg)
      have hR : (R_res.size : ℝ) ≤ (C_s : ℝ) * (n : ℝ) ^ (deg + 1) :=
        (Nat.cast_le.2 hRres_size).trans (by
          push_cast; exact mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have hL : ((ψ n).length : ℝ) ≤ (C_s : ℝ) * (n : ℝ) ^ (deg + 1) :=
        (Nat.cast_le.2 hlen_ψ).trans (by
          push_cast; exact mul_le_mul_of_nonneg_left hpow_le (by positivity))
      push_cast
      linarith
    have hRx_le : (R_xor.size : ℝ) + 1 ≤ Kpoly * (n : ℝ) ^ Dpoly := by
      have hpow_k : (((R_res.size + (ψ n).length + n + 1 : ℕ) : ℝ)) ^ k ≤
          (2 * (C_s : ℝ) + 2) ^ k * (n : ℝ) ^ ((deg + 1) * k) := by
        calc
          (((R_res.size + (ψ n).length + n + 1 : ℕ) : ℝ)) ^ k
              ≤ ((2 * (C_s : ℝ) + 2) * (n : ℝ) ^ (deg + 1)) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase k
          _ = (2 * (C_s : ℝ) + 2) ^ k * (n : ℝ) ^ ((deg + 1) * k) := by
            rw [mul_pow, ← pow_mul]
      have hRsize_r : (R_xor.size : ℝ) ≤
          (C : ℝ) * ((2 * (C_s : ℝ) + 2) ^ k * (n : ℝ) ^ ((deg + 1) * k)) := by
        have h1 : (R_xor.size : ℝ) ≤
          (C : ℝ) * (((R_res.size + (ψ n).length + n + 1 : ℕ) : ℝ)) ^ k := by
          exact_mod_cast hRx_size
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_k (Nat.cast_nonneg C))
      have hD_ge : (deg + 1) * k ≤ Dpoly := by simp only [Dpoly]; ring_nf; omega
      have hn_D : (n : ℝ) ^ ((deg + 1) * k) ≤ (n : ℝ) ^ Dpoly :=
        pow_le_pow_right₀ (by exact_mod_cast hn1) hD_ge
      have h1_D : (1 : ℝ) ≤ (n : ℝ) ^ Dpoly := by
        have : 1 ≤ n ^ Dpoly := Nat.one_le_pow _ n hn1
        exact_mod_cast this
      calc
        (R_xor.size : ℝ) + 1
            ≤ (C : ℝ) * (2 * (C_s : ℝ) + 2) ^ k * (n : ℝ) ^ Dpoly + 1 := by
          have : (C : ℝ) * (2 * (C_s : ℝ) + 2) ^ k * (n : ℝ) ^ ((deg + 1) * k) ≤
              (C : ℝ) * (2 * (C_s : ℝ) + 2) ^ k * (n : ℝ) ^ Dpoly :=
            mul_le_mul_of_nonneg_left hn_D (by positivity)
          linarith
        _ ≤ ((C : ℝ) * (2 * (C_s : ℝ) + 2) ^ k + 2) * (n : ℝ) ^ Dpoly := by nlinarith
        _ = Kpoly * (n : ℝ) ^ Dpoly := rfl
    have hKpos : 0 < Kpoly := by unfold Kpoly; positivity
    have harg_lt : Real.log Kpoly + (Dpoly : ℝ) * Real.log (n : ℝ) < (Real.log (n : ℝ)) ^ 2 := by
      have h1 : Real.log Kpoly + (Dpoly : ℝ) + 1 < Real.log (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hlogn_gt
      have hlogK_nn : 0 ≤ Real.log Kpoly := Real.log_nonneg (by
        have hnn : (0 : ℝ) ≤ (C : ℝ) * (2 * (C_s : ℝ) + 2) ^ k := by positivity
        unfold Kpoly; linarith)
      nlinarith
    have heq_rhs : Kpoly * (n : ℝ) ^ Dpoly =
        Real.exp (Real.log Kpoly + (Dpoly : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hKpos, Real.exp_nat_mul,
        Real.exp_log (by exact_mod_cast (by omega : 0 < n))]
    exact lt_of_le_of_lt hRx_le (heq_rhs ▸ Real.exp_lt_exp.2 harg_lt)
  have hRx_le_S : R_xor.size ≤ S :=
    Nat.le_floor (by linarith)
  have hS_pos : 0 < S := lt_of_lt_of_le R_xor.size_pos hRx_le_S
  have hS_ge2 : 2 ≤ S := by
    have h2 : (2 : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ 2) := by
      have hsq : 4 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      linarith [Real.add_one_le_exp ((Real.log (n : ℝ)) ^ 2)]
    exact Nat.le_floor h2
  have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have hlogS_le : Real.log (S : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (S : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ 2) := Nat.floor_le (Real.exp_pos _).le
    have h2 := Real.log_le_log (by exact_mod_cast hS_pos) h1
    rwa [Real.log_exp] at h2
  -- Now compare Theorem 6.4 lower bound against `d n ≤ (c_d / 2) * n^2 / (log n)^4`!
  have hlb := hdepth_lb S hS_pos R_xor hRx_le_S
  have hub : (R_xor.depth : ℝ) ≤ (c_d / 2) * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4) :=
    (Nat.cast_le.2 hRx_depth).trans (hN₁ n hnN₁)
  have hlb_ge : c_d * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4) ≤
      c_d * ((n : ℝ) ^ 2 / ((Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ hcd_pos.le
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc
      (Real.log (n : ℝ)) ^ 2 * Real.log (S : ℝ)
          ≤ (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hlogS_le (by positivity)
      _ = (Real.log (n : ℝ)) ^ 4 := by ring
  have hpos_frac : 0 < (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4 := by positivity
  nlinarith

/-- Corollary 6.5 also holds for the weaker formula-size-only polynomial simulation. -/
theorem depth_bounded_resXor_not_pSimulates_resolution_formula_size {d : ℕ → ℕ}
    (hd : IsLittleODepth d) :
    ¬ DepthBoundedResXorPSimulatesRes d := by
  rintro ⟨C, k, hsim⟩
  refine depth_bounded_resXor_not_pSimulates_resolution hd ⟨C, k, fun n hn φ R_res => ?_⟩
  obtain ⟨R_xor, hdepth, hsize⟩ := hsim n hn φ R_res
  refine ⟨R_xor, hdepth, hsize.trans ?_⟩
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) k)

end Papers.lipics_ccc_2026_13

end
