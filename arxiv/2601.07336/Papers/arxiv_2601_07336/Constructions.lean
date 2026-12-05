module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Karpov, Klas Markström, Søren
   Riis, Bei Zhou, "Improved lower bounds for the maximum size of Condorcet domains",
   arXiv:2601.07336, https://arxiv.org/abs/2601.07336. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07336.Defs
public import Papers.arxiv_2601_07336.Restrictions
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Domain constructions, supermultiplicativity, abundance, and Fishburn replacement (Section 7)

Formalization of the two domain constructions (`S₁` and `S₂`) of Section 7 (`main.tex:679-747`),
Proposition 1, Proposition 2 (abundance preservation for the repaired
never-middle construction `S₂ᵐⁱᵈ`), and Fishburn's replacement scheme (`f(n + m - 1) ≥ f(n) f(m)`,
cited in `main.tex:783`). Compiling counterexamples to literal `2N3` `S₂` and peak-pit
concatenation live in `Papers/arxiv_2601_07336/Counterexamples.lean`.

## Main definitions

* `concatRanking`, `concatRankingRev`: concatenations `uv` and `vu` on `A ⊕ B`.
* `concatFin`, `swapConcatFin`: concatenations `uv` and `u₁⋯u_{n-1} v₁ u_n v₂⋯v_m` on `Fin (n+m)`.
* `constructionS1`: the `1N3`--`3N1` construction `S₁(D₁, D₂, A₁, B₁)` (`main.tex:683-693`).
* `constructionS2Mid`: repaired never-middle construction `S₂ᵐⁱᵈ(D₁, D₂)` on `A ⊕ B`.
* `replaceRanking`, `replaceDomain`: Fishburn's replacement scheme (`FISHBURN1996209`).

## Main results

* `supermult_maxCDSize` and `supermult_maxPeakPitCDSize`: Proposition 1 for `f` and `h`.
* `supermult_maxWidthCDSize`: Proposition 1 for maximum-width domains `g_w` via `constructionS2Mid`.
* `isAbundant_constructionS2Mid`: repaired Proposition 2 for `constructionS2Mid`.
* `fishburn_replacement_maxCDSize`: `f(n) * f(m) ≤ f(n + m - 1)` for `1 ≤ n, 1 ≤ m`.
-/

public section

namespace Papers.arxiv_2601_07336

open Cslib.GameTheory.SocialChoice

/-! ### Concatenation rankings on `A ⊕ B` and `Fin (n + m)` -/

section ConcatRankings

variable {A B : Type*}

/-- Pull back a ranking on `A ⊕ B` to `A`. -/
def leftRanking (r : Ranking (A ⊕ B)) : Ranking A where
  Prefers a₁ a₂ := r.Prefers (Sum.inl a₁) (Sum.inl a₂)
  irrefl _ := r.irrefl _
  trans _ _ _ := r.trans _ _ _
  total _ _ h := r.total _ _ (fun heq ↦ h (Sum.inl.inj heq))

/-- Pull back a ranking on `A ⊕ B` to `B`. -/
def rightRanking (r : Ranking (A ⊕ B)) : Ranking B where
  Prefers b₁ b₂ := r.Prefers (Sum.inr b₁) (Sum.inr b₂)
  irrefl _ := r.irrefl _
  trans _ _ _ := r.trans _ _ _
  total _ _ h := r.total _ _ (fun heq ↦ h (Sum.inr.inj heq))

/-- Concatenation `uv` on `A ⊕ B`: every element of `A` is ranked above every element of `B`. -/
def concatRanking (u : Ranking A) (v : Ranking B) : Ranking (A ⊕ B) where
  Prefers x y := match x, y with
    | Sum.inl a₁, Sum.inl a₂ => u.Prefers a₁ a₂
    | Sum.inr b₁, Sum.inr b₂ => v.Prefers b₁ b₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => False
  irrefl x := by cases x with | inl a => exact u.irrefl a | inr b => exact v.irrefl b
  trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact u.trans _ _ _ hxy hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact v.trans _ _ _ hxy hyz
  total x y hxy := by
    cases x <;> cases y
    · exact u.total _ _ (fun h ↦ hxy (congrArg Sum.inl h))
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact v.total _ _ (fun h ↦ hxy (congrArg Sum.inr h))

/-- Reversed concatenation `vu` on `A ⊕ B`: every element of `B` is ranked above every element of
`A`. -/
def concatRankingRev (u : Ranking A) (v : Ranking B) : Ranking (A ⊕ B) where
  Prefers x y := match x, y with
    | Sum.inl a₁, Sum.inl a₂ => u.Prefers a₁ a₂
    | Sum.inr b₁, Sum.inr b₂ => v.Prefers b₁ b₂
    | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl _ => True
  irrefl x := by cases x with | inl a => exact u.irrefl a | inr b => exact v.irrefl b
  trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact u.trans _ _ _ hxy hyz
    · exact False.elim hyz
    · exact False.elim hxy
    · exact False.elim hxy
    · trivial
    · exact False.elim hyz
    · trivial
    · exact v.trans _ _ _ hxy hyz
  total x y hxy := by
    cases x <;> cases y
    · exact u.total _ _ (fun h ↦ hxy (congrArg Sum.inl h))
    · exact Or.inr trivial
    · exact Or.inl trivial
    · exact v.total _ _ (fun h ↦ hxy (congrArg Sum.inr h))

theorem leftRanking_concatRanking (u : Ranking A) (v : Ranking B) :
    leftRanking (concatRanking u v) = u := by
  ext a₁ a₂; rfl

theorem rightRanking_concatRanking (u : Ranking A) (v : Ranking B) :
    rightRanking (concatRanking u v) = v := by
  ext b₁ b₂; rfl

theorem leftRanking_concatRankingRev (u : Ranking A) (v : Ranking B) :
    leftRanking (concatRankingRev u v) = u := by
  ext a₁ a₂; rfl

theorem rightRanking_concatRankingRev (u : Ranking A) (v : Ranking B) :
    rightRanking (concatRankingRev u v) = v := by
  ext b₁ b₂; rfl

theorem concatRanking_reverse (u : Ranking A) (v : Ranking B) :
    (concatRanking u v).reverse = concatRankingRev u.reverse v.reverse := by
  ext x y
  cases x <;> cases y <;> simp [Ranking.reverse_prefers, concatRanking, concatRankingRev]

theorem concatRanking_injective :
    Function.Injective (fun p : Ranking A × Ranking B ↦ concatRanking p.1 p.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hu : u₁ = u₂ := by
    have := congrArg leftRanking h
    simpa [leftRanking_concatRanking] using this
  have hv : v₁ = v₂ := by
    have := congrArg rightRanking h
    simpa [rightRanking_concatRanking] using this
  exact Prod.ext hu hv

theorem concatRankingRev_injective :
    Function.Injective (fun p : Ranking A × Ranking B ↦ concatRankingRev p.1 p.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hu : u₁ = u₂ := by
    have := congrArg leftRanking h
    simpa [leftRanking_concatRankingRev] using this
  have hv : v₁ = v₂ := by
    have := congrArg rightRanking h
    simpa [rightRanking_concatRankingRev] using this
  exact Prod.ext hu hv

theorem concatRanking_ne_concatRankingRev [Nonempty A] [Nonempty B]
    (u₁ u₂ : Ranking A) (v₁ v₂ : Ranking B) :
    concatRanking u₁ v₁ ≠ concatRankingRev u₂ v₂ := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have hpref : (concatRanking u₁ v₁).Prefers (Sum.inl a) (Sum.inr b) := trivial
  rw [h] at hpref
  exact hpref

/-- Pull back a ranking on `Fin (n + m)` to the prefix `Fin n`. -/
def prefixRanking {n m : ℕ} (r : Ranking (Fin (n + m))) : Ranking (Fin n) where
  Prefers a₁ a₂ := r.Prefers (Fin.castAdd m a₁) (Fin.castAdd m a₂)
  irrefl _ := r.irrefl _
  trans _ _ _ := r.trans _ _ _
  total _ _ h := r.total _ _ (fun heq ↦ h (Fin.castAdd_injective n m heq))

/-- Pull back a ranking on `Fin (n + m)` to the suffix `Fin m`. -/
def suffixRanking {n m : ℕ} (r : Ranking (Fin (n + m))) : Ranking (Fin m) where
  Prefers b₁ b₂ := r.Prefers (Fin.natAdd n b₁) (Fin.natAdd n b₂)
  irrefl _ := r.irrefl _
  trans _ _ _ := r.trans _ _ _
  total _ _ h := r.total _ _ (fun heq ↦ h (Fin.natAdd_injective m n heq))

/-- Concatenation `uv` directly on `Fin (n + m)` via `finSumFinEquiv`. -/
def concatFin {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m)) : Ranking (Fin (n + m)) :=
  (concatRanking u v).relabel finSumFinEquiv

/-- Reversed concatenation `vu` directly on `Fin (n + m)` via `finSumFinEquiv`. -/
def concatFinRev {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m)) : Ranking (Fin (n + m)) :=
  (concatRankingRev u v).relabel finSumFinEquiv

theorem prefixRanking_prefers {n m : ℕ} (r : Ranking (Fin (n + m))) (a₁ a₂ : Fin n) :
    (prefixRanking r).Prefers a₁ a₂ ↔ r.Prefers (Fin.castAdd m a₁) (Fin.castAdd m a₂) := Iff.rfl

theorem concatFinRev_prefers_inl {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m))
    (a₁ a₂ : Fin n) :
    (concatFinRev u v).Prefers (Fin.castAdd m a₁) (Fin.castAdd m a₂) ↔ u.Prefers a₁ a₂ := by
  simp only [concatFinRev, Ranking.relabel_prefers]
  have h1 : finSumFinEquiv.symm (Fin.castAdd m a₁) = Sum.inl a₁ := by
    apply finSumFinEquiv.injective; simp
  have h2 : finSumFinEquiv.symm (Fin.castAdd m a₂) = Sum.inl a₂ := by
    apply finSumFinEquiv.injective; simp
  rw [h1, h2]; rfl

theorem concatFinRev_prefers_inr_inl {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m))
    (b : Fin m) (a : Fin n) :
    (concatFinRev u v).Prefers (Fin.natAdd n b) (Fin.castAdd m a) := by
  simp only [concatFinRev, Ranking.relabel_prefers]
  have h1 : finSumFinEquiv.symm (Fin.natAdd n b) = Sum.inr b := by
    apply finSumFinEquiv.injective; simp
  have h2 : finSumFinEquiv.symm (Fin.castAdd m a) = Sum.inl a := by
    apply finSumFinEquiv.injective; simp
  rw [h1, h2]; trivial

theorem concatRanking_prefers_inl_inr {u : Ranking A} {v : Ranking B} (a : A) (b : B) :
    (concatRanking u v).Prefers (Sum.inl a) (Sum.inr b) := trivial

theorem concatRanking_prefers_inl {u : Ranking A} {v : Ranking B} {a₁ a₂ : A} :
    (concatRanking u v).Prefers (Sum.inl a₁) (Sum.inl a₂) ↔ u.Prefers a₁ a₂ := Iff.rfl

theorem concatRankingRev_prefers_inr_inl {u : Ranking A} {v : Ranking B} (b : B) (a : A) :
    (concatRankingRev u v).Prefers (Sum.inr b) (Sum.inl a) := trivial

theorem concatRankingRev_prefers_inl {u : Ranking A} {v : Ranking B} {a₁ a₂ : A} :
    (concatRankingRev u v).Prefers (Sum.inl a₁) (Sum.inl a₂) ↔ u.Prefers a₁ a₂ := Iff.rfl

theorem prefixRanking_concatFin {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m)) :
    prefixRanking (concatFin u v) = u := by
  ext a₁ a₂
  simp only [prefixRanking, concatFin, Ranking.relabel_prefers]
  have h1 : finSumFinEquiv.symm (Fin.castAdd m a₁) = Sum.inl a₁ := by
    apply finSumFinEquiv.injective; simp
  have h2 : finSumFinEquiv.symm (Fin.castAdd m a₂) = Sum.inl a₂ := by
    apply finSumFinEquiv.injective; simp
  rw [h1, h2]; rfl

theorem suffixRanking_concatFin {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m)) :
    suffixRanking (concatFin u v) = v := by
  ext b₁ b₂
  simp only [suffixRanking, concatFin, Ranking.relabel_prefers]
  have h1 : finSumFinEquiv.symm (Fin.natAdd n b₁) = Sum.inr b₁ := by
    apply finSumFinEquiv.injective; simp
  have h2 : finSumFinEquiv.symm (Fin.natAdd n b₂) = Sum.inr b₂ := by
    apply finSumFinEquiv.injective; simp
  rw [h1, h2]; rfl

theorem concatFin_prefers_of_lt_ge {n m : ℕ} (u : Ranking (Fin n)) (v : Ranking (Fin m))
    {x y : Fin (n + m)} (hx : x.val < n) (hy : n ≤ y.val) :
    (concatFin u v).Prefers x y := by
  simp only [concatFin, Ranking.relabel_prefers]
  have h1 : finSumFinEquiv.symm x = Sum.inl ⟨x.val, hx⟩ := by
    apply finSumFinEquiv.injective; apply Fin.ext; simp
  have h2 : finSumFinEquiv.symm y = Sum.inr ⟨y.val - n, by omega⟩ := by
    apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
  rw [h1, h2]; trivial

/-- Swapped concatenation `u₁⋯u_{n-1} v₁ u_n v₂⋯v_m` on `Fin (n + m)` for `1 ≤ n, 1 ≤ m`
(`main.tex`, proof of Proposition 1). -/
noncomputable def swapConcatFin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : Ranking (Fin n)) (v : Ranking (Fin m)) : Ranking (Fin (n + m)) :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let uBot : Fin n := rankingBottom u
  let vTop : Fin m := v.top
  have huBot_not_pref : ∀ a : Fin n, ¬ u.Prefers uBot a := fun a h ↦ by
    rcases eq_or_ne a uBot with rfl | hne
    · exact u.irrefl _ h
    · exact u.irrefl _ (u.trans _ _ _ h (isBottom_rankingBottom u a hne))
  have hvTop_not_beaten : ∀ b : Fin m, ¬ v.Prefers b vTop := fun b h ↦ by
    rcases eq_or_ne b vTop with rfl | hne
    · exact v.irrefl _ h
    · exact v.irrefl _ (v.trans _ _ _ h (v.isTop_top b hne))
  { Prefers := fun x y ↦
      if hx : x.val < n then
        if hy : y.val < n then u.Prefers ⟨x.val, hx⟩ ⟨y.val, hy⟩
        else ¬ (⟨x.val, hx⟩ = uBot ∧ ⟨y.val - n, by omega⟩ = vTop)
      else
        if hy : y.val < n then ⟨x.val - n, by omega⟩ = vTop ∧ ⟨y.val, hy⟩ = uBot
        else v.Prefers ⟨x.val - n, by omega⟩ ⟨y.val - n, by omega⟩
    irrefl := fun x ↦ by
      by_cases hx : x.val < n
      · simp only [hx, ↓reduceDIte]; exact u.irrefl _
      · simp only [hx, ↓reduceDIte]; exact v.irrefl _
    trans := fun x y z hxy hyz ↦ by
      by_cases hx : x.val < n <;> by_cases hy : y.val < n <;> by_cases hz : z.val < n
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        exact u.trans _ _ _ hxy hyz
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        rintro ⟨hxbot, _⟩
        rw [hxbot] at hxy
        exact huBot_not_pref _ hxy
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨hytop, hzbot⟩ := hyz
        have hxne : ⟨x.val, hx⟩ ≠ uBot := fun heq ↦ hxy ⟨heq, hytop⟩
        rw [hzbot]
        exact isBottom_rankingBottom u _ hxne
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        rintro ⟨_, hztop⟩
        rw [hztop] at hyz
        exact hvTop_not_beaten _ hyz
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨_, hybot⟩ := hxy
        rw [hybot] at hyz
        exact False.elim (huBot_not_pref _ hyz)
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨hxtop, hybot⟩ := hxy
        have hzne : ⟨z.val - n, by omega⟩ ≠ vTop := fun heq ↦ hyz ⟨hybot, heq⟩
        rw [hxtop]
        exact v.isTop_top _ hzne
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨hytop, _⟩ := hyz
        rw [hytop] at hxy
        exact False.elim (hvTop_not_beaten _ hxy)
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        exact v.trans _ _ _ hxy hyz
    total := fun x y hxy ↦ by
      by_cases hx : x.val < n <;> by_cases hy : y.val < n
      · simp only [hx, hy, ↓reduceDIte]
        exact u.total _ _ (fun heq ↦ hxy (Fin.ext (by simpa using congrArg Fin.val heq)))
      · simp only [hx, hy, ↓reduceDIte]
        by_cases h : ⟨x.val, hx⟩ = uBot ∧ ⟨y.val - n, by omega⟩ = vTop
        · exact Or.inr ⟨h.2, h.1⟩
        · exact Or.inl h
      · simp only [hx, hy, ↓reduceDIte]
        by_cases h : ⟨x.val - n, by omega⟩ = vTop ∧ ⟨y.val, hy⟩ = uBot
        · exact Or.inl h
        · exact Or.inr (fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩)
      · simp only [hx, hy, ↓reduceDIte]
        exact v.total _ _ (fun heq ↦ hxy (Fin.ext (by
          have hv := congrArg Fin.val heq; dsimp only at hv; omega))) }

theorem prefixRanking_swapConcatFin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : Ranking (Fin n)) (v : Ranking (Fin m)) :
    prefixRanking (swapConcatFin hn hm u v) = u := by
  ext a₁ a₂
  simp only [prefixRanking, swapConcatFin, Fin.val_castAdd, a₁.isLt, a₂.isLt, ↓reduceDIte]

theorem suffixRanking_swapConcatFin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : Ranking (Fin n)) (v : Ranking (Fin m)) :
    suffixRanking (swapConcatFin hn hm u v) = v := by
  ext b₁ b₂
  have h1 : ¬ n + b₁.val < n := by omega
  have h2 : ¬ n + b₂.val < n := by omega
  simp only [suffixRanking, swapConcatFin, Fin.val_natAdd, h1, h2, ↓reduceDIte,
    add_tsub_cancel_left]

theorem concatFin_ne_swapConcatFin {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u₁ u₂ : Ranking (Fin n)) (v₁ v₂ : Ranking (Fin m)) :
    concatFin u₁ v₁ ≠ swapConcatFin hn hm u₂ v₂ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro h
  let x : Fin (n + m) := Fin.castAdd m (rankingBottom u₂)
  let y : Fin (n + m) := Fin.natAdd n v₂.top
  have h1 : (concatFin u₁ v₁).Prefers x y :=
    concatFin_prefers_of_lt_ge u₁ v₁ (by simp [x]) (by simp [y])
  rw [h] at h1
  have hx : x.val < n := by simp [x]
  have hy : ¬ y.val < n := by simp [y]
  simp only [swapConcatFin, hx, hy, ↓reduceDIte] at h1
  apply h1
  constructor
  · apply Fin.ext; simp [x]
  · apply Fin.ext; simp [y]

end ConcatRankings

/-! ### Construction `S₁` (`1N3`--`3N1`, Section 7) and Proposition 1 for `f` and `h` -/

section ConstructionS1

/-- Complete triple assignment for the `1N3`--`3N1` construction `S₁` on `Fin (n + m)`
(`main.tex:683-693`). -/
def assignmentS1 {n m : ℕ} (N₁ : TripleAssignment (Fin n)) (N₂ : TripleAssignment (Fin m))
    (A₁ : Set (Fin n)) (B₁ : Set (Fin m)) [DecidablePred (· ∈ A₁)] [DecidablePred (· ∈ B₁)] :
    TripleAssignment (Fin (n + m)) := fun t ↦
  if h3 : t.thd.val < n then
    N₁ ⟨⟨t.fst.val, lt_trans t.fst_lt_snd (lt_trans t.snd_lt_thd h3)⟩,
        ⟨t.snd.val, lt_trans t.snd_lt_thd h3⟩, ⟨t.thd.val, h3⟩, t.fst_lt_snd, t.snd_lt_thd⟩
  else if h1 : n ≤ t.fst.val then
    N₂ ⟨⟨t.fst.val - n, by omega⟩, ⟨t.snd.val - n, by omega⟩, ⟨t.thd.val - n, by omega⟩,
      by simp only [Fin.lt_def]; have := t.fst_lt_snd; omega,
      by simp only [Fin.lt_def]; have := t.snd_lt_thd; have := t.fst_lt_snd; omega⟩
  else if h2 : t.snd.val < n then
    if ⟨t.fst.val, lt_trans t.fst_lt_snd h2⟩ ∈ A₁ ∧ ⟨t.snd.val, h2⟩ ∈ A₁ then
      AxisNeverRule.oneNBot
    else AxisNeverRule.threeNOne
  else
    if ⟨t.snd.val - n, by omega⟩ ∈ B₁ ∧ ⟨t.thd.val - n, by omega⟩ ∈ B₁ then
      AxisNeverRule.threeNOne
    else AxisNeverRule.oneNBot

/-- The `1N3`--`3N1` construction `S₁(D₁, D₂, A₁, B₁)` (`main.tex:683-693`) on `Fin (n + m)`. -/
def constructionS1 {n m : ℕ} (D₁ : Set (Ranking (Fin n))) (D₂ : Set (Ranking (Fin m)))
    (A₁ : Set (Fin n)) (B₁ : Set (Fin m)) : Set (Ranking (Fin (n + m))) :=
  { r | prefixRanking r ∈ D₁ ∧ suffixRanking r ∈ D₂ ∧
    ∀ t : OrderedTriple (Fin (n + m)),
      (∀ (h1 : t.fst.val < n) (h2 : t.snd.val < n), n ≤ t.thd.val →
        ((⟨t.fst.val, h1⟩ ∈ A₁ ∧ ⟨t.snd.val, h2⟩ ∈ A₁) →
          SatisfiesAxisRule r t.fst t.snd t.thd AxisNeverRule.oneNBot) ∧
        (¬ (⟨t.fst.val, h1⟩ ∈ A₁ ∧ ⟨t.snd.val, h2⟩ ∈ A₁) →
          SatisfiesAxisRule r t.fst t.snd t.thd AxisNeverRule.threeNOne)) ∧
      (∀ (_ : t.fst.val < n) (h2 : n ≤ t.snd.val) (h3 : n ≤ t.thd.val),
        ((⟨t.snd.val - n, by omega⟩ ∈ B₁ ∧ ⟨t.thd.val - n, by omega⟩ ∈ B₁) →
          SatisfiesAxisRule r t.fst t.snd t.thd AxisNeverRule.threeNOne) ∧
        (¬ (⟨t.snd.val - n, by omega⟩ ∈ B₁ ∧ ⟨t.thd.val - n, by omega⟩ ∈ B₁) →
          SatisfiesAxisRule r t.fst t.snd t.thd AxisNeverRule.oneNBot)) }

private theorem satisfies_assignmentS1_of_mem {n m : ℕ}
    {N₁ : TripleAssignment (Fin n)} {N₂ : TripleAssignment (Fin m)}
    {A₁ : Set (Fin n)} {B₁ : Set (Fin m)}
    [DecidablePred (· ∈ A₁)] [DecidablePred (· ∈ B₁)]
    {D₁ : Set (Ranking (Fin n))} {D₂ : Set (Ranking (Fin m))}
    (hN₁ : D₁ ⊆ domainOfAssignment N₁) (hN₂ : D₂ ⊆ domainOfAssignment N₂)
    {r : Ranking (Fin (n + m))} (hr : r ∈ constructionS1 D₁ D₂ A₁ B₁)
    (t : OrderedTriple (Fin (n + m))) :
    SatisfiesAxisRule r t.fst t.snd t.thd (assignmentS1 N₁ N₂ A₁ B₁ t) := by
  unfold assignmentS1
  by_cases h3 : t.thd.val < n
  · rw [dite_eq_left_of_eq_true (eq_true h3)]
    have hsat := (mem_domainOfAssignment_iff.1 (hN₁ hr.1))
      ⟨⟨t.fst.val, lt_trans t.fst_lt_snd (lt_trans t.snd_lt_thd h3)⟩,
        ⟨t.snd.val, lt_trans t.snd_lt_thd h3⟩, ⟨t.thd.val, h3⟩, t.fst_lt_snd, t.snd_lt_thd⟩
    exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := prefixRanking r) (r₂ := r) _
      Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat
  · rw [dite_eq_right_of_eq_false (eq_false h3)]
    by_cases h1 : n ≤ t.fst.val
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      have hsat := (mem_domainOfAssignment_iff.1 (hN₂ hr.2.1))
        ⟨⟨t.fst.val - n, by omega⟩, ⟨t.snd.val - n, by omega⟩, ⟨t.thd.val - n, by omega⟩,
          by simp only [Fin.lt_def]; have := t.fst_lt_snd; omega,
          by simp only [Fin.lt_def]; have := t.snd_lt_thd; have := t.fst_lt_snd; omega⟩
      have hf1 : Fin.natAdd n ⟨t.fst.val - n, by omega⟩ = t.fst := by
        apply Fin.ext; simp; omega
      have hf2 : Fin.natAdd n ⟨t.snd.val - n, by omega⟩ = t.snd := by
        apply Fin.ext; simp; have := t.fst_lt_snd; omega
      have hf3 : Fin.natAdd n ⟨t.thd.val - n, by omega⟩ = t.thd := by
        apply Fin.ext; simp; have := t.fst_lt_snd; have := t.snd_lt_thd; omega
      exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := suffixRanking r) (r₂ := r) _
        (by simp [suffixRanking, hf1, hf2]) (by simp [suffixRanking, hf1, hf2])
        (by simp [suffixRanking, hf2, hf3]) (by simp [suffixRanking, hf2, hf3])
        (by simp [suffixRanking, hf1, hf3]) (by simp [suffixRanking, hf1, hf3])).1 hsat
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : t.snd.val < n
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        have hpair := (hr.2.2 t).1 (lt_trans t.fst_lt_snd h2) h2 (not_lt.1 h3)
        split_ifs with hA
        · exact hpair.1 hA
        · exact hpair.2 hA
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        have hpair := (hr.2.2 t).2 (not_le.1 h1) (not_lt.1 h2) (not_lt.1 h3)
        split_ifs with hB
        · exact hpair.1 hB
        · exact hpair.2 hB

theorem isCondorcetDomain_constructionS1 {n m : ℕ}
    {D₁ : Set (Ranking (Fin n))} {D₂ : Set (Ranking (Fin m))}
    (hD₁ : IsCondorcetDomain D₁) (hD₂ : IsCondorcetDomain D₂)
    (A₁ : Set (Fin n)) (B₁ : Set (Fin m)) :
    IsCondorcetDomain (constructionS1 D₁ D₂ A₁ B₁) := by
  classical
  obtain ⟨N₁, hN₁⟩ := exists_tripleAssignment_subset hD₁
  obtain ⟨N₂, hN₂⟩ := exists_tripleAssignment_subset hD₂
  refine (isCondorcetDomain_domainOfAssignment (assignmentS1 N₁ N₂ A₁ B₁)).mono ?_
  intro r hr
  rw [mem_domainOfAssignment_iff]
  exact satisfies_assignmentS1_of_mem hN₁ hN₂ hr

theorem isPeakPitDomain_constructionS1 {n m : ℕ}
    {D₁ : Set (Ranking (Fin n))} {D₂ : Set (Ranking (Fin m))}
    (hD₁ : IsPeakPitDomain D₁) (hD₂ : IsPeakPitDomain D₂)
    (A₁ : Set (Fin n)) (B₁ : Set (Fin m)) :
    IsPeakPitDomain (constructionS1 D₁ D₂ A₁ B₁) := by
  classical
  rw [isPeakPitDomain_iff] at hD₁ hD₂ ⊢
  obtain ⟨N₁, hpp₁, rfl⟩ := hD₁
  obtain ⟨N₂, hpp₂, rfl⟩ := hD₂
  refine ⟨assignmentS1 N₁ N₂ A₁ B₁, fun t ↦ ?_, ?_⟩
  · unfold assignmentS1
    by_cases h3 : t.thd.val < n
    · rw [dite_eq_left_of_eq_true (eq_true h3)]; exact hpp₁ _
    · rw [dite_eq_right_of_eq_false (eq_false h3)]
      by_cases h1 : n ≤ t.fst.val
      · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact hpp₂ _
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        by_cases h2 : t.snd.val < n
        · rw [dite_eq_left_of_eq_true (eq_true h2)]
          split_ifs
          · exact AxisNeverRule.isPeakPit_oneNBot
          · exact AxisNeverRule.isPeakPit_threeNOne
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
          split_ifs
          · exact AxisNeverRule.isPeakPit_threeNOne
          · exact AxisNeverRule.isPeakPit_oneNBot
  · ext r
    rw [mem_domainOfAssignment_iff]
    constructor
    · exact satisfies_assignmentS1_of_mem Set.Subset.rfl Set.Subset.rfl
    · intro hr
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_domainOfAssignment_iff]
        intro t
        let t' : OrderedTriple (Fin (n + m)) :=
          ⟨Fin.castAdd m t.fst, Fin.castAdd m t.snd, Fin.castAdd m t.thd,
            t.fst_lt_snd, t.snd_lt_thd⟩
        have hsat := hr t'
        have h3 : t'.thd.val < n := by simp [t']
        unfold assignmentS1 at hsat
        rw [dite_eq_left_of_eq_true (eq_true h3)] at hsat
        exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) (r₂ := prefixRanking r) (N₁ t)
          Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat
      · rw [mem_domainOfAssignment_iff]
        intro t
        let t' : OrderedTriple (Fin (n + m)) :=
          ⟨Fin.natAdd n t.fst, Fin.natAdd n t.snd, Fin.natAdd n t.thd,
            (Fin.natAdd_lt_natAdd_iff n).2 t.fst_lt_snd,
            (Fin.natAdd_lt_natAdd_iff n).2 t.snd_lt_thd⟩
        have hsat := hr t'
        have h3 : ¬ t'.thd.val < n := by simp [t']
        have h1 : n ≤ t'.fst.val := by simp [t']
        unfold assignmentS1 at hsat
        rw [dite_eq_right_of_eq_false (eq_false h3), dite_eq_left_of_eq_true (eq_true h1)] at hsat
        have hlt1 : (⟨t'.fst.val - n, by omega⟩ : Fin m) < ⟨t'.snd.val - n, by omega⟩ := by
          simp only [Fin.lt_def]; have := t'.fst_lt_snd; omega
        have hlt2 : (⟨t'.snd.val - n, by omega⟩ : Fin m) < ⟨t'.thd.val - n, by omega⟩ := by
          simp only [Fin.lt_def]; have := t'.snd_lt_thd; have := t'.fst_lt_snd; omega
        have hteq : (⟨⟨t'.fst.val - n, by omega⟩, ⟨t'.snd.val - n, by omega⟩,
            ⟨t'.thd.val - n, by omega⟩, hlt1, hlt2⟩ : OrderedTriple (Fin m)) = t := by
          apply OrderedTriple.ext <;> apply Fin.ext <;> simp [t']
        rw [hteq] at hsat
        exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) (r₂ := suffixRanking r) (N₂ t)
          Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat
      · intro t
        refine ⟨fun h1 h2 h3 ↦ ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩,
          fun h1 h2 h3 ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩⟩
        · have hsat := hr t
          unfold assignmentS1 at hsat
          rw [dite_eq_right_of_eq_false (eq_false (not_lt.2 h3)),
            dite_eq_right_of_eq_false (eq_false (not_le.2 h1)),
            dite_eq_left_of_eq_true (eq_true h2)] at hsat
          simpa [hA] using hsat
        · have hsat := hr t
          unfold assignmentS1 at hsat
          rw [dite_eq_right_of_eq_false (eq_false (not_lt.2 h3)),
            dite_eq_right_of_eq_false (eq_false (not_le.2 h1)),
            dite_eq_left_of_eq_true (eq_true h2)] at hsat
          simpa [hA] using hsat
        · have hsat := hr t
          unfold assignmentS1 at hsat
          rw [dite_eq_right_of_eq_false (eq_false (not_lt.2 h3)),
            dite_eq_right_of_eq_false (eq_false (not_le.2 h1)),
            dite_eq_right_of_eq_false (eq_false (not_lt.2 h2))] at hsat
          simpa [hB] using hsat
        · have hsat := hr t
          unfold assignmentS1 at hsat
          rw [dite_eq_right_of_eq_false (eq_false (not_lt.2 h3)),
            dite_eq_right_of_eq_false (eq_false (not_le.2 h1)),
            dite_eq_right_of_eq_false (eq_false (not_lt.2 h2))] at hsat
          simpa [hB] using hsat

theorem concatFin_mem_constructionS1_empty {n m : ℕ}
    {D₁ : Set (Ranking (Fin n))} {D₂ : Set (Ranking (Fin m))}
    {u : Ranking (Fin n)} {v : Ranking (Fin m)} (hu : u ∈ D₁) (hv : v ∈ D₂) :
    concatFin u v ∈ constructionS1 D₁ D₂ ∅ ∅ := by
  refine ⟨by rw [prefixRanking_concatFin]; exact hu,
    by rw [suffixRanking_concatFin]; exact hv, fun t ↦ ⟨?_, ?_⟩⟩
  · intro h1 _ h3
    refine ⟨fun hA ↦ False.elim hA.1, fun _ ↦ ?_⟩
    rw [satisfiesAxisRule_threeNOne_iff, hasTriplePos_top_iff]
    rintro ⟨h31, _⟩
    exact (concatFin u v).irrefl _ ((concatFin u v).trans _ _ _ h31
      (concatFin_prefers_of_lt_ge u v h1 h3))
  · intro h1 h2 _
    refine ⟨fun hB ↦ False.elim hB.1, fun _ ↦ ?_⟩
    rw [satisfiesAxisRule_oneNBot_iff, hasTriplePos_bot_iff]
    rintro ⟨h21, _⟩
    exact (concatFin u v).irrefl _ ((concatFin u v).trans _ _ _ h21
      (concatFin_prefers_of_lt_ge u v h1 h2))

theorem swapConcatFin_mem_constructionS1_empty {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {D₁ : Set (Ranking (Fin n))} {D₂ : Set (Ranking (Fin m))}
    {u : Ranking (Fin n)} {v : Ranking (Fin m)} (hu : u ∈ D₁) (hv : v ∈ D₂) :
    swapConcatFin hn hm u v ∈ constructionS1 D₁ D₂ ∅ ∅ := by
  refine ⟨by rw [prefixRanking_swapConcatFin]; exact hu,
    by rw [suffixRanking_swapConcatFin]; exact hv, fun t ↦ ⟨?_, ?_⟩⟩
  · intro h1 h2 h3
    refine ⟨fun hA ↦ False.elim hA.1, fun _ ↦ ?_⟩
    rw [satisfiesAxisRule_threeNOne_iff, hasTriplePos_top_iff]
    rintro ⟨h31, h32⟩
    have hn3 : ¬ t.thd.val < n := not_lt.2 h3
    simp only [swapConcatFin, hn3, h1, h2, ↓reduceDIte] at h31 h32
    have heq : (⟨t.fst.val, h1⟩ : Fin n) = ⟨t.snd.val, h2⟩ := h31.2.trans h32.2.symm
    exact ne_of_lt t.fst_lt_snd (Fin.ext (by simpa using congrArg Fin.val heq))
  · intro h1 h2 h3
    refine ⟨fun hB ↦ False.elim hB.1, fun _ ↦ ?_⟩
    rw [satisfiesAxisRule_oneNBot_iff, hasTriplePos_bot_iff]
    rintro ⟨h21, h31⟩
    have hn2 : ¬ t.snd.val < n := not_lt.2 h2
    have hn3 : ¬ t.thd.val < n := not_lt.2 h3
    simp only [swapConcatFin, hn2, hn3, h1, ↓reduceDIte] at h21 h31
    have heq : (⟨t.snd.val - n, by omega⟩ : Fin m) = ⟨t.thd.val - n, by omega⟩ :=
      h21.1.trans h31.1.symm
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have := t.snd_lt_thd
    omega

/-- Cardinality lower bound for `constructionS1 D₁ D₂ ∅ ∅`: at least `2 * |D₁| * |D₂|` for
`1 ≤ n, 1 ≤ m` (`main.tex`, proof of Proposition 1). -/
theorem two_mul_ncard_le_constructionS1_empty {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (D₁ : Set (Ranking (Fin n))) (D₂ : Set (Ranking (Fin m))) :
    2 * D₁.ncard * D₂.ncard ≤ (constructionS1 D₁ D₂ ∅ ∅).ncard := by
  have : Finite (Ranking (Fin (n + m))) := finite_ranking
  have : Finite (Ranking (Fin n)) := finite_ranking
  have : Finite (Ranking (Fin m)) := finite_ranking
  let S_cat : Set (Ranking (Fin (n + m))) :=
    (fun p : Ranking (Fin n) × Ranking (Fin m) ↦ concatFin p.1 p.2) '' (D₁ ×ˢ D₂)
  let S_swap : Set (Ranking (Fin (n + m))) :=
    (fun p : Ranking (Fin n) × Ranking (Fin m) ↦ swapConcatFin hn hm p.1 p.2) '' (D₁ ×ˢ D₂)
  have hsub1 : S_cat ⊆ constructionS1 D₁ D₂ ∅ ∅ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact concatFin_mem_constructionS1_empty hu hv
  have hsub2 : S_swap ⊆ constructionS1 D₁ D₂ ∅ ∅ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact swapConcatFin_mem_constructionS1_empty hn hm hu hv
  have hdisj : Disjoint S_cat S_swap := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u₁, v₁⟩, -, rfl⟩ ⟨⟨u₂, v₂⟩, -, h⟩
    exact concatFin_ne_swapConcatFin hn hm u₁ u₂ v₁ v₂ h.symm
  have hinj1 : Function.Injective
      (fun p : Ranking (Fin n) × Ranking (Fin m) ↦ concatFin p.1 p.2) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    exact Prod.ext
      (by simpa [prefixRanking_concatFin] using congrArg prefixRanking h)
      (by simpa [suffixRanking_concatFin] using congrArg suffixRanking h)
  have hinj2 : Function.Injective
      (fun p : Ranking (Fin n) × Ranking (Fin m) ↦ swapConcatFin hn hm p.1 p.2) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    exact Prod.ext
      (by simpa [prefixRanking_swapConcatFin] using congrArg prefixRanking h)
      (by simpa [suffixRanking_swapConcatFin] using congrArg suffixRanking h)
  have hcard1 : S_cat.ncard = D₁.ncard * D₂.ncard := by
    rw [Set.ncard_image_of_injective _ hinj1, Set.ncard_prod]
  have hcard2 : S_swap.ncard = D₁.ncard * D₂.ncard := by
    rw [Set.ncard_image_of_injective _ hinj2, Set.ncard_prod]
  have hunion : (S_cat ∪ S_swap).ncard ≤ (constructionS1 D₁ D₂ ∅ ∅).ncard :=
    Set.ncard_le_ncard (Set.union_subset hsub1 hsub2) (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard1, hcard2] at hunion
  linarith

/-- **Proposition 1 for `f`** (`main.tex`, Proposition `\ref{superadde}`):
`2 * f(n) * f(m) ≤ f(n + m)` for all `1 ≤ n, 1 ≤ m`. -/
theorem supermult_maxCDSize {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    2 * maxCDSize n * maxCDSize m ≤ maxCDSize (n + m) := by
  obtain ⟨D₁, hD₁, hc₁⟩ := exists_attains_maxCDSize n
  obtain ⟨D₂, hD₂, hc₂⟩ := exists_attains_maxCDSize m
  rw [← hc₁, ← hc₂]
  exact (two_mul_ncard_le_constructionS1_empty hn hm D₁ D₂).trans
    (ncard_le_maxCDSize (isCondorcetDomain_constructionS1 hD₁ hD₂ ∅ ∅))

/-- **Proposition 1 for `h`** (`main.tex`, Proposition `\ref{superadde}`):
`2 * h(n) * h(m) ≤ h(n + m)` for all `1 ≤ n, 1 ≤ m`. -/
theorem supermult_maxPeakPitCDSize {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    2 * maxPeakPitCDSize n * maxPeakPitCDSize m ≤ maxPeakPitCDSize (n + m) := by
  obtain ⟨D₁, hD₁, hc₁⟩ := exists_attains_maxPeakPitCDSize n
  obtain ⟨D₂, hD₂, hc₂⟩ := exists_attains_maxPeakPitCDSize m
  rw [← hc₁, ← hc₂]
  exact (two_mul_ncard_le_constructionS1_empty hn hm D₁ D₂).trans
    (ncard_le_maxPeakPitCDSize (isPeakPitDomain_constructionS1 hD₁ hD₂ ∅ ∅))

end ConstructionS1

/-! ### Repaired `S₂ᵐⁱᵈ` (never-middle), Proposition 1 for `g_w`, and Proposition 2 -/

section ConstructionS2Mid

variable {A B : Type*}

/-- Repaired second construction `S₂ᵐⁱᵈ(D₁, D₂)` on `A ⊕ B`: keep `D₁` on `A` and `D₂` on `B`,
assign `3N2` (`b` never middle) to `{a₁, a₂, b}`, and assign `1N2` (`a` never middle) to
`{a, b₁, b₂}`. This is the unique mixed-triple condition satisfied by all concatenations `uv`
and `vu`. -/
def constructionS2Mid (D₁ : Set (Ranking A)) (D₂ : Set (Ranking B)) : Set (Ranking (A ⊕ B)) :=
  { r | leftRanking r ∈ D₁ ∧ rightRanking r ∈ D₂ ∧
    (∀ a₁ a₂ : A, a₁ ≠ a₂ → ∀ b : B,
      ¬ HasTriplePos r (Sum.inr b) (Sum.inl a₁) (Sum.inl a₂) .mid) ∧
    (∀ a : A, ∀ b₁ b₂ : B, b₁ ≠ b₂ →
      ¬ HasTriplePos r (Sum.inl a) (Sum.inr b₁) (Sum.inr b₂) .mid) }

theorem isCondorcetDomain_constructionS2Mid {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)}
    (hD₁ : IsCondorcetDomain D₁) (hD₂ : IsCondorcetDomain D₂) :
    IsCondorcetDomain (constructionS2Mid D₁ D₂) := by
  rw [isCondorcetDomain_iff_forall_triple_never] at hD₁ hD₂ ⊢
  intro x y z hxy hyz hxz
  rw [hasNeverConditionOn_iff]
  cases x with
  | inl a₁ =>
    cases y with
    | inl a₂ =>
      cases z with
      | inl a₃ =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₁ a₁ a₂ a₃
          (fun h ↦ hxy (congrArg Sum.inl h))
          (fun h ↦ hyz (congrArg Sum.inl h))
          (fun h ↦ hxz (congrArg Sum.inl h)))
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; intro r hr hpos
          exact h (leftRanking r) hr.1
            ((hasTriplePos_iff_of_prefers_iff (r₁ := r) (r₂ := leftRanking r) p
              Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; intro r hr hpos
          exact h (leftRanking r) hr.1
            ((hasTriplePos_iff_of_prefers_iff (r₁ := r) (r₂ := leftRanking r) p
              Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; intro r hr hpos
          exact h (leftRanking r) hr.1
            ((hasTriplePos_iff_of_prefers_iff (r₁ := r) (r₂ := leftRanking r) p
              Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
      | inr b =>
        refine ⟨.mid, Or.inr (Or.inr (satisfiesNeverOn_iff.2 (fun r hr ↦
          hr.2.2.1 a₁ a₂ (fun h ↦ hxy (congrArg Sum.inl h)) b)))⟩
    | inr b₁ =>
      cases z with
      | inl a₂ =>
        refine ⟨.mid, Or.inr (Or.inl (satisfiesNeverOn_iff.2 (fun r hr ↦
          hr.2.2.1 a₁ a₂ (fun h ↦ hxz (congrArg Sum.inl h)) b₁)))⟩
      | inr b₂ =>
        refine ⟨.mid, Or.inl (satisfiesNeverOn_iff.2 (fun r hr ↦
          hr.2.2.2 a₁ b₁ b₂ (fun h ↦ hyz (congrArg Sum.inr h))))⟩
  | inr b₁ =>
    cases y with
    | inl a₁ =>
      cases z with
      | inl a₂ =>
        refine ⟨.mid, Or.inl (satisfiesNeverOn_iff.2 (fun r hr ↦
          hr.2.2.1 a₁ a₂ (fun h ↦ hyz (congrArg Sum.inl h)) b₁))⟩
      | inr b₂ =>
        refine ⟨.mid, Or.inr (Or.inl (satisfiesNeverOn_iff.2 (fun r hr ↦
          hr.2.2.2 a₁ b₁ b₂ (fun h ↦ hxz (congrArg Sum.inr h)))))⟩
    | inr b₂ =>
      cases z with
      | inl a =>
        refine ⟨.mid, Or.inr (Or.inr (satisfiesNeverOn_iff.2 (fun r hr ↦
          hr.2.2.2 a b₁ b₂ (fun h ↦ hxy (congrArg Sum.inr h)))))⟩
      | inr b₃ =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₂ b₁ b₂ b₃
          (fun h ↦ hxy (congrArg Sum.inr h))
          (fun h ↦ hyz (congrArg Sum.inr h))
          (fun h ↦ hxz (congrArg Sum.inr h)))
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; intro r hr hpos
          exact h (rightRanking r) hr.2.1
            ((hasTriplePos_iff_of_prefers_iff (r₁ := r) (r₂ := rightRanking r) p
              Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; intro r hr hpos
          exact h (rightRanking r) hr.2.1
            ((hasTriplePos_iff_of_prefers_iff (r₁ := r) (r₂ := rightRanking r) p
              Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; intro r hr hpos
          exact h (rightRanking r) hr.2.1
            ((hasTriplePos_iff_of_prefers_iff (r₁ := r) (r₂ := rightRanking r) p
              Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)

theorem concatRanking_mem_constructionS2Mid {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)}
    {u : Ranking A} {v : Ranking B} (hu : u ∈ D₁) (hv : v ∈ D₂) :
    concatRanking u v ∈ constructionS2Mid D₁ D₂ := by
  refine ⟨by rw [leftRanking_concatRanking]; exact hu,
    by rw [rightRanking_concatRanking]; exact hv, ?_, ?_⟩
  · intro a₁ a₂ _ b hmid
    rw [hasTriplePos_mid_iff] at hmid
    rcases hmid with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  · intro a b₁ b₂ _ hmid
    rw [hasTriplePos_mid_iff] at hmid
    rcases hmid with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

theorem concatRankingRev_mem_constructionS2Mid {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)}
    {u : Ranking A} {v : Ranking B} (hu : u ∈ D₁) (hv : v ∈ D₂) :
    concatRankingRev u v ∈ constructionS2Mid D₁ D₂ := by
  refine ⟨by rw [leftRanking_concatRankingRev]; exact hu,
    by rw [rightRanking_concatRankingRev]; exact hv, ?_, ?_⟩
  · intro a₁ a₂ _ b hmid
    rw [hasTriplePos_mid_iff] at hmid
    rcases hmid with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  · intro a b₁ b₂ _ hmid
    rw [hasTriplePos_mid_iff] at hmid
    rcases hmid with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

theorem hasMaxWidth_constructionS2Mid {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)}
    (h₁ : HasMaxWidth D₁) (h₂ : HasMaxWidth D₂) :
    HasMaxWidth (constructionS2Mid D₁ D₂) := by
  rw [hasMaxWidth_iff] at h₁ h₂ ⊢
  obtain ⟨u, hu, hurev⟩ := h₁
  obtain ⟨v, hv, hvrev⟩ := h₂
  refine ⟨concatRanking u v, concatRanking_mem_constructionS2Mid hu hv, ?_⟩
  rw [concatRanking_reverse]
  exact concatRankingRev_mem_constructionS2Mid hurev hvrev

theorem two_mul_ncard_le_constructionS2Mid [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (D₁ : Set (Ranking A)) (D₂ : Set (Ranking B)) :
    2 * D₁.ncard * D₂.ncard ≤ (constructionS2Mid D₁ D₂).ncard := by
  have : Finite (Ranking A) := finite_ranking
  have : Finite (Ranking B) := finite_ranking
  have : Finite (Ranking (A ⊕ B)) := finite_ranking
  let S₁ : Set (Ranking (A ⊕ B)) :=
    (fun p : Ranking A × Ranking B ↦ concatRanking p.1 p.2) '' (D₁ ×ˢ D₂)
  let S₂ : Set (Ranking (A ⊕ B)) :=
    (fun p : Ranking A × Ranking B ↦ concatRankingRev p.1 p.2) '' (D₁ ×ˢ D₂)
  have hsub₁ : S₁ ⊆ constructionS2Mid D₁ D₂ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact concatRanking_mem_constructionS2Mid hu hv
  have hsub₂ : S₂ ⊆ constructionS2Mid D₁ D₂ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact concatRankingRev_mem_constructionS2Mid hu hv
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u₁, v₁⟩, -, rfl⟩ ⟨⟨u₂, v₂⟩, -, h⟩
    exact concatRanking_ne_concatRankingRev u₁ u₂ v₁ v₂ h.symm
  have h1 : S₁.ncard = D₁.ncard * D₂.ncard := by
    rw [Set.ncard_image_of_injective _ concatRanking_injective, Set.ncard_prod]
  have h2 : S₂.ncard = D₁.ncard * D₂.ncard := by
    rw [Set.ncard_image_of_injective _ concatRankingRev_injective, Set.ncard_prod]
  have hu : (S₁ ∪ S₂).ncard ≤ (constructionS2Mid D₁ D₂).ncard :=
    Set.ncard_le_ncard (Set.union_subset hsub₁ hsub₂) (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h1, h2] at hu
  linarith

/-- **Repaired Proposition 1 for maximum-width domains `g_w`** (`main.tex:722-725`):
`2 * g_w(n) * g_w(m) ≤ g_w(n + m)` for all `1 ≤ n, 1 ≤ m`. -/
theorem supermult_maxWidthCDSize {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    2 * maxWidthCDSize n * maxWidthCDSize m ≤ maxWidthCDSize (n + m) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨D₁, hD₁, hmw₁, hc₁⟩ := exists_attains_maxWidthCDSize n
  obtain ⟨D₂, hD₂, hmw₂, hc₂⟩ := exists_attains_maxWidthCDSize m
  let Dsum := constructionS2Mid D₁ D₂
  let D : Set (Ranking (Fin (n + m))) :=
    (fun r : Ranking (Fin n ⊕ Fin m) ↦ r.relabel finSumFinEquiv) '' Dsum
  have hD : IsCondorcetDomain D :=
    (isCondorcetDomain_constructionS2Mid hD₁ hD₂).relabel finSumFinEquiv
  have hmw : HasMaxWidth D := by
    rw [hasMaxWidth_iff]
    obtain ⟨r, hr, hrev⟩ := hasMaxWidth_iff.1 (hasMaxWidth_constructionS2Mid hmw₁ hmw₂)
    refine ⟨r.relabel finSumFinEquiv, ⟨r, hr, rfl⟩, ⟨r.reverse, hrev, ?_⟩⟩
    ext x y; simp [Ranking.reverse_prefers, Ranking.relabel_prefers]
  have hrelabel_inj : Function.Injective
      (fun r : Ranking (Fin n ⊕ Fin m) ↦ r.relabel finSumFinEquiv) := by
    intro r₁ r₂ h
    ext x y
    have hxy := congrArg (fun s : Ranking (Fin (n + m)) ↦
      s.Prefers (finSumFinEquiv x) (finSumFinEquiv y)) h
    simpa [Ranking.relabel_prefers] using hxy
  have hcard : D.ncard = Dsum.ncard := Set.ncard_image_of_injective Dsum hrelabel_inj
  rw [← hc₁, ← hc₂]
  calc 2 * D₁.ncard * D₂.ncard
      ≤ Dsum.ncard := two_mul_ncard_le_constructionS2Mid D₁ D₂
    _ = D.ncard := hcard.symm
    _ ≤ maxWidthCDSize (n + m) := ncard_le_maxWidthCDSize hD hmw

/-- **Repaired Proposition 2** (`main.tex:730-747`): if `D₁` and `D₂` are `(k, 2^{k-1})`-abundant
for every `k ≤ t`, then so is `constructionS2Mid D₁ D₂`. -/
theorem isAbundant_constructionS2Mid {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)} {t : ℕ}
    (h₁ : ∀ k ≤ t, IsAbundant D₁ k (2 ^ (k - 1)))
    (h₂ : ∀ k ≤ t, IsAbundant D₂ k (2 ^ (k - 1))) :
    ∀ k ≤ t, IsAbundant (constructionS2Mid D₁ D₂) k (2 ^ (k - 1)) := by
  classical
  have hne₁ : D₁.Nonempty := by
    have h0 := (isAbundant_iff.1 (h₁ 0 (Nat.zero_le t))) ∅ Finset.card_empty
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hempty : restrictDomain D₁ ((∅ : Finset A) : Set A) = ∅ := by
      ext s; rw [mem_restrictDomain_iff]; simp [hemp]
    rw [hempty, Set.ncard_empty] at h0
    omega
  have hne₂ : D₂.Nonempty := by
    have h0 := (isAbundant_iff.1 (h₂ 0 (Nat.zero_le t))) ∅ Finset.card_empty
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hempty : restrictDomain D₂ ((∅ : Finset B) : Set B) = ∅ := by
      ext s; rw [mem_restrictDomain_iff]; simp [hemp]
    rw [hempty, Set.ncard_empty] at h0
    omega
  intro k hk
  rw [isAbundant_iff]
  intro S hScard
  let T₁ : Finset A := S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
  let T₂ : Finset B := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  have hSsplit : S = T₁.image (Sum.inl : A → A ⊕ B) ∪ T₂.image (Sum.inr : B → A ⊕ B) := by
    ext x
    cases x with
    | inl a => simp [T₁]
    | inr b => simp [T₂]
  have hdisjT : Disjoint (T₁.image (Sum.inl : A → A ⊕ B)) (T₂.image (Sum.inr : B → A ⊕ B)) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, -, rfl⟩ := h1
    obtain ⟨_, -, h⟩ := h2
    cases h
  have hcard_sum : T₁.card + T₂.card = k := by
    have h1 := Finset.card_image_of_injective T₁ (f := (Sum.inl : A → A ⊕ B)) Sum.inl_injective
    have h2 := Finset.card_image_of_injective T₂ (f := (Sum.inr : B → A ⊕ B)) Sum.inr_injective
    rw [← hScard, hSsplit, Finset.card_union_of_disjoint hdisjT, h1, h2]
  have : Finite (Ranking (S : Set (A ⊕ B))) := finite_ranking
  have : Finite (Ranking (T₁ : Set A)) := finite_ranking
  have : Finite (Ranking (T₂ : Set B)) := finite_ranking
  -- Clean equivalence `S ≃ T₁ ⊕ T₂`.
  let eS : (S : Set (A ⊕ B)) ≃ (T₁ : Set A) ⊕ (T₂ : Set B) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | Sum.inl a, hx => Sum.inl ⟨a, by simpa [T₁] using hx⟩
        | Sum.inr b, hx => Sum.inr ⟨b, by simpa [T₂] using hx⟩
      invFun := fun y ↦ match y with
        | Sum.inl a => ⟨Sum.inl a.1, by simpa [T₁] using a.2⟩
        | Sum.inr b => ⟨Sum.inr b.1, by simpa [T₂] using b.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }
  let f₁ : Ranking (T₁ : Set A) × Ranking (T₂ : Set B) → Ranking (S : Set (A ⊕ B)) :=
    fun p ↦ (concatRanking p.1 p.2).relabel eS.symm
  let f₂ : Ranking (T₁ : Set A) × Ranking (T₂ : Set B) → Ranking (S : Set (A ⊕ B)) :=
    fun p ↦ (concatRankingRev p.1 p.2).relabel eS.symm
  have hf₁inj : Function.Injective f₁ := by
    intro p₁ p₂ h
    have h' : concatRanking p₁.1 p₁.2 = concatRanking p₂.1 p₂.2 := by
      ext x y
      have hxy := congrArg (fun r : Ranking (S : Set (A ⊕ B)) ↦
        r.Prefers (eS.symm x) (eS.symm y)) h
      simpa [f₁, Ranking.relabel_prefers] using hxy
    exact concatRanking_injective h'
  have hf₂inj : Function.Injective f₂ := by
    intro p₁ p₂ h
    have h' : concatRankingRev p₁.1 p₁.2 = concatRankingRev p₂.1 p₂.2 := by
      ext x y
      have hxy := congrArg (fun r : Ranking (S : Set (A ⊕ B)) ↦
        r.Prefers (eS.symm x) (eS.symm y)) h
      simpa [f₂, Ranking.relabel_prefers] using hxy
    exact concatRankingRev_injective h'
  have hf₁sub : f₁ '' (restrictDomain D₁ (T₁ : Set A) ×ˢ restrictDomain D₂ (T₂ : Set B)) ⊆
      restrictDomain (constructionS2Mid D₁ D₂) (S : Set (A ⊕ B)) := by
    rintro _ ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_restrictDomain_iff.1 hs₁
    obtain ⟨v, hv, rfl⟩ := mem_restrictDomain_iff.1 hs₂
    rw [mem_restrictDomain_iff]
    refine ⟨concatRanking u v, concatRanking_mem_constructionS2Mid hu hv, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    cases x <;> cases y <;>
      simp [f₁, eS, Ranking.relabel_prefers, Ranking.restrict_prefers, concatRanking]
  have hf₂sub : f₂ '' (restrictDomain D₁ (T₁ : Set A) ×ˢ restrictDomain D₂ (T₂ : Set B)) ⊆
      restrictDomain (constructionS2Mid D₁ D₂) (S : Set (A ⊕ B)) := by
    rintro _ ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_restrictDomain_iff.1 hs₁
    obtain ⟨v, hv, rfl⟩ := mem_restrictDomain_iff.1 hs₂
    rw [mem_restrictDomain_iff]
    refine ⟨concatRankingRev u v, concatRankingRev_mem_constructionS2Mid hu hv, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    cases x <;> cases y <;>
      simp [f₂, eS, Ranking.relabel_prefers, Ranking.restrict_prefers, concatRankingRev]
  by_cases hT₂ : T₂ = ∅
  · have hk1 : T₁.card = k := by simpa [hT₂] using hcard_sum
    have hab1 := (isAbundant_iff.1 (h₁ k hk)) T₁ hk1
    obtain ⟨v₀, hv₀⟩ := hne₂
    have h2ge1 : 1 ≤ (restrictDomain D₂ (T₂ : Set B)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨v₀.restrict (T₂ : Set B),
        mem_restrictDomain_iff.2 ⟨v₀, hv₀, rfl⟩⟩
    have hprod := Set.ncard_le_ncard hf₁sub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ hf₁inj, Set.ncard_prod] at hprod
    calc 2 ^ (k - 1)
        ≤ (restrictDomain D₁ (T₁ : Set A)).ncard * 1 := by simpa using hab1
      _ ≤ (restrictDomain D₁ (T₁ : Set A)).ncard * (restrictDomain D₂ (T₂ : Set B)).ncard :=
          Nat.mul_le_mul_left _ h2ge1
      _ ≤ (restrictDomain (constructionS2Mid D₁ D₂) (S : Set (A ⊕ B))).ncard := hprod
  · by_cases hT₁ : T₁ = ∅
    · have hk2 : T₂.card = k := by simpa [hT₁] using hcard_sum
      have hab2 := (isAbundant_iff.1 (h₂ k hk)) T₂ hk2
      obtain ⟨u₀, hu₀⟩ := hne₁
      have h1ge1 : 1 ≤ (restrictDomain D₁ (T₁ : Set A)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨u₀.restrict (T₁ : Set A),
          mem_restrictDomain_iff.2 ⟨u₀, hu₀, rfl⟩⟩
      have hprod := Set.ncard_le_ncard hf₁sub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ hf₁inj, Set.ncard_prod] at hprod
      calc 2 ^ (k - 1)
          ≤ 1 * (restrictDomain D₂ (T₂ : Set B)).ncard := by simpa using hab2
        _ ≤ (restrictDomain D₁ (T₁ : Set A)).ncard * (restrictDomain D₂ (T₂ : Set B)).ncard :=
            Nat.mul_le_mul_right _ h1ge1
        _ ≤ (restrictDomain (constructionS2Mid D₁ D₂) (S : Set (A ⊕ B))).ncard := hprod
    · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.2 hT₁
      obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.2 hT₂
      have h1pos : 1 ≤ T₁.card := Finset.card_pos.2 ⟨a₀, ha₀⟩
      have h2pos : 1 ≤ T₂.card := Finset.card_pos.2 ⟨b₀, hb₀⟩
      have hab1 := (isAbundant_iff.1 (h₁ T₁.card (by omega))) T₁ rfl
      have hab2 := (isAbundant_iff.1 (h₂ T₂.card (by omega))) T₂ rfl
      have hfdisj : Disjoint
          (f₁ '' (restrictDomain D₁ (T₁ : Set A) ×ˢ restrictDomain D₂ (T₂ : Set B)))
          (f₂ '' (restrictDomain D₁ (T₁ : Set A) ×ˢ restrictDomain D₂ (T₂ : Set B))) := by
        rw [Set.disjoint_left]
        rintro _ ⟨p₁, -, rfl⟩ ⟨p₂, -, h⟩
        have hne : concatRanking p₁.1 p₁.2 ≠ concatRankingRev p₂.1 p₂.2 := by
          have : Nonempty (T₁ : Set A) := ⟨⟨a₀, ha₀⟩⟩
          have : Nonempty (T₂ : Set B) := ⟨⟨b₀, hb₀⟩⟩
          exact concatRanking_ne_concatRankingRev p₁.1 p₂.1 p₁.2 p₂.2
        apply hne
        ext x y
        have hxy := congrArg (fun r : Ranking (S : Set (A ⊕ B)) ↦
          r.Prefers (eS.symm x) (eS.symm y)) h.symm
        simpa [f₁, f₂, Ranking.relabel_prefers] using hxy
      have hcard_union :
          2 * (restrictDomain D₁ (T₁ : Set A)).ncard * (restrictDomain D₂ (T₂ : Set B)).ncard ≤
            (restrictDomain (constructionS2Mid D₁ D₂) (S : Set (A ⊕ B))).ncard := by
        have hu := Set.ncard_le_ncard (Set.union_subset hf₁sub hf₂sub) (Set.toFinite _)
        rw [Set.ncard_union_eq hfdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ hf₁inj, Set.ncard_image_of_injective _ hf₂inj,
          Set.ncard_prod] at hu
        linarith
      have hpow : 2 ^ (k - 1) = 2 * 2 ^ (T₁.card - 1) * 2 ^ (T₂.card - 1) := by
        rw [mul_assoc, ← pow_add, ← pow_succ']
        congr 1
        omega
      calc 2 ^ (k - 1)
          = 2 * 2 ^ (T₁.card - 1) * 2 ^ (T₂.card - 1) := hpow
        _ ≤ 2 * (restrictDomain D₁ (T₁ : Set A)).ncard *
              (restrictDomain D₂ (T₂ : Set B)).ncard := by
            have := Nat.mul_le_mul hab1 hab2
            linarith
        _ ≤ (restrictDomain (constructionS2Mid D₁ D₂) (S : Set (A ⊕ B))).ncard := hcard_union

end ConstructionS2Mid

/-! ### Fishburn's replacement scheme (`f(n + m - 1) ≥ f(n) * f(m)`, `main.tex:783`) -/

section FishburnReplacement

variable {A B : Type*}

/-- Fishburn's replacement of a single alternative `a₀ ∈ A` by a block `B`: on `{a : A // a ≠ a₀}
⊕ B`, all elements of `B` occupy the exact slot of `a₀` inside `u : Ranking A` and are ordered
internally by `v : Ranking B` (`FISHBURN1996209`, cited in `main.tex:783`). -/
def replaceRanking (a₀ : A) (u : Ranking A) (v : Ranking B) :
    Ranking ({a : A // a ≠ a₀} ⊕ B) where
  Prefers x y := match x, y with
    | Sum.inl a₁, Sum.inl a₂ => u.Prefers a₁.1 a₂.1
    | Sum.inr b₁, Sum.inr b₂ => v.Prefers b₁ b₂
    | Sum.inl a, Sum.inr _ => u.Prefers a.1 a₀
    | Sum.inr _, Sum.inl a => u.Prefers a₀ a.1
  irrefl x := by cases x with | inl a => exact u.irrefl a.1 | inr b => exact v.irrefl b
  trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact u.trans _ _ _ hxy hyz
    · exact u.trans _ _ _ hxy hyz
    · exact u.trans _ _ _ hxy hyz
    · exact hxy
    · exact u.trans _ _ _ hxy hyz
    · exact (u.irrefl _ (u.trans _ _ _ hxy hyz)).elim
    · exact hyz
    · exact v.trans _ _ _ hxy hyz
  total x y hxy := by
    cases x with
    | inl a₁ =>
      cases y with
      | inl a₂ =>
        exact u.total a₁.1 a₂.1 (fun h ↦ hxy (congrArg Sum.inl (Subtype.ext h)))
      | inr _ => exact u.total a₁.1 a₀ a₁.2
    | inr b₁ =>
      cases y with
      | inl a₂ => exact u.total a₀ a₂.1 a₂.2.symm
      | inr b₂ => exact v.total b₁ b₂ (fun h ↦ hxy (congrArg Sum.inr h))

/-- The Fishburn replacement domain `{replaceRanking a₀ u v | u ∈ D₁, v ∈ D₂}`. -/
def replaceDomain (a₀ : A) (D₁ : Set (Ranking A)) (D₂ : Set (Ranking B)) :
    Set (Ranking ({a : A // a ≠ a₀} ⊕ B)) :=
  (fun p : Ranking A × Ranking B ↦ replaceRanking a₀ p.1 p.2) '' (D₁ ×ˢ D₂)

theorem replaceRanking_injective [Nonempty B] (a₀ : A) :
    Function.Injective (fun p : Ranking A × Ranking B ↦ replaceRanking a₀ p.1 p.2) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hu : u₁ = u₂ := by
    ext x y
    by_cases hx : x = a₀
    · by_cases hy : y = a₀
      · subst x; subst y; exact iff_of_false (u₁.irrefl _) (u₂.irrefl _)
      · subst x
        have := congrArg (fun r : Ranking ({a : A // a ≠ a₀} ⊕ B) ↦
          r.Prefers (Sum.inr b₀) (Sum.inl ⟨y, hy⟩)) h
        simpa [replaceRanking] using this
    · by_cases hy : y = a₀
      · subst y
        have := congrArg (fun r : Ranking ({a : A // a ≠ a₀} ⊕ B) ↦
          r.Prefers (Sum.inl ⟨x, hx⟩) (Sum.inr b₀)) h
        simpa [replaceRanking] using this
      · have := congrArg (fun r : Ranking ({a : A // a ≠ a₀} ⊕ B) ↦
          r.Prefers (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)) h
        simpa [replaceRanking] using this
  have hv : v₁ = v₂ := by
    ext b₁ b₂
    have := congrArg (fun r : Ranking ({a : A // a ≠ a₀} ⊕ B) ↦
      r.Prefers (Sum.inr b₁) (Sum.inr b₂)) h
    simpa [replaceRanking] using this
  exact Prod.ext hu hv

theorem replaceRanking_reverse (a₀ : A) (u : Ranking A) (v : Ranking B) :
    (replaceRanking a₀ u v).reverse = replaceRanking a₀ u.reverse v.reverse := by
  ext x y
  cases x <;> cases y <;> simp [Ranking.reverse_prefers, replaceRanking]

theorem isCondorcetDomain_replaceDomain (a₀ : A) {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)}
    (hD₁ : IsCondorcetDomain D₁) (hD₂ : IsCondorcetDomain D₂) :
    IsCondorcetDomain (replaceDomain a₀ D₁ D₂) := by
  rw [isCondorcetDomain_iff_forall_triple_never] at hD₁ hD₂ ⊢
  intro x y z hxy hyz hxz
  rw [hasNeverConditionOn_iff]
  cases x with
  | inl a₁ =>
    cases y with
    | inl a₂ =>
      cases z with
      | inl a₃ =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₁ a₁.1 a₂.1 a₃.1
          (fun h ↦ hxy (congrArg Sum.inl (Subtype.ext h)))
          (fun h ↦ hyz (congrArg Sum.inl (Subtype.ext h)))
          (fun h ↦ hxz (congrArg Sum.inl (Subtype.ext h))))
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
      | inr b =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₁ a₁.1 a₂.1 a₀
          (fun h ↦ hxy (congrArg Sum.inl (Subtype.ext h))) a₂.2 a₁.2)
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
    | inr b₁ =>
      cases z with
      | inl a₂ =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₁ a₁.1 a₀ a₂.1 a₁.2 a₂.2.symm
          (fun h ↦ hxz (congrArg Sum.inl (Subtype.ext h))))
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
      | inr b₂ =>
        refine ⟨.mid, Or.inl (satisfiesNeverOn_iff.2 ?_)⟩
        rintro _ ⟨⟨u, v⟩, -, rfl⟩ hmid
        rw [hasTriplePos_mid_iff] at hmid
        rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact u.irrefl _ (u.trans _ _ _ h1 h2)
  | inr b₁ =>
    cases y with
    | inl a₁ =>
      cases z with
      | inl a₂ =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₁ a₀ a₁.1 a₂.1 a₁.2.symm
          (fun h ↦ hyz (congrArg Sum.inl (Subtype.ext h))) a₂.2.symm)
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ hpos
          exact h u hu ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := u)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
      | inr b₂ =>
        refine ⟨.mid, Or.inr (Or.inl (satisfiesNeverOn_iff.2 ?_))⟩
        rintro _ ⟨⟨u, v⟩, -, rfl⟩ hmid
        rw [hasTriplePos_mid_iff] at hmid
        rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact u.irrefl _ (u.trans _ _ _ h1 h2)
    | inr b₂ =>
      cases z with
      | inl a =>
        refine ⟨.mid, Or.inr (Or.inr (satisfiesNeverOn_iff.2 ?_))⟩
        rintro _ ⟨⟨u, v⟩, -, rfl⟩ hmid
        rw [hasTriplePos_mid_iff] at hmid
        rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact u.irrefl _ (u.trans _ _ _ h1 h2)
      | inr b₃ =>
        obtain ⟨p, hp⟩ := hasNeverConditionOn_iff.1 (hD₂ b₁ b₂ b₃
          (fun h ↦ hxy (congrArg Sum.inr h))
          (fun h ↦ hyz (congrArg Sum.inr h))
          (fun h ↦ hxz (congrArg Sum.inr h)))
        refine ⟨p, ?_⟩
        rcases hp with h | h | h
        · left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩ hpos
          exact h v hv ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := v)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; left; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩ hpos
          exact h v hv ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := v)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)
        · right; right; rw [satisfiesNeverOn_iff] at h ⊢; rintro _ ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩ hpos
          exact h v hv ((hasTriplePos_iff_of_prefers_iff (r₁ := replaceRanking a₀ u v) (r₂ := v)
            p Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hpos)

/-- **Fishburn's replacement inequality** (`FISHBURN1996209`, cited in `main.tex:783`):
`f(n) * f(m) ≤ f(n + m - 1)` for all `1 ≤ n, 1 ≤ m`. -/
theorem fishburn_replacement_maxCDSize {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    maxCDSize n * maxCDSize m ≤ maxCDSize (n + m - 1) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let a₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨D₁, hD₁, hc₁⟩ := exists_attains_maxCDSize n
  obtain ⟨D₂, hD₂, hc₂⟩ := exists_attains_maxCDSize m
  have hcard_ty : Fintype.card ({a : Fin n // a ≠ a₀} ⊕ Fin m) = n + m - 1 := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique]
    omega
  let e : ({a : Fin n // a ≠ a₀} ⊕ Fin m) ≃ Fin (n + m - 1) := Fintype.equivFinOfCardEq hcard_ty
  let Drep := replaceDomain a₀ D₁ D₂
  let D : Set (Ranking (Fin (n + m - 1))) :=
    (fun r : Ranking ({a : Fin n // a ≠ a₀} ⊕ Fin m) ↦ r.relabel e) '' Drep
  have hD : IsCondorcetDomain D := (isCondorcetDomain_replaceDomain a₀ hD₁ hD₂).relabel e
  have hrelabel_inj : Function.Injective
      (fun r : Ranking ({a : Fin n // a ≠ a₀} ⊕ Fin m) ↦ r.relabel e) := by
    intro r₁ r₂ h
    ext x y
    have := congrArg (fun s : Ranking (Fin (n + m - 1)) ↦ s.Prefers (e x) (e y)) h
    simpa [Ranking.relabel_prefers] using this
  have : Finite (Ranking (Fin n)) := finite_ranking
  have : Finite (Ranking (Fin m)) := finite_ranking
  have : Finite (Ranking ({a : Fin n // a ≠ a₀} ⊕ Fin m)) := finite_ranking
  rw [← hc₁, ← hc₂]
  calc D₁.ncard * D₂.ncard
      = (D₁ ×ˢ D₂).ncard := Set.ncard_prod.symm
    _ = Drep.ncard := (Set.ncard_image_of_injective _ (replaceRanking_injective a₀)).symm
    _ = D.ncard := (Set.ncard_image_of_injective Drep hrelabel_inj).symm
    _ ≤ maxCDSize (n + m - 1) := ncard_le_maxCDSize hD

end FishburnReplacement

end Papers.arxiv_2601_07336
