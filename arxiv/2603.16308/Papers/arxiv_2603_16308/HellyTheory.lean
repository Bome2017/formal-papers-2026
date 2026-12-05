module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16308.Language

import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.List.Sublists

/-!
# Helly's Theorem, Helly Sentences `Φ_n`, and Non-Equivalence of Dimensions

Formalizes Section 4 ("Beyond two dimensions", `main.tex:237-293`) of Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`):

* `helly_theorem_euclid`: Helly's theorem in `ℝⁿ` (`main.tex:241-246`), instantiated directly
  from Mathlib's `Convex.helly_theorem_set`.
* `hellySentence` / `hellyTheory`: Explicit syntactic `L_{conv, ≤}`-sentences `Φ_n` expressing
  Helly's theorem in dimension `n` (`main.tex:266-280`).
* `models_hellyTheory`: Theorem (`main.tex:273-277`) showing `Mⁿ ⊨ Φ_n`.
* `completeTheory_ne_succ` / `not_elementarilyEquivalent_succ` / `completeTheory_ne_of_ne`:
  Theorem (`main.tex:284-288`) showing `Th(Mⁿ) ≠ Th(Mⁿ⁺¹)` for all `n : ℕ` (and in fact
  `Th(Mᵐ) ≠ Th(Mⁿ)` for all `m ≠ n`).
-/

public section

namespace Papers.arxiv_2603_16308

open FirstOrder FirstOrder.Language Set

/-- Helly's theorem in `ℝⁿ` (`main.tex:241-246`): if `A` is a finite collection of at least
`n + 1` convex subsets of `ℝⁿ` such that every `(n + 1)`-element subcollection has nonempty
intersection, then `⋂₀ A` is nonempty. -/
theorem helly_theorem_euclid {n : ℕ} (A : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (hcard : n + 1 ≤ A.card) (hconv : ∀ S ∈ A, Convex ℝ S)
    (hinter : ∀ B ⊆ A, B.card = n + 1 →
      (⋂₀ (B : Set (Set (EuclideanSpace ℝ (Fin n))))).Nonempty) :
    (⋂₀ (A : Set (Set (EuclideanSpace ℝ (Fin n))))).Nonempty := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine Convex.helly_theorem_set (𝕜 := ℝ) (by rw [hrank]; exact hcard) hconv ?_
  intro B hBA hBcard
  rw [hrank] at hBcard
  exact hinter B hBA hBcard

/-- Finite conjunction of a list of bounded formulas in `spatialLang`. -/
def listAnd {α : Type*} {k : ℕ} :
    List (spatialLang.BoundedFormula α k) → spatialLang.BoundedFormula α k
  | [] => ⊤
  | φ :: rest => φ ⊓ listAnd rest

theorem realize_listAnd {n k : ℕ} {α : Type*} (l : List (spatialLang.BoundedFormula α k))
    (v : α → ROQ n) (xs : Fin k → ROQ n) :
    (listAnd l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listAnd]
  | cons φ rest ih =>
    simp [listAnd, ih]

/-- Syntactic bounded formula over `N` bound variables asserting `∏_{i ∈ l} x_i ≠ 0`, encoded as
`∃ w, (∃ u, ¬(w ≤ u)) ∧ ⋀_{i ∈ l} (w ≤ x_i)`. -/
def nonEmptyListInterFormula {N : ℕ} (l : List (Fin N)) :
    spatialLang.BoundedFormula Empty N :=
  BoundedFormula.ex
    ((BoundedFormula.ex
        (leFormula (&⟨N, Nat.lt_succ_of_lt (Nat.lt_succ_self N)⟩)
          (&⟨N + 1, Nat.lt_succ_self (N + 1)⟩)).not) ⊓
      listAnd (l.map fun i => leFormula (&⟨N, Nat.lt_succ_self N⟩) (&i.castSucc)))

/-- Semantics of `nonEmptyListInterFormula l` in `ROQ m`: holds iff the finite intersection of the
indexed regions is nonempty. -/
theorem realize_nonEmptyListInterFormula {m N : ℕ} (v : Empty → ROQ m)
    (l : List (Fin N)) (xs : Fin N → ROQ m) :
    (nonEmptyListInterFormula l).Realize v xs ↔
      (⋂ i ∈ l, (xs i : Set (EuclideanSpace ℝ (Fin m)))).Nonempty := by
  simp only [nonEmptyListInterFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_leFormula, realize_listAnd, List.mem_map]
  have hstep : ∀ w : ROQ m,
      ((∃ u : ROQ m,
          ¬ ((&⟨N, Nat.lt_succ_of_lt (Nat.lt_succ_self N)⟩ :
                spatialLang.Term (Empty ⊕ Fin (N + 2))).realize
              (Sum.elim v (Fin.snoc (Fin.snoc xs w) u)) ≤
            (&⟨N + 1, Nat.lt_succ_self (N + 1)⟩ :
                spatialLang.Term (Empty ⊕ Fin (N + 2))).realize
              (Sum.elim v (Fin.snoc (Fin.snoc xs w) u)))) ∧
        ∀ φ, (∃ i ∈ l, leFormula (&⟨N, Nat.lt_succ_self N⟩) (&i.castSucc) = φ) →
          φ.Realize v (Fin.snoc xs w)) ↔
      (w ≠ ⊥ ∧ ∀ i ∈ l, w ≤ xs i) := by
    intro w
    have hv1 : ∀ u : ROQ m,
        ((&⟨N, Nat.lt_succ_of_lt (Nat.lt_succ_self N)⟩ :
            spatialLang.Term (Empty ⊕ Fin (N + 2))).realize
          (Sum.elim v (Fin.snoc (Fin.snoc xs w) u))) = w := by
      intro u; simp [Fin.snoc]
    have hv2 : ∀ u : ROQ m,
        ((&⟨N + 1, Nat.lt_succ_self (N + 1)⟩ :
            spatialLang.Term (Empty ⊕ Fin (N + 2))).realize
          (Sum.elim v (Fin.snoc (Fin.snoc xs w) u))) = u := by
      intro u; simp [Fin.snoc]
    simp_rw [hv1, hv2]
    constructor
    · rintro ⟨⟨u, hu⟩, hle⟩
      have hwnot : w ≠ ⊥ := by
        intro hbot; rw [hbot] at hu; exact hu bot_le
      refine ⟨hwnot, fun i hi => ?_⟩
      have hi' := hle _ ⟨i, hi, rfl⟩
      rw [realize_leFormula] at hi'
      simpa [Fin.snoc, i.isLt] using hi'
    · rintro ⟨hwnot, hle⟩
      refine ⟨⟨⊥, fun hwb => hwnot (le_bot_iff.mp hwb)⟩, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      rw [realize_leFormula]
      simpa [Fin.snoc, i.isLt] using hle i hi
  simp_rw [hstep]
  constructor
  · rintro ⟨w, hwnot, hle⟩
    obtain ⟨p, hp⟩ := (ROQ.ne_bot_iff_nonempty w).mp hwnot
    refine ⟨p, mem_iInter₂.mpr fun i hi => (hle i hi) hp⟩
  · intro hne
    let s : Finset (Fin N) := l.toFinset
    refine ⟨s.inf xs, ?_, ?_⟩
    · rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf]
      obtain ⟨p, hp⟩ := hne
      refine ⟨p, mem_iInter₂.mpr fun i hi => ?_⟩
      exact mem_iInter₂.mp hp i (List.mem_toFinset.mp hi)
    · intro i hi
      exact Finset.inf_le (List.mem_toFinset.mpr hi)

/-- The open body of the Helly sentence for dimension `d` and `N` convex sets (`main.tex:266`). -/
def hellyBodyFormula (d N : ℕ) : spatialLang.BoundedFormula Empty N :=
  (listAnd ((List.sublistsLen (d + 1) (List.finRange N)).map nonEmptyListInterFormula) ⊓
    listAnd ((List.finRange N).map fun i => convFormula (&i))).imp
    (nonEmptyListInterFormula (List.finRange N))

/-- The Helly sentence `ϕ_N ∈ Φ_d` (`main.tex:266, 280`). -/
def hellySentence (d N : ℕ) : spatialLang.Sentence :=
  (hellyBodyFormula d N).alls

/-- The set `Φ_d` of Helly sentences expressing Helly's theorem in dimension `d`
(`main.tex:273-280`). -/
def hellyTheory (d : ℕ) : spatialLang.Theory :=
  {φ | ∃ N : ℕ, d + 1 ≤ N ∧ φ = hellySentence d N}

/-- Semantics of `hellySentence d N` in any `m`-dimensional rational polygonal model `Mᵐ`. -/
theorem models_hellySentence_iff {m d N : ℕ} :
    ROQ m ⊨ hellySentence d N ↔
      ∀ x : Fin N → ROQ m,
        (∀ I : Finset (Fin N), I.card = d + 1 →
          (⋂ i ∈ I, (x i : Set (EuclideanSpace ℝ (Fin m)))).Nonempty) →
        (∀ j : Fin N, Convex ℝ (x j : Set (EuclideanSpace ℝ (Fin m)))) →
        (⋂ j : Fin N, (x j : Set (EuclideanSpace ℝ (Fin m)))).Nonempty := by
  rw [hellySentence, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [hellyBodyFormula, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_listAnd, List.mem_map, realize_nonEmptyListInterFormula]
  constructor
  · intro h x hsub hconv
    have h1 : ∀ φ, (∃ l ∈ List.sublistsLen (d + 1) (List.finRange N),
        nonEmptyListInterFormula l = φ) →
        φ.Realize (@default (Empty → ROQ m) Unique.instInhabited) x := by
      rintro _ ⟨l, hl, rfl⟩
      rw [realize_nonEmptyListInterFormula]
      rw [List.mem_sublistsLen] at hl
      have hnodup : l.Nodup := hl.1.nodup (List.nodup_finRange N)
      have hcard : l.toFinset.card = d + 1 := by
        rw [List.toFinset_card_of_nodup hnodup, hl.2]
      obtain ⟨p, hp⟩ := hsub l.toFinset hcard
      exact ⟨p, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hp i (List.mem_toFinset.mpr hi)⟩
    have h2 : ∀ φ, (∃ i ∈ List.finRange N, convFormula (&i) = φ) →
        φ.Realize (@default (Empty → ROQ m) Unique.instInhabited) x := by
      rintro _ ⟨i, _, rfl⟩
      rw [realize_convFormula]
      simpa using hconv i
    obtain ⟨p, hp⟩ := h x ⟨h1, h2⟩
    exact ⟨p, mem_iInter.mpr fun j => mem_iInter₂.mp hp j (List.mem_finRange j)⟩
  · intro h x ⟨h1, h2⟩
    have hsub : ∀ I : Finset (Fin N), I.card = d + 1 →
        (⋂ i ∈ I, (x i : Set (EuclideanSpace ℝ (Fin m)))).Nonempty := by
      intro I hIcard
      let l : List (Fin N) := (List.finRange N).filter (· ∈ I)
      have hl_sub : l.Sublist (List.finRange N) := List.filter_sublist
      have hl_nodup : l.Nodup := hl_sub.nodup (List.nodup_finRange N)
      have hl_toFinset : l.toFinset = I := by
        ext i
        simp [l]
      have hl_len : l.length = d + 1 := by
        rw [← List.toFinset_card_of_nodup hl_nodup, hl_toFinset, hIcard]
      have hl_mem : l ∈ List.sublistsLen (d + 1) (List.finRange N) :=
        List.mem_sublistsLen.mpr ⟨hl_sub, hl_len⟩
      have hreal := h1 _ ⟨l, hl_mem, rfl⟩
      rw [realize_nonEmptyListInterFormula] at hreal
      obtain ⟨p, hp⟩ := hreal
      refine ⟨p, mem_iInter₂.mpr fun i hi => ?_⟩
      exact mem_iInter₂.mp hp i (by simp [l, hi])
    have hconv : ∀ j : Fin N, Convex ℝ (x j : Set (EuclideanSpace ℝ (Fin m))) := by
      intro j
      have hreal := h2 _ ⟨j, List.mem_finRange j, rfl⟩
      rw [realize_convFormula] at hreal
      simpa using hreal
    obtain ⟨p, hp⟩ := h x hsub hconv
    exact ⟨p, mem_iInter₂.mpr fun i _ => mem_iInter.mp hp i⟩

/-- Theorem (`main.tex:273-277`): The `d`-dimensional rational model `Mᵈ` satisfies every sentence
in the Helly theory `Φ_d`. -/
theorem models_hellyTheory (d : ℕ) : ROQ d ⊨ hellyTheory d := by
  rw [Theory.model_iff]
  rintro φ ⟨N, hN, rfl⟩
  rw [models_hellySentence_iff]
  intro x hsub hconv
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcard :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [hrank, Finset.card_univ, Fintype.card_fin]
    exact hN
  have hhelly := Convex.helly_theorem (𝕜 := ℝ) (s := (Finset.univ : Finset (Fin N)))
    (F := fun i => (x i : Set (EuclideanSpace ℝ (Fin d)))) hcard
    (fun i _ => hconv i) (fun I _ hIcard => hsub I (hrank ▸ hIcard))
  obtain ⟨p, hp⟩ := hhelly
  exact ⟨p, mem_iInter.mpr fun j => mem_iInter₂.mp hp j (Finset.mem_univ j)⟩

/-- Whenever `d < m`, the Helly sentence `ϕ_{d+2} ∈ Φ_d` fails in `Mᵐ`, witnessed by `d + 2`
rational open half-spaces bounding an open orthant together with `{∑_{k ≤ d} x_k < 0}`. -/
theorem not_models_hellySentence_of_lt {d m : ℕ} (hdm : d < m) :
    ¬ (ROQ m ⊨ hellySentence d (d + 2)) := by
  rw [models_hellySentence_iff]
  push Not
  let aPos : Fin (d + 1) → (Fin m → ℚ) := fun i k => if k.1 = i.1 then 1 else 0
  have haPos : ∀ i : Fin (d + 1), aPos i ≠ 0 := by
    intro i h0
    have := congrFun h0 ⟨i.1, lt_of_lt_of_le i.isLt hdm⟩
    simp [aPos] at this
  let aNeg : Fin m → ℚ := fun k => if k.1 < d + 1 then -1 else 0
  have haNeg : aNeg ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, Nat.zero_lt_of_lt hdm⟩
    simp [aNeg] at this
  let x : Fin (d + 2) → ROQ m := fun j =>
    if hj : j.1 < d + 1 then
      ROQ.rationalHalfSpace (aPos ⟨j.1, hj⟩) (haPos ⟨j.1, hj⟩) 0
    else
      ROQ.rationalHalfSpace aNeg haNeg 0
  refine ⟨x, ?_, ?_, ?_⟩
  · intro I hIcard
    have hlt : I.card < Fintype.card (Fin (d + 2)) := by
      rw [hIcard, Fintype.card_fin]
      omega
    have hne_univ : I ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    have hex : ∃ j : Fin (d + 2), j ∉ I := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j₀, hj₀⟩ := hex
    by_cases hj₀_lt : j₀.1 < d + 1
    · let p : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun k : Fin m => if k.1 = j₀.1 then -((d : ℝ) + 1) else 1)
      refine ⟨p, mem_iInter₂.mpr fun j hj => ?_⟩
      have hne_j : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
      by_cases hj_lt : j.1 < d + 1
      · simp only [x, hj_lt, ↓reduceDIte, ROQ.coe_rationalHalfSpace,
          mem_rationalHalfSpaceSet_iff, Rat.cast_zero]
        have hdot : ratDot (aPos ⟨j.1, hj_lt⟩) p = p ⟨j.1, lt_of_lt_of_le hj_lt hdm⟩ := by
          rw [ratDot_eq_sum]
          have hterm : ∀ k : Fin m, (aPos ⟨j.1, hj_lt⟩ k : ℝ) * p k =
              if k = ⟨j.1, lt_of_lt_of_le hj_lt hdm⟩ then p k else 0 := by
            intro k
            by_cases hk : k = ⟨j.1, lt_of_lt_of_le hj_lt hdm⟩
            · subst hk; simp [aPos]
            · have hk' : k.1 ≠ j.1 := fun h => hk (Fin.ext h)
              simp [aPos, hk, hk']
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hdot]
        have hne_val : j.1 ≠ j₀.1 := fun h => hne_j (Fin.ext h)
        simp [p, hne_val]
      · simp only [x, hj_lt, ↓reduceDIte, ROQ.coe_rationalHalfSpace,
          mem_rationalHalfSpaceSet_iff, Rat.cast_zero]
        have hdot :
            ratDot aNeg p = - (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < d + 1), p k) := by
          rw [ratDot_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.1 < d + 1
          · simp [aNeg, show k.1 ≤ d by omega]
          · simp [aNeg, show ¬ k.1 ≤ d by omega]
        rw [hdot]
        let k₀ : Fin m := ⟨j₀.1, lt_of_lt_of_le hj₀_lt hdm⟩
        let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.1 < d + 1)
        have hk₀S : k₀ ∈ S := by simp [S, k₀]; omega
        have hScard : S.card = d + 1 := by
          have heq : S = (Finset.univ : Finset (Fin (d + 1))).map
              ⟨fun i => ⟨i.1, lt_of_lt_of_le i.isLt hdm⟩,
                fun a b h => Fin.ext (by simpa using h)⟩ := by
            ext k
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hk; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
            · rintro ⟨i, rfl⟩; exact i.isLt
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hsum : ∑ k ∈ S, p k = -1 := by
          rw [← Finset.add_sum_erase S p hk₀S]
          have hp0 : p k₀ = -((d : ℝ) + 1) := by simp [p, k₀]
          have hrest : ∑ k ∈ S.erase k₀, p k = (d : ℝ) := by
            have hconst : ∀ k ∈ S.erase k₀, p k = 1 := by
              intro k hk
              have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
              have hne' : k.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
              simp [p, hne']
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hk₀S,
              hScard, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          rw [hp0, hrest]
          ring
        rw [hsum]
        norm_num
    · let p : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))
      refine ⟨p, mem_iInter₂.mpr fun j hj => ?_⟩
      have hne_j : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
      have hj_lt : j.1 < d + 1 := by
        have h1 : j.1 < d + 2 := j.isLt
        have h2 : j₀.1 = d + 1 := by omega
        have h3 : j.1 ≠ j₀.1 := fun h => hne_j (Fin.ext h)
        omega
      simp only [x, hj_lt, ↓reduceDIte, ROQ.coe_rationalHalfSpace,
        mem_rationalHalfSpaceSet_iff, Rat.cast_zero]
      rw [ratDot_eq_sum]
      have hterm : ∀ k : Fin m, (aPos ⟨j.1, hj_lt⟩ k : ℝ) * p k =
          if k = ⟨j.1, lt_of_lt_of_le hj_lt hdm⟩ then (1 : ℝ) else 0 := by
        intro k
        by_cases hk : k = ⟨j.1, lt_of_lt_of_le hj_lt hdm⟩
        · subst hk; simp [aPos, p]
        · have hk' : k.1 ≠ j.1 := fun h => hk (Fin.ext h)
          simp [aPos, hk, hk']
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
  · intro j
    by_cases hj : j.1 < d + 1
    · simp only [x, hj, ↓reduceDIte, ROQ.coe_rationalHalfSpace]
      exact convex_rationalHalfSpaceSet _ _
    · simp only [x, hj, ↓reduceDIte, ROQ.coe_rationalHalfSpace]
      exact convex_rationalHalfSpaceSet _ _
  · ext p
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hp
    have hpos : ∀ k : Fin m, k.1 < d + 1 → 0 < p k := by
      intro k hk
      have hpk := hp ⟨k.1, Nat.lt_succ_of_lt hk⟩
      simp only [x, hk, ↓reduceDIte, ROQ.coe_rationalHalfSpace,
        mem_rationalHalfSpaceSet_iff, Rat.cast_zero] at hpk
      have hdot : ratDot (aPos ⟨k.1, hk⟩) p = p k := by
        rw [ratDot_eq_sum]
        have hterm : ∀ l : Fin m, (aPos ⟨k.1, hk⟩ l : ℝ) * p l =
            if l = k then p l else 0 := by
          intro l
          by_cases hl : l = k
          · subst hl; simp [aPos]
          · have hl' : l.1 ≠ k.1 := fun h => hl (Fin.ext h)
            simp [aPos, hl, hl']
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rwa [hdot] at hpk
    have hneg := hp ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
    have hnotlt : ¬ (d + 1 < d + 1) := lt_irrefl _
    simp only [x, hnotlt, ↓reduceDIte, ROQ.coe_rationalHalfSpace,
      mem_rationalHalfSpaceSet_iff, Rat.cast_zero] at hneg
    have hsum_nonneg : 0 ≤ ∑ k : Fin m, if k.1 < d + 1 then p k else 0 :=
      Finset.sum_nonneg fun k _ => by
        by_cases hk : k.1 < d + 1
        · simp [hk, (hpos k hk).le]
        · simp [hk]
    have hdot_neg : ratDot aNeg p = - ∑ k : Fin m, if k.1 < d + 1 then p k else 0 := by
      rw [ratDot_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.1 < d + 1
      · simp [aNeg, show k.1 ≤ d by omega]
      · simp [aNeg, show ¬ k.1 ≤ d by omega]
    rw [hdot_neg] at hneg
    linarith

/-- Theorem (`main.tex:284-288`): For every `n : ℕ`, the first-order theory of `Mⁿ` differs from
the first-order theory of `Mⁿ⁺¹`. -/
theorem completeTheory_ne_succ (n : ℕ) :
    spatialLang.completeTheory (ROQ n) ≠ spatialLang.completeTheory (ROQ (n + 1)) := by
  intro heq
  have hmem : hellySentence n (n + 2) ∈ spatialLang.completeTheory (ROQ n) := by
    rw [mem_completeTheory]
    have hmod := models_hellyTheory n
    rw [Theory.model_iff] at hmod
    exact hmod (hellySentence n (n + 2)) ⟨n + 2, Nat.le_succ (n + 1), rfl⟩
  rw [heq, mem_completeTheory] at hmem
  exact not_models_hellySentence_of_lt (Nat.lt_succ_self n) hmem

/-- Corollary (`main.tex:284-288`): `Mⁿ` and `Mⁿ⁺¹` are not elementarily equivalent for any `n`. -/
theorem not_elementarilyEquivalent_succ (n : ℕ) :
    ¬ (ROQ n ≅[spatialLang] ROQ (n + 1)) := fun h =>
  completeTheory_ne_succ n h.completeTheory_eq

/-- Generalization (`main.tex:284-288`): Distinct dimensions always have distinct theories. -/
theorem completeTheory_ne_of_ne {m n : ℕ} (h : m ≠ n) :
    spatialLang.completeTheory (ROQ m) ≠ spatialLang.completeTheory (ROQ n) := by
  intro heq
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hmem : hellySentence m (m + 2) ∈ spatialLang.completeTheory (ROQ m) := by
      rw [mem_completeTheory]
      have hmod := models_hellyTheory m
      rw [Theory.model_iff] at hmod
      exact hmod (hellySentence m (m + 2)) ⟨m + 2, Nat.le_succ (m + 1), rfl⟩
    rw [heq, mem_completeTheory] at hmem
    exact not_models_hellySentence_of_lt hlt hmem
  · have hmem : hellySentence n (n + 2) ∈ spatialLang.completeTheory (ROQ n) := by
      rw [mem_completeTheory]
      have hmod := models_hellyTheory n
      rw [Theory.model_iff] at hmod
      exact hmod (hellySentence n (n + 2)) ⟨n + 2, Nat.le_succ (n + 1), rfl⟩
    rw [← heq, mem_completeTheory] at hmem
    exact not_models_hellySentence_of_lt hgt hmem

end Papers.arxiv_2603_16308
