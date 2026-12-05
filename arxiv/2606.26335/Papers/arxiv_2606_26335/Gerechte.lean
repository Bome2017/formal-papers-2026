module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Linarith

/-!
# Counting, Equitable Sudoku Squares, Gerechte Frameworks, and Figure 1

Formalizes the Section 3 definitions and verified example from Bahmanian and Johnsen-Yu,
*Embedding Equitable Rectangles* (`arXiv:2606.26335`):

1. `equitableLatinSquareCount`: total number `L_ρ(n)` of equitable `n × n` `ρ`-Latin squares.
2. `IsEquitableRhoSudoku` and `isEquitableRhoSudoku_iff_isSudoku`: equitable `(a, b)`-Sudoku
   `ρ`-Latin squares and recovery of classical `IsSudoku`.
3. `GerechteFramework`, `IsEquitableRhoGerechteDesign`, `IsEquitablyRhoRealizable`, and the
   equivalence between `IsEquitableRhoSudoku` and `sudokuGerechteFramework`.
4. `figGerechteRho` and `figGerechteSquare` (Figure 1, `12 × 12` equitable
   `(3, 4)`-Sudoku `ρ`-Latin square), machine-checked against `IsEquitableRhoSudoku`.

## Source correspondence

Corresponds to Section 3 (`arXiv_Embedding_Equitable_Rectangles.tex:668-714`) and Figure 1
(`arXiv_Embedding_Equitable_Rectangles.tex:677-700`) of `arXiv:2606.26335`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

section Counting

/-- Total number `L_ρ(n)` of `n × n` equitable `ρ`-Latin squares on `Fin k`
(`arXiv_Embedding_Equitable_Rectangles.tex:668`). -/
noncomputable def equitableLatinSquareCount (n k : ℕ) (ρ : Fin k → ℕ) : ℕ :=
  (@Finset.filter (Fin n → Fin n → Fin k)
    (fun N ↦ IsEquitableRhoLatinSquare n ρ N) (Classical.decPred _) Finset.univ).card

theorem equitableLatinSquareCount_pos_iff (n k : ℕ) (ρ : Fin k → ℕ) :
    0 < equitableLatinSquareCount n k ρ ↔
      ∃ N : Fin n → Fin n → Fin k, IsEquitableRhoLatinSquare n ρ N := by
  classical
  simp only [equitableLatinSquareCount]
  convert Finset.card_pos (s := Finset.univ.filter fun N : Fin n → Fin n → Fin k ↦
    IsEquitableRhoLatinSquare n ρ N) using 1
  simp [Finset.Nonempty]

theorem equitableLatinSquareCount_eq_latinSquare_card {n : ℕ} (hn : 0 < n) :
    equitableLatinSquareCount n n (fun _ : Fin n ↦ n) =
      @Finset.card (Fin n → Fin n → Fin n)
        (@Finset.filter (Fin n → Fin n → Fin n)
          (fun N ↦ IsLatinSquare N) (Classical.decPred _) Finset.univ) := by
  classical
  simp only [equitableLatinSquareCount]
  refine congrArg Finset.card ?_
  ext N
  simpa using isEquitableRhoLatinSquare_iff_isLatinSquare hn N

end Counting

section SudokuAndGerechte

/-- Number of occurrences of symbol `ℓ` in block `(r₀, c₀)` of size `a × b` in an `n × n` array
`N` (`a * b = n`). -/
def sudokuBlockCount (a b n k : ℕ) (N : Fin n → Fin n → Fin k)
    (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    p.1.1 / a = r₀.1 ∧ p.2.1 / b = c₀.1 ∧ N p.1 p.2 = ℓ).card

lemma sudokuBlockCount_def (a b n k : ℕ) (N : Fin n → Fin n → Fin k)
    (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k) :
    sudokuBlockCount a b n k N r₀ c₀ ℓ =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
        p.1.1 / a = r₀.1 ∧ p.2.1 / b = c₀.1 ∧ N p.1 p.2 = ℓ).card := (rfl)

theorem sudokuBlockCount_eq_sum {a b n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = n)
    (N : Fin n → Fin n → Fin k) (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k) :
    sudokuBlockCount a b n k N r₀ c₀ ℓ =
      ∑ da : Fin a, ∑ db : Fin b,
        if N ⟨r₀.1 * a + da.1, by nlinarith [r₀.2, da.2, hab]⟩
            ⟨c₀.1 * b + db.1, by nlinarith [c₀.2, db.2, hab]⟩ = ℓ then 1 else 0 := by
  let f : Fin a × Fin b → Fin n × Fin n := fun q ↦
    (⟨r₀.1 * a + q.1.1, by nlinarith [r₀.2, q.1.2, hab]⟩,
     ⟨c₀.1 * b + q.2.1, by nlinarith [c₀.2, q.2.2, hab]⟩)
  have hbij : sudokuBlockCount a b n k N r₀ c₀ ℓ =
      ((Finset.univ : Finset (Fin a × Fin b)).filter fun q ↦ N (f q).1 (f q).2 = ℓ).card := by
    rw [sudokuBlockCount_def]
    refine Finset.card_bij (fun p _ ↦
      (⟨p.1.1 % a, Nat.mod_lt _ ha⟩, ⟨p.2.1 % b, Nat.mod_lt _ hb⟩)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : r₀.1 * a + p.1.1 % a = p.1.1 := by
        have := Nat.div_add_mod p.1.1 a
        rw [hp.2.1] at this
        nlinarith
      have h2 : c₀.1 * b + p.2.1 % b = p.2.1 := by
        have := Nat.div_add_mod p.2.1 b
        rw [hp.2.2.1] at this
        nlinarith
      have hp1 : (f (⟨p.1.1 % a, Nat.mod_lt _ ha⟩, ⟨p.2.1 % b, Nat.mod_lt _ hb⟩)).1 = p.1 :=
        Fin.ext h1
      have hp2 : (f (⟨p.1.1 % a, Nat.mod_lt _ ha⟩, ⟨p.2.1 % b, Nat.mod_lt _ hb⟩)).2 = p.2 :=
        Fin.ext h2
      rw [hp1, hp2]
      exact hp.2.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have hdiv1 : p₁.1.1 / a = p₂.1.1 / a := hp₁.2.1.trans hp₂.2.1.symm
      have hdiv2 : p₁.2.1 / b = p₂.2.1 / b := hp₁.2.2.1.trans hp₂.2.2.1.symm
      have hmod1 : p₁.1.1 % a = p₂.1.1 % a := congrArg (fun z ↦ z.1.1) heq
      have hmod2 : p₁.2.1 % b = p₂.2.1 % b := congrArg (fun z ↦ z.2.1) heq
      have h1 : p₁.1.1 = p₂.1.1 := by
        have := Nat.div_add_mod p₁.1.1 a
        have := Nat.div_add_mod p₂.1.1 a
        nlinarith
      have h2 : p₁.2.1 = p₂.2.1 := by
        have := Nat.div_add_mod p₁.2.1 b
        have := Nat.div_add_mod p₂.2.1 b
        nlinarith
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨f q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hq.2⟩, ?_⟩
      · dsimp [f]
        rw [Nat.mul_comm r₀.1 a, Nat.mul_add_div ha, Nat.div_eq_of_lt q.1.2, add_zero]
      · dsimp [f]
        rw [Nat.mul_comm c₀.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt q.2.2, add_zero]
      · ext <;> dsimp [f]
        · rw [Nat.mul_comm r₀.1 a, Nat.mul_add_mod, Nat.mod_eq_of_lt q.1.2]
        · rw [Nat.mul_comm c₀.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.2]
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]

/-- An `n × n` array `N` is an **equitable `(a, b)`-Sudoku `ρ`-Latin square**
(`arXiv_Embedding_Equitable_Rectangles.tex:673-675`) when `0 < a, b`, `a * b = n`, `N` is an
equitable `ρ`-Latin square, and each `a × b` subgrid contains `⌊ρ ℓ / n⌋` or `⌈ρ ℓ / n⌉`
copies of `ℓ`. -/
def IsEquitableRhoSudoku (a b n k : ℕ) (ρ : Fin k → ℕ)
    (N : Fin n → Fin n → Fin k) : Prop :=
  0 < a ∧ 0 < b ∧ a * b = n ∧ IsEquitableRhoLatinSquare n ρ N ∧
  ∀ (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k),
    FloorRing.ApproxEq (sudokuBlockCount a b n k N r₀ c₀ ℓ : ℚ) ((ρ ℓ : ℚ) / n)

lemma isEquitableRhoSudoku_def (a b n k : ℕ) (ρ : Fin k → ℕ) (N : Fin n → Fin n → Fin k) :
    IsEquitableRhoSudoku a b n k ρ N =
      (0 < a ∧ 0 < b ∧ a * b = n ∧ IsEquitableRhoLatinSquare n ρ N ∧
      ∀ (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k),
        FloorRing.ApproxEq (sudokuBlockCount a b n k N r₀ c₀ ℓ : ℚ) ((ρ ℓ : ℚ) / n)) := (rfl)

@[simp, grind =]
lemma isEquitableRhoSudoku_iff {a b n k : ℕ} {ρ : Fin k → ℕ} {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoSudoku a b n k ρ N ↔
      0 < a ∧ 0 < b ∧ a * b = n ∧ IsEquitableRhoLatinSquare n ρ N ∧
      ∀ (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k),
        FloorRing.ApproxEq (sudokuBlockCount a b n k N r₀ c₀ ℓ : ℚ) ((ρ ℓ : ℚ) / n) := Iff.rfl

theorem isEquitableRhoSudoku_iff_nat {a b n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = n)
    {ρ : Fin k → ℕ} {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoSudoku a b n k ρ N ↔
      IsEquitableRhoLatinSquare n ρ N ∧
      ∀ (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin k),
        ρ ℓ / n ≤ sudokuBlockCount a b n k N r₀ c₀ ℓ ∧
        sudokuBlockCount a b n k N r₀ c₀ ℓ ≤ (ρ ℓ + n - 1) / n := by
  have hn : 0 < n := by rw [← hab]; exact Nat.mul_pos ha hb
  rw [isEquitableRhoSudoku_iff]
  have hiff : ∀ (x m : ℕ), FloorRing.ApproxEq (x : ℚ) ((m : ℚ) / n) ↔
      ⌊(m : ℚ) / n⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈(m : ℚ) / n⌉ := fun x m ↦ by
    simpa using FloorRing.intCast_approxEq_iff (x : ℤ) ((m : ℚ) / n)
  simp_rw [hiff, floor_rat_div_eq_nat_div hn,
    ceil_rat_div_eq_nat_div hn, Int.ofNat_le]
  exact ⟨fun ⟨_, _, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ha, hb, hab, h1, h2⟩⟩

/-- A **Gerechte framework** of order `n` (`arXiv_Embedding_Equitable_Rectangles.tex:709`): a
partition of `Fin n × Fin n` into `n` regions of size `n`. -/
@[ext]
structure GerechteFramework (n : ℕ) where
  /-- The `n` regions partitioning `Fin n × Fin n`. -/
  regions : Fin n → Finset (Fin n × Fin n)
  /-- Each region contains `n` cells. -/
  card_eq : ∀ t : Fin n, (regions t).card = n
  /-- Distinct regions are disjoint. -/
  pairwise_disjoint : Pairwise fun t₁ t₂ ↦ Disjoint (regions t₁) (regions t₂)
  /-- The regions cover the entire `n × n` grid. -/
  biUnion_eq : Finset.univ.biUnion regions = Finset.univ

/-- Number of occurrences of symbol `ℓ` in region `t` of Gerechte framework `F`. -/
def GerechteFramework.regionCount {n k : ℕ} (F : GerechteFramework n)
    (N : Fin n → Fin n → Fin k) (t : Fin n) (ℓ : Fin k) : ℕ :=
  ((F.regions t).filter fun p ↦ N p.1 p.2 = ℓ).card

lemma GerechteFramework.regionCount_def {n k : ℕ} (F : GerechteFramework n)
    (N : Fin n → Fin n → Fin k) (t : Fin n) (ℓ : Fin k) :
    F.regionCount N t ℓ = ((F.regions t).filter fun p ↦ N p.1 p.2 = ℓ).card := (rfl)

/-- A pair `(F, N)` is an **equitable `ρ`-Gerechte design**
(`arXiv_Embedding_Equitable_Rectangles.tex:709`) when `N` is an equitable `ρ`-Latin square and
every region of `F` contains `⌊ρ ℓ / n⌋` or `⌈ρ ℓ / n⌉` copies of each symbol `ℓ`. -/
def IsEquitableRhoGerechteDesign {n k : ℕ} (F : GerechteFramework n) (ρ : Fin k → ℕ)
    (N : Fin n → Fin n → Fin k) : Prop :=
  IsEquitableRhoLatinSquare n ρ N ∧
  ∀ (t : Fin n) (ℓ : Fin k),
    FloorRing.ApproxEq (F.regionCount N t ℓ : ℚ) ((ρ ℓ : ℚ) / n)

lemma isEquitableRhoGerechteDesign_def {n k : ℕ} (F : GerechteFramework n) (ρ : Fin k → ℕ)
    (N : Fin n → Fin n → Fin k) :
    IsEquitableRhoGerechteDesign F ρ N =
      (IsEquitableRhoLatinSquare n ρ N ∧
      ∀ (t : Fin n) (ℓ : Fin k),
        FloorRing.ApproxEq (F.regionCount N t ℓ : ℚ) ((ρ ℓ : ℚ) / n)) := (rfl)

@[simp, grind =]
lemma isEquitableRhoGerechteDesign_iff {n k : ℕ} {F : GerechteFramework n} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoGerechteDesign F ρ N ↔
      IsEquitableRhoLatinSquare n ρ N ∧
      ∀ (t : Fin n) (ℓ : Fin k),
        FloorRing.ApproxEq (F.regionCount N t ℓ : ℚ) ((ρ ℓ : ℚ) / n) := Iff.rfl

/-- A Gerechte framework `F` is **equitably `ρ`-realizable** when there exists an equitable
`ρ`-Latin square `N` forming an equitable `ρ`-Gerechte design with `F`. -/
def IsEquitablyRhoRealizable {n k : ℕ} (F : GerechteFramework n) (ρ : Fin k → ℕ) : Prop :=
  ∃ N : Fin n → Fin n → Fin k, IsEquitableRhoGerechteDesign F ρ N

lemma isEquitablyRhoRealizable_def {n k : ℕ} (F : GerechteFramework n) (ρ : Fin k → ℕ) :
    IsEquitablyRhoRealizable F ρ =
      (∃ N : Fin n → Fin n → Fin k, IsEquitableRhoGerechteDesign F ρ N) := (rfl)

@[simp, grind =]
lemma isEquitablyRhoRealizable_iff {n k : ℕ} {F : GerechteFramework n} {ρ : Fin k → ℕ} :
    IsEquitablyRhoRealizable F ρ ↔
      ∃ N : Fin n → Fin n → Fin k, IsEquitableRhoGerechteDesign F ρ N := Iff.rfl

private def sudokuRegion {a b n : ℕ} (t : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1.1 / a = t.1 / a ∧ p.2.1 / b = t.1 % a

private lemma sudokuRegion_card {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = n)
    (t : Fin n) : (sudokuRegion (a := a) (b := b) t).card = n := by
  let r₀ := t.1 / a
  let c₀ := t.1 % a
  have hr₀ : r₀ < b := by
    have ht : t.1 < a * b := hab ▸ t.2
    exact (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm]; exact ht)
  have hc₀ : c₀ < a := Nat.mod_lt t.1 ha
  let f : Fin a × Fin b → Fin n × Fin n := fun q ↦
    (⟨r₀ * a + q.1.1, by nlinarith [q.1.2, hr₀, hab]⟩,
     ⟨c₀ * b + q.2.1, by nlinarith [q.2.2, hc₀, hab]⟩)
  have hbij : (sudokuRegion (a := a) (b := b) t).card =
      (Finset.univ : Finset (Fin a × Fin b)).card := by
    refine Finset.card_bij (fun p _ ↦
      (⟨p.1.1 % a, Nat.mod_lt _ ha⟩, ⟨p.2.1 % b, Nat.mod_lt _ hb⟩)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [sudokuRegion, Finset.mem_filter] at hp₁ hp₂
      have hdiv1 : p₁.1.1 / a = p₂.1.1 / a := hp₁.2.1.trans hp₂.2.1.symm
      have hdiv2 : p₁.2.1 / b = p₂.2.1 / b := hp₁.2.2.trans hp₂.2.2.symm
      have hmod1 : p₁.1.1 % a = p₂.1.1 % a := congrArg (fun z ↦ z.1.1) heq
      have hmod2 : p₁.2.1 % b = p₂.2.1 % b := congrArg (fun z ↦ z.2.1) heq
      have h1 : p₁.1.1 = p₂.1.1 := by
        have := Nat.div_add_mod p₁.1.1 a
        have := Nat.div_add_mod p₂.1.1 a
        nlinarith
      have h2 : p₁.2.1 = p₂.2.1 := by
        have := Nat.div_add_mod p₁.2.1 b
        have := Nat.div_add_mod p₂.2.1 b
        nlinarith
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro q _
      refine ⟨f q, ?_, ?_⟩
      · rw [sudokuRegion, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp [f, r₀]
          rw [Nat.mul_comm r₀ a, Nat.mul_add_div ha, Nat.div_eq_of_lt q.1.2, add_zero]
        · dsimp [f, c₀]
          rw [Nat.mul_comm c₀ b, Nat.mul_add_div hb, Nat.div_eq_of_lt q.2.2, add_zero]
      · ext <;> dsimp [f]
        · rw [Nat.mul_comm r₀ a, Nat.mul_add_mod, Nat.mod_eq_of_lt q.1.2]
        · rw [Nat.mul_comm c₀ b, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.2]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hab]

/-- The `n`-region Gerechte framework induced by `(a, b)`-Sudoku subgrids (`a * b = n`). -/
def sudokuGerechteFramework {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = n) :
    GerechteFramework n where
  regions := sudokuRegion (a := a) (b := b)
  card_eq := sudokuRegion_card ha hb hab
  pairwise_disjoint := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [sudokuRegion, Finset.mem_filter] at hp₁ hp₂
    have hdiv : t₁.1 / a = t₂.1 / a := hp₁.2.1.symm.trans hp₂.2.1
    have hmod : t₁.1 % a = t₂.1 % a := hp₁.2.2.symm.trans hp₂.2.2
    have ht : t₁.1 = t₂.1 := by
      rw [← Nat.div_add_mod t₁.1 a, ← Nat.div_add_mod t₂.1 a, hdiv, hmod]
    exact hne (Fin.ext ht)
  biUnion_eq := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sudokuRegion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _⟩; trivial
    · intro _
      have hr : p.1.1 / a < b :=
        (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm, hab]; exact p.1.2)
      have hc : p.2.1 / b < a :=
        (Nat.div_lt_iff_lt_mul hb).mpr (by rw [hab]; exact p.2.2)
      let tVal := (p.1.1 / a) * a + p.2.1 / b
      have htVal : tVal < n := by
        dsimp [tVal]
        nlinarith [hab]
      refine ⟨⟨tVal, htVal⟩, ?_, ?_⟩
      · dsimp [tVal]
        rw [Nat.mul_comm _ a, Nat.mul_add_div ha, Nat.div_eq_of_lt hc, add_zero]
      · dsimp [tVal]
        rw [Nat.mul_comm _ a, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem isEquitableRhoSudoku_iff_gerechteDesign {a b n k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = n) {ρ : Fin k → ℕ} {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoSudoku a b n k ρ N ↔
      IsEquitableRhoGerechteDesign (sudokuGerechteFramework ha hb hab) ρ N := by
  rw [isEquitableRhoSudoku_iff, isEquitableRhoGerechteDesign_iff]
  refine ⟨fun ⟨_, _, _, hsq, hblk⟩ ↦ ⟨hsq, fun t ℓ ↦ ?_⟩,
    fun ⟨hsq, hreg⟩ ↦ ⟨ha, hb, hab, hsq, fun r₀ c₀ ℓ ↦ ?_⟩⟩
  · have hr : t.1 / a < b :=
      (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm, hab]; exact t.2)
    have hc : t.1 % a < a := Nat.mod_lt t.1 ha
    simpa [GerechteFramework.regionCount_def, sudokuGerechteFramework, sudokuRegion,
      sudokuBlockCount_def, Finset.filter_filter, and_assoc] using
        hblk ⟨t.1 / a, hr⟩ ⟨t.1 % a, hc⟩ ℓ
  · let tVal := r₀.1 * a + c₀.1
    have htVal : tVal < n := by dsimp [tVal]; rw [← hab]; nlinarith [r₀.2, c₀.2]
    have hdiv : tVal / a = r₀.1 := by
      dsimp [tVal]
      rw [Nat.mul_comm r₀.1 a, Nat.mul_add_div ha, Nat.div_eq_of_lt c₀.2, add_zero]
    have hmod : tVal % a = c₀.1 := by
      dsimp [tVal]
      rw [Nat.mul_comm r₀.1 a, Nat.mul_add_mod, Nat.mod_eq_of_lt c₀.2]
    simpa [GerechteFramework.regionCount_def, sudokuGerechteFramework, sudokuRegion,
      sudokuBlockCount_def, Finset.filter_filter, and_assoc, hdiv, hmod] using hreg ⟨tVal, htVal⟩ ℓ

private lemma bijective_iff_filter_card_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) (f : α → β) :
    Function.Bijective f ↔ ∀ b : β, (Finset.univ.filter fun x ↦ f x = b).card = 1 := by
  constructor
  · intro hf b
    obtain ⟨x, hx⟩ := hf.surjective b
    rw [Finset.card_eq_one]
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hx⟩, fun y hy ↦ hf.injective ((Finset.mem_filter.mp hy).2.trans hx.symm)⟩⟩
  · intro h
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun b ↦ ?_, hcard⟩
    have hne : (Finset.univ.filter fun x ↦ f x = b).Nonempty :=
      Finset.card_pos.mp (by rw [h b]; exact Nat.one_pos)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Cell coordinates in an `(a * b) × (a * b)` grid for block `k : Fin (a * b)` and local
offset `(da, db) : Fin a × Fin b` within that `a × b` block. -/
def sudokuBlockCell (a b : ℕ) (k : Fin (a * b)) (p : Fin a × Fin b) :
    Fin (a * b) × Fin (a * b) :=
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le _) p.1.2
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) p.2.2
  have hr : k.1 / a < b := (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_comm a b ▸ k.2)
  have hc : k.1 % a < a := Nat.mod_lt k.1 ha
  (⟨(k.1 / a) * a + p.1.1, by nlinarith [hr, p.1.2]⟩,
   ⟨(k.1 % a) * b + p.2.1, by nlinarith [hc, p.2.2]⟩)

@[simp]
lemma sudokuBlockCell_fst_val (a b : ℕ) (k : Fin (a * b)) (p : Fin a × Fin b) :
    (sudokuBlockCell a b k p).1.1 = (k.1 / a) * a + p.1.1 := (rfl)

@[simp]
lemma sudokuBlockCell_snd_val (a b : ℕ) (k : Fin (a * b)) (p : Fin a × Fin b) :
    (sudokuBlockCell a b k p).2.1 = (k.1 % a) * b + p.2.1 := (rfl)

/-- Classical `(a, b)`-Sudoku square of order `a * b`: a Latin square of order `a * b` in which
each of the `a * b` subgrids of size `a × b` contains every symbol exactly once. -/
def IsSudoku (a b : ℕ) (N : Fin (a * b) → Fin (a * b) → Fin (a * b)) : Prop :=
  IsLatinSquare N ∧
    ∀ k : Fin (a * b),
      Function.Bijective
        (fun p : Fin a × Fin b ↦
          N (sudokuBlockCell a b k p).1 (sudokuBlockCell a b k p).2)

lemma isSudoku_def (a b : ℕ) (N : Fin (a * b) → Fin (a * b) → Fin (a * b)) :
    IsSudoku a b N =
      (IsLatinSquare N ∧
        ∀ k : Fin (a * b),
          Function.Bijective
            (fun p : Fin a × Fin b ↦
              N (sudokuBlockCell a b k p).1 (sudokuBlockCell a b k p).2)) := (rfl)

@[simp, grind =]
lemma isSudoku_iff {a b : ℕ} {N : Fin (a * b) → Fin (a * b) → Fin (a * b)} :
    IsSudoku a b N ↔
      IsLatinSquare N ∧
        ∀ k : Fin (a * b),
          Function.Bijective
            (fun p : Fin a × Fin b ↦
              N (sudokuBlockCell a b k p).1 (sudokuBlockCell a b k p).2) := Iff.rfl

/-- When `k = n = a * b` and `ρ = fun _ ↦ a * b`, `IsEquitableRhoSudoku` recovers
`IsSudoku` (`arXiv_Embedding_Equitable_Rectangles.tex:673, 709`). -/
theorem isEquitableRhoSudoku_iff_isSudoku {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (N : Fin (a * b) → Fin (a * b) → Fin (a * b)) :
    IsEquitableRhoSudoku a b (a * b) (a * b) (fun _ ↦ a * b) N ↔ IsSudoku a b N := by
  have hn : 0 < a * b := Nat.mul_pos ha hb
  rw [isEquitableRhoSudoku_iff_nat ha hb rfl, isEquitableRhoLatinSquare_iff_isLatinSquare hn N,
    isSudoku_iff]
  have hdiv : (a * b) / (a * b) = 1 := Nat.div_self hn
  have hceil : (a * b + a * b - 1) / (a * b) = 1 := by
    rw [show a * b + a * b - 1 = (a * b) * 1 + (a * b - 1) by omega, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (by omega)]
  simp_rw [hdiv, hceil]
  have hblk_iff :
      (∀ (r₀ : Fin b) (c₀ : Fin a) (ℓ : Fin (a * b)),
        1 ≤ sudokuBlockCount a b (a * b) (a * b) N r₀ c₀ ℓ ∧
          sudokuBlockCount a b (a * b) (a * b) N r₀ c₀ ℓ ≤ 1) ↔
        ∀ k : Fin (a * b),
          Function.Bijective
            (fun p : Fin a × Fin b ↦
              N (sudokuBlockCell a b k p).1 (sudokuBlockCell a b k p).2) := by
    have hcard : Fintype.card (Fin a × Fin b) = Fintype.card (Fin (a * b)) := by simp
    have hsum_cell : ∀ (k : Fin (a * b)) (r₀ : Fin b) (c₀ : Fin a)
        (hr₀ : r₀.1 = k.1 / a) (hc₀ : c₀.1 = k.1 % a) (ℓ : Fin (a * b)),
        sudokuBlockCount a b (a * b) (a * b) N r₀ c₀ ℓ =
          (Finset.univ.filter fun p : Fin a × Fin b ↦
            N (sudokuBlockCell a b k p).1 (sudokuBlockCell a b k p).2 = ℓ).card := by
      intro k r₀ c₀ hr₀ hc₀ ℓ
      rw [sudokuBlockCount_eq_sum ha hb rfl N r₀ c₀ ℓ, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun da _ ↦ Finset.sum_congr rfl fun db _ ↦ ?_
      have h1 : (⟨r₀.1 * a + da.1, by nlinarith [r₀.2, da.2]⟩ : Fin (a * b)) =
          (sudokuBlockCell a b k (da, db)).1 := Fin.ext (by simp [hr₀])
      have h2 : (⟨c₀.1 * b + db.1, by nlinarith [c₀.2, db.2]⟩ : Fin (a * b)) =
          (sudokuBlockCell a b k (da, db)).2 := Fin.ext (by simp [hc₀])
      rw [h1, h2]
    constructor
    · intro h k
      rw [bijective_iff_filter_card_eq_one hcard]
      intro ℓ
      have hr : k.1 / a < b := (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_comm a b ▸ k.2)
      have hc : k.1 % a < a := Nat.mod_lt k.1 ha
      have h1 := h ⟨k.1 / a, hr⟩ ⟨k.1 % a, hc⟩ ℓ
      rw [← hsum_cell k ⟨k.1 / a, hr⟩ ⟨k.1 % a, hc⟩ rfl rfl ℓ]
      omega
    · intro h r₀ c₀ ℓ
      let kVal := r₀.1 * a + c₀.1
      have hkVal : kVal < a * b := by dsimp [kVal]; nlinarith [r₀.2, c₀.2]
      have hr₀ : kVal / a = r₀.1 := by
        dsimp [kVal]; rw [Nat.mul_comm r₀.1 a, Nat.mul_add_div ha, Nat.div_eq_of_lt c₀.2, add_zero]
      have hc₀ : kVal % a = c₀.1 := by
        dsimp [kVal]; rw [Nat.mul_comm r₀.1 a, Nat.mul_add_mod, Nat.mod_eq_of_lt c₀.2]
      have hk := (bijective_iff_filter_card_eq_one hcard _).mp (h ⟨kVal, hkVal⟩) ℓ
      rw [← hsum_cell ⟨kVal, hkVal⟩ r₀ c₀ hr₀.symm hc₀.symm ℓ] at hk
      omega
  exact and_congr Iff.rfl hblk_iff

/-- When `k = n = a * b` and `ρ = fun _ ↦ a * b`, an equitable `ρ`-Gerechte design on
`sudokuGerechteFramework` is equivalent to `IsSudoku a b N`. -/
theorem isEquitableRhoGerechteDesign_sudoku_iff_isSudoku {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (N : Fin (a * b) → Fin (a * b) → Fin (a * b)) :
    IsEquitableRhoGerechteDesign (sudokuGerechteFramework ha hb (rfl : a * b = a * b))
        (fun _ ↦ a * b) N ↔
      IsSudoku a b N := by
  rw [← isEquitableRhoSudoku_iff_gerechteDesign ha hb rfl,
    isEquitableRhoSudoku_iff_isSudoku ha hb N]

end SudokuAndGerechte

section Figure1

/-- Symbol profile `ρ = (27, 14, 24, 9, 24, 12, 12, 12, 10)` from Figure 1
(`arXiv_Embedding_Equitable_Rectangles.tex:674`). -/
def figGerechteRho : Fin 9 → ℕ :=
  ![27, 14, 24, 9, 24, 12, 12, 12, 10]

lemma figGerechteRho_def :
    figGerechteRho = ![27, 14, 24, 9, 24, 12, 12, 12, 10] := (rfl)

/-- The `12 × 12` equitable `(3, 4)`-Sudoku `ρ`-Latin square from Figure 1
(`arXiv_Embedding_Equitable_Rectangles.tex:677-700`), with `0`-indexed symbols `0..8` corresponding
to `1..9`. -/
def figGerechteSquare : Fin 12 → Fin 12 → Fin 9 :=
  ![![0, 1, 2, 0, 3, 4, 5, 2, 4, 6, 7, 8],
    ![3, 4, 5, 2, 4, 6, 7, 8, 0, 1, 2, 0],
    ![4, 6, 7, 8, 0, 1, 2, 0, 3, 4, 5, 2],
    ![1, 2, 0, 0, 4, 5, 2, 3, 6, 7, 8, 4],
    ![4, 5, 2, 0, 6, 7, 1, 4, 1, 2, 0, 0],
    ![6, 7, 8, 4, 1, 2, 0, 0, 4, 5, 2, 0],
    ![2, 0, 0, 1, 5, 2, 3, 4, 7, 8, 4, 6],
    ![5, 2, 3, 4, 7, 8, 4, 6, 2, 0, 0, 1],
    ![7, 8, 4, 6, 2, 0, 0, 1, 5, 2, 3, 4],
    ![0, 0, 1, 2, 2, 3, 4, 5, 1, 4, 6, 7],
    ![2, 0, 4, 5, 8, 4, 6, 7, 0, 0, 1, 2],
    ![8, 4, 6, 7, 0, 0, 1, 2, 2, 3, 4, 5]]

lemma figGerechteSquare_def :
    figGerechteSquare =
      ![![0, 1, 2, 0, 3, 4, 5, 2, 4, 6, 7, 8],
        ![3, 4, 5, 2, 4, 6, 7, 8, 0, 1, 2, 0],
        ![4, 6, 7, 8, 0, 1, 2, 0, 3, 4, 5, 2],
        ![1, 2, 0, 0, 4, 5, 2, 3, 6, 7, 8, 4],
        ![4, 5, 2, 0, 6, 7, 1, 4, 1, 2, 0, 0],
        ![6, 7, 8, 4, 1, 2, 0, 0, 4, 5, 2, 0],
        ![2, 0, 0, 1, 5, 2, 3, 4, 7, 8, 4, 6],
        ![5, 2, 3, 4, 7, 8, 4, 6, 2, 0, 0, 1],
        ![7, 8, 4, 6, 2, 0, 0, 1, 5, 2, 3, 4],
        ![0, 0, 1, 2, 2, 3, 4, 5, 1, 4, 6, 7],
        ![2, 0, 4, 5, 8, 4, 6, 7, 0, 0, 1, 2],
        ![8, 4, 6, 7, 0, 0, 1, 2, 2, 3, 4, 5]] := (rfl)

theorem isEquitableProfile_figGerechteRho : IsEquitableProfile 12 9 figGerechteRho := by
  rw [isEquitableProfile_iff, figGerechteRho_def]
  decide

theorem isEquitableRhoSudoku_figGerechte :
    IsEquitableRhoSudoku 3 4 12 9 figGerechteRho figGerechteSquare := by
  rw [isEquitableRhoSudoku_iff_nat (a := 3) (b := 4) (n := 12) (by decide) (by decide) rfl,
    isEquitableRhoLatinSquare_iff_nat (n := 12) (by decide)]
  simp_rw [rowCount_eq_sum_ite, colCount_eq_sum_ite, totalCount_eq_sum_rowCount,
    rowCount_eq_sum_ite, sudokuBlockCount_eq_sum (a := 3) (b := 4) (n := 12) (by decide)
      (by decide) rfl, figGerechteRho_def, figGerechteSquare_def]
  decide

theorem isEquitablyRhoRealizable_figGerechte :
    IsEquitablyRhoRealizable
      (sudokuGerechteFramework (a := 3) (b := 4) (n := 12) (by decide) (by decide) rfl)
      figGerechteRho :=
  ⟨figGerechteSquare,
    (isEquitableRhoSudoku_iff_gerechteDesign (by decide) (by decide) rfl).mp
      isEquitableRhoSudoku_figGerechte⟩

end Figure1

end Papers.arxiv_2606_26335
