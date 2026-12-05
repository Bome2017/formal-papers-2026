module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.MostPerfect
import all Papers.arxiv_2609_26762.Defs
import all Papers.arxiv_2609_26762.Additional

/-!
# A Most-Perfect Variant of Dürer's Magic Square in Characteristic 17

Formalization of Subsection `subsec:durer` and Figure `fig:durer` of Manjul Bhargava, *The
existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect
magic squares, cubes, and hypercubes* (`arXiv:2609.26762v2`), proved under standard Lean axioms.
Formalization notes: None.

## Main results

* `durerMatrix`, `durerSquare`, `durerMatrix_isNormalMagicSquare`,
  `durerMatrix_centrallySymmetric`, `durerSquare_not_compact`, `durerSquare_not_pandiagonal`,
  `durerSquare_not_complete`: Albrecht Dürer's 1514 *Melencolia I* magic square is a normal
  associative (centrally symmetric) magic square with `15` and `14` adjacent in the bottom row,
  having many (8 of 16) `2 × 2` subsquares and (4 of 8) pandiagonals summing to `34`, but is
  neither compact, pandiagonal, complete, nor most-perfect.
* `khajurahoSquare_not_adj_fifteen_fourteen`, `not_adj_fifteen_fourteen_of_isOrder4MostPerfect`:
  by Theorem `thm:384orbit`, in *every* one of the `384` most-perfect `4 × 4` magic squares over
  `ℤ`, `15` and `14` are neither adjacent on the toroidal grid `C_4^2` nor adjacent on the
  folded tesseract `FQ_4`.
* `durerF17Matrix`, `durerF17NatMatrix`, `durerF17Square`, `durerF17Square_isMostPerfectWith`,
  `durerF17Square_in_exotic_orbit`, `durerF17Square_not_foldedAut_equiv`: the characteristic-17
  tribute square from Figure `fig:durer` is a most-perfect `4 × 4` magic square over `𝔽₁₇`
  lying in the exotic `W(B_4)`-orbit of `f17ExoticTesseract` (not equivalent to
  `f17StandardTesseract` or `khajurahoSquare` under `Aut(FQ_4)` or `Aut(Q_4)`), while satisfying
  all seven integer-level properties (Items 1–7) linking it to Dürer's square.
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators Papers.arxiv_2609_26762

private theorem sum_zmod4 {R : Type*} [AddCommMonoid R] (f : ZMod 4 → R) :
    ∑ t : ZMod 4, f t = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private def zmod4SqEquiv : (Fin 2 → ZMod 4) ≃ Fin 4 × Fin 4 where
  toFun p := (⟨(p 0).val, (p 0).val_lt⟩, ⟨(p 1).val, (p 1).val_lt⟩)
  invFun p := ![((p.1 : ℕ) : ZMod 4), ((p.2 : ℕ) : ZMod 4)]
  left_inv p := by funext k; fin_cases k <;> simp
  right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl

private theorem zmod4Sq_eta (p : Fin 2 → ZMod 4) : p = ![p 0, p 1] := by
  funext k; fin_cases k <;> rfl

private theorem zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨n, hn⟩; interval_cases n <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]

private theorem zmod4Sq_cases (p : Fin 2 → ZMod 4) :
    ∃ a b : ZMod 4, p = ![a, b] ∧
      (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) :=
  ⟨p 0, p 1, zmod4Sq_eta p, zmod4_eq_cases (p 0), zmod4_eq_cases (p 1)⟩

private theorem vec2_eq_iff {α : Type*} (a b c d : α) :
    (![a, b] : Fin 2 → α) = ![c, d] ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private theorem vec2_add_zmod4 (a b c d : ZMod 4) :
    (![a, b] : Fin 2 → ZMod 4) + ![c, d] = ![a + c, b + d] := by
  funext k; fin_cases k <;> rfl

private theorem zmod4_add_two_0 : (0 : ZMod 4) + 2 = 2 := rfl
private theorem zmod4_add_two_1 : (1 : ZMod 4) + 2 = 3 := rfl
private theorem zmod4_add_two_2 : (2 : ZMod 4) + 2 = 0 := rfl
private theorem zmod4_add_two_3 : (3 : ZMod 4) + 2 = 1 := rfl

/-! ### Part 1: Toroidal `2 × 2` subsquare sums and Dürer's 1514 Magic Square -/

/-- The sum of the four entries in the wraparound `2 × 2` subsquare of `M : (Fin 2 → ZMod 4) → R`
with top-left corner `p`. -/
def subsquare2x2Sum {R : Type*} [AddCommMonoid R] (M : (Fin 2 → ZMod 4) → R)
    (p : Fin 2 → ZMod 4) : R :=
  M p + M (p + ![1, 0]) + M (p + ![0, 1]) + M (p + ![1, 1])

theorem subsquare2x2Sum_def {R : Type*} [AddCommMonoid R] (M : (Fin 2 → ZMod 4) → R) :
    subsquare2x2Sum M = fun p ↦ M p + M (p + ![1, 0]) + M (p + ![0, 1]) + M (p + ![1, 1]) := by
  rfl

@[simp]
theorem subsquare2x2Sum_apply {R : Type*} [AddCommMonoid R] (M : (Fin 2 → ZMod 4) → R)
    (p : Fin 2 → ZMod 4) :
    subsquare2x2Sum M p = M p + M (p + ![1, 0]) + M (p + ![0, 1]) + M (p + ![1, 1]) := by
  rfl

/-- The sum of squares of the four entries in the wraparound `2 × 2` subsquare of
`M : (Fin 2 → ZMod 4) → ℕ` with top-left corner `p`. -/
def subsquare2x2SqSum (M : (Fin 2 → ZMod 4) → ℕ) (p : Fin 2 → ZMod 4) : ℕ :=
  M p ^ 2 + M (p + ![1, 0]) ^ 2 + M (p + ![0, 1]) ^ 2 + M (p + ![1, 1]) ^ 2

theorem subsquare2x2SqSum_def (M : (Fin 2 → ZMod 4) → ℕ) :
    subsquare2x2SqSum M =
      fun p ↦ M p ^ 2 + M (p + ![1, 0]) ^ 2 + M (p + ![0, 1]) ^ 2 + M (p + ![1, 1]) ^ 2 := by
  rfl

@[simp]
theorem subsquare2x2SqSum_apply (M : (Fin 2 → ZMod 4) → ℕ) (p : Fin 2 → ZMod 4) :
    subsquare2x2SqSum M p =
      M p ^ 2 + M (p + ![1, 0]) ^ 2 + M (p + ![0, 1]) ^ 2 + M (p + ![1, 1]) ^ 2 := by
  rfl

private theorem subsquare2x2Sum_vec {R : Type*} [AddCommMonoid R]
    (M : (Fin 2 → ZMod 4) → R) (a b : ZMod 4) :
    subsquare2x2Sum M ![a, b] =
      M ![a, b] + M ![a + 1, b] + M ![a, b + 1] + M ![a + 1, b + 1] := by
  simp only [subsquare2x2Sum_apply, vec2_add_zmod4, add_zero]

private theorem subsquare2x2SqSum_vec (M : (Fin 2 → ZMod 4) → ℕ) (a b : ZMod 4) :
    subsquare2x2SqSum M ![a, b] =
      M ![a, b] ^ 2 + M ![a + 1, b] ^ 2 + M ![a, b + 1] ^ 2 + M ![a + 1, b + 1] ^ 2 := by
  simp only [subsquare2x2SqSum_apply, vec2_add_zmod4, add_zero]

private theorem update_zero_add_one (p : Fin 2 → ZMod 4) :
    Function.update p 0 (p 0 + 1) = p + ![1, 0] := by
  funext k; fin_cases k <;> simp

private theorem update_one_add_one (p : Fin 2 → ZMod 4) :
    Function.update p 1 (p 1 + 1) = p + ![0, 1] := by
  funext k; fin_cases k <;> simp

private theorem update_zero_one_add_one (p : Fin 2 → ZMod 4) :
    Function.update (Function.update p 0 (p 0 + 1)) 1 (p 1 + 1) = p + ![1, 1] := by
  funext k; fin_cases k <;> simp

private theorem update_one_zero_add_one (p : Fin 2 → ZMod 4) :
    Function.update (Function.update p 1 (p 1 + 1)) 0 (p 0 + 1) = p + ![1, 1] := by
  funext k; fin_cases k <;> simp

/-- In dimension `m = 2`, `IsOrder4SubsquareWith M C` holds if and only if every wraparound
`2 × 2` subsquare sum `subsquare2x2Sum M p` equals `C`. -/
theorem isOrder4SubsquareWith_two_iff {R : Type*} [AddCommMonoid R]
    (M : (Fin 2 → ZMod 4) → R) (C : R) :
    IsOrder4SubsquareWith M C ↔ ∀ p : Fin 2 → ZMod 4, subsquare2x2Sum M p = C := by
  rw [isOrder4SubsquareWith_iff]
  constructor
  · intro h p
    have hp := h p 0 1 (by decide)
    rwa [update_zero_one_add_one, update_zero_add_one, update_one_add_one] at hp
  · intro h p k₁ k₂ hk
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) k₁ with rfl | rfl <;>
      rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) k₂ with rfl | rfl
    · exact absurd rfl hk
    · rw [update_zero_one_add_one, update_zero_add_one, update_one_add_one]; exact h p
    · rw [update_one_zero_add_one, update_one_add_one, update_zero_add_one]
      have hcomm : M p + M (p + ![0, 1]) + M (p + ![1, 0]) + M (p + ![1, 1]) =
          subsquare2x2Sum M p := by
        rw [subsquare2x2Sum_apply]; ac_rfl
      exact hcomm.trans (h p)
    · exact absurd rfl hk

/-- Albrecht Dürer's 1514 *Melencolia I* magic square as a `Matrix (Fin 4) (Fin 4) ℕ`. -/
def durerMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  !![16, 3, 2, 13;
     5, 10, 11, 8;
     9, 6, 7, 12;
     4, 15, 14, 1]

theorem durerMatrix_def :
    durerMatrix =
      !![16, 3, 2, 13;
         5, 10, 11, 8;
         9, 6, 7, 12;
         4, 15, 14, 1] := by
  rfl

/-- Dürer's 1514 magic square indexed by `(Fin 2 → ZMod 4)`. -/
def durerSquare (p : Fin 2 → ZMod 4) : ℕ :=
  durerMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩

theorem durerSquare_def :
    durerSquare = fun p ↦ durerMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

@[simp]
theorem durerSquare_apply (p : Fin 2 → ZMod 4) :
    durerSquare p = durerMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

/-- Converting `durerSquare` back to a `4 × 4` matrix recovers `durerMatrix`. -/
theorem order4SquareToMatrix_durerSquare :
    order4SquareToMatrix durerSquare = durerMatrix := by
  ext i j; rw [order4SquareToMatrix_apply]; fin_cases i <;> fin_cases j <;> rfl

private def durerInv : ℕ → Fin 4 × Fin 4
  | 1 => (3, 3) | 2 => (0, 2) | 3 => (0, 1) | 4 => (3, 0)
  | 5 => (1, 0) | 6 => (2, 1) | 7 => (2, 2) | 8 => (1, 3)
  | 9 => (2, 0) | 10 => (1, 1) | 11 => (1, 2) | 12 => (2, 3)
  | 13 => (0, 3) | 14 => (3, 2) | 15 => (3, 1) | 16 => (0, 0)
  | _ => (0, 0)

private theorem durerInv_left (i j : Fin 4) : durerInv (durerMatrix i j) = (i, j) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem durerInv_right (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 16) :
    durerMatrix (durerInv k).1 (durerInv k).2 = k := by
  interval_cases k <;> rfl

/-- Dürer's magic square is a normal `4 × 4` magic square (entries `{1, ..., 16}`, every row,
column, main diagonal, and anti-diagonal sums to `34`). -/
theorem durerMatrix_isNormalMagicSquare : IsNormalMagicSquare durerMatrix := by
  have hmc : normalMagicConstant 4 = 34 := by decide
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_⟩
  · rw [hmc, Fin.sum_univ_four]; fin_cases i <;> rfl
  · rw [hmc, Fin.sum_univ_four]; fin_cases j <;> rfl
  · rw [hmc, Fin.sum_univ_four]; rfl
  · rw [hmc, antiDiagTrace_def, Fin.sum_univ_four]; rfl
  · refine ⟨fun ⟨i, j⟩ _ ↦ ?_, fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
        dsimp only at h; rw [← durerInv_left i₁ j₁, h, durerInv_left i₂ j₂],
      fun k hk ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> decide
    · rw [Set.mem_Icc] at hk
      exact ⟨durerInv k, Set.mem_univ _, durerInv_right k hk.1 (by norm_num at hk; exact hk.2)⟩

/-- Every row and column of `durerSquare` sums to `34`. -/
theorem durerSquare_isOrder4MagicWith : IsOrder4MagicWith durerSquare 34 := by
  rw [isOrder4MagicWith_iff]
  intro p k
  rw [sum_zmod4]
  rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
    fin_cases k <;> rfl

/-- `durerSquare` maps `Fin 2 → ZMod 4` bijectively onto `{1, ..., 16}`. -/
theorem durerSquare_bijOn : Set.BijOn durerSquare Set.univ (Set.Icc 1 16) := by
  have hmat := durerMatrix_isNormalMagicSquare.bijOn
  rw [show (4 ^ 2 : ℕ) = 16 by norm_num] at hmat
  have hfun : durerSquare = (fun p : Fin 4 × Fin 4 ↦ durerMatrix p.1 p.2) ∘ zmod4SqEquiv := rfl
  rw [hfun]
  exact hmat.comp zmod4SqEquiv.bijective.bijOn_univ

/-- Dürer's magic square is associative in the classical central-symmetry sense:
`durerMatrix i j + durerMatrix i.rev j.rev = 17` for all `i, j : Fin 4`. -/
theorem durerMatrix_centrallySymmetric (i j : Fin 4) :
    durerMatrix i j + durerMatrix i.rev j.rev = 17 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Central symmetry of Dürer's square on `Fin 2 → ZMod 4`. -/
theorem durerSquare_centrallySymmetric (p : Fin 2 → ZMod 4) :
    durerSquare p + durerSquare (fun k ↦ 3 - p k) = 17 := by
  rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;> rfl

/-- In Dürer's square, 8 of the 16 toroidal `2 × 2` subsquares (including all four quadrants
and the central `2 × 2` block) sum to `34`, while 8 do not (summing to `26, 30, 38, 42`), so
Dürer's square is not compact. -/
theorem durerSquare_subsquares_partial :
    (Finset.univ.filter fun p : Fin 2 → ZMod 4 ↦ subsquare2x2Sum durerSquare p = 34) =
      {![0, 0], ![0, 2], ![1, 1], ![1, 3], ![2, 0], ![2, 2], ![3, 1], ![3, 3]} ∧
    ¬ ∃ C, IsOrder4CompactWith durerSquare C := by
  constructor
  · ext p
    rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, vec2_eq_iff, subsquare2x2Sum_vec] <;> decide
  · rintro ⟨C, hC⟩
    have hsub := (isOrder4SubsquareWith_two_iff durerSquare C).mp
      ((isOrder4CompactWith_iff durerSquare C).mp hC).2
    have hC1 := (hsub ![0, 0]).symm.trans (show subsquare2x2Sum durerSquare ![0, 0] = 34 from rfl)
    have hC2 := (hsub ![0, 1]).symm.trans (show subsquare2x2Sum durerSquare ![0, 1] = 26 from rfl)
    omega

/-- Dürer's magic square is not compact (`IsOrder4Compact`). -/
theorem durerSquare_not_compact : ¬ IsOrder4Compact durerSquare :=
  fun h ↦ durerSquare_subsquares_partial.2 ((isOrder4Compact_iff durerSquare).mp h).1

/-- In Dürer's square, 4 of the 8 pandiagonals (the main diagonal, anti-diagonal, and their
`(0,2)` / `(1,3)` translates) sum to `34`, while the other 4 do not, so Dürer's square is not
pandiagonal. -/
theorem durerSquare_pandiagonals_partial :
    (Finset.univ.filter fun j : ZMod 4 ↦ ∑ t : ZMod 4, durerSquare ![t, j + t] = 34) = {0, 2} ∧
    (Finset.univ.filter fun j : ZMod 4 ↦ ∑ t : ZMod 4, durerSquare ![t, j - t] = 34) = {1, 3} ∧
    ¬ ∃ C, IsOrder4PandiagonalWith durerSquare C := by
  refine ⟨?_, ?_, ?_⟩
  · ext j
    rcases zmod4_eq_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sum_zmod4] <;> decide
  · ext j
    rcases zmod4_eq_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sum_zmod4] <;> decide
  · rintro ⟨C, hC⟩
    have hpan := (isOrder4PandiagonalWith_iff durerSquare C).mp hC
    have h1 := hpan ![0, 0] ![1, 1] (by decide)
    have h2 := hpan ![0, 1] ![1, 1] (by decide)
    have hv1 : ∑ t : ZMod 4, durerSquare (![0, 0] + t • ![1, 1]) = 34 := by rw [sum_zmod4]; rfl
    have hv2 : ∑ t : ZMod 4, durerSquare (![0, 1] + t • ![1, 1]) = 30 := by rw [sum_zmod4]; rfl
    omega

/-- Dürer's square is not complete (for example `16 + 7 = 23 ≠ 19 = 5 + 14`). -/
theorem durerSquare_not_complete : ¬ ∃ D, IsOrder4CompleteWith durerSquare D := by
  rintro ⟨D, hD⟩
  have h00 := (isOrder4CompleteWith_iff durerSquare D).mp hD ![0, 0]
  have h10 := (isOrder4CompleteWith_iff durerSquare D).mp hD ![1, 0]
  have hv00 : durerSquare ![0, 0] + durerSquare (![0, 0] + fun _ ↦ 2) = 23 := rfl
  have hv10 : durerSquare ![1, 0] + durerSquare (![1, 0] + fun _ ↦ 2) = 19 := rfl
  rw [hv00] at h00; rw [hv10] at h10; omega

/-- Dürer's square is not a most-perfect `4 × 4` magic square. -/
theorem durerSquare_not_isOrder4MostPerfect : ¬ IsOrder4MostPerfect durerSquare :=
  fun ⟨⟨C, hC⟩, _⟩ ↦
    durerSquare_subsquares_partial.2 ⟨C, ((isOrder4MostPerfectWith_iff durerSquare C).mp hC).1⟩

/-- In Dürer's square, `15` and `14` occupy the middle two positions `(3, 1)` and `(3, 2)` of
the bottom row, which are adjacent in `C_4^2` (and hence in `Q_4` and `FQ_4`). -/
theorem durerSquare_fifteen_fourteen_adj :
    durerMatrix 3 1 = 15 ∧ durerMatrix 3 2 = 14 ∧
    durerSquare ![3, 1] = 15 ∧ durerSquare ![3, 2] = 14 ∧
    (torusGridGraph 2).Adj ![3, 1] ![3, 2] ∧
    (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 ![3, 1])
      (torusToHypercubeIso 2 ![3, 2]) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [torusGridGraph_adj]
    exact ⟨1, Or.inr rfl, fun k hk ↦ by fin_cases k <;> [rfl; exact absurd rfl hk]⟩
  · rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit]
    exact Or.inl ⟨3, by funext idx; fin_cases idx <;> rfl⟩

/-- The set of the eight entries on the two main diagonals of Dürer's magic square. -/
def durerDiagEntries : Finset ℕ :=
  (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = p.2 ∨ p.2 = p.1.rev).image
    fun p ↦ durerMatrix p.1 p.2

theorem durerDiagEntries_def :
    durerDiagEntries =
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 = p.2 ∨ p.2 = p.1.rev).image
        fun p ↦ durerMatrix p.1 p.2 := by
  rfl

/-- The set of the eight non-diagonal entries of Dürer's magic square. -/
def durerNonDiagEntries : Finset ℕ :=
  (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2 ∧ p.2 ≠ p.1.rev).image
    fun p ↦ durerMatrix p.1 p.2

theorem durerNonDiagEntries_def :
    durerNonDiagEntries =
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2 ∧ p.2 ≠ p.1.rev).image
        fun p ↦ durerMatrix p.1 p.2 := by
  rfl

/-- Barbeau's coincidence on Dürer's square: the diagonal and non-diagonal eight-element sets
are `{1, 4, 6, 7, 10, 11, 13, 16}` and `{2, 3, 5, 8, 9, 12, 14, 15}`, and share the exact same
sum (`68`), sum of squares (`748`), and sum of cubes (`9248`). -/
theorem durerDiagEntries_barbeau :
    durerDiagEntries = {1, 4, 6, 7, 10, 11, 13, 16} ∧
    durerNonDiagEntries = {2, 3, 5, 8, 9, 12, 14, 15} ∧
    (∑ x ∈ durerDiagEntries, x = 68 ∧ ∑ x ∈ durerNonDiagEntries, x = 68) ∧
    (∑ x ∈ durerDiagEntries, x ^ 2 = 748 ∧ ∑ x ∈ durerNonDiagEntries, x ^ 2 = 748) ∧
    (∑ x ∈ durerDiagEntries, x ^ 3 = 9248 ∧ ∑ x ∈ durerNonDiagEntries, x ^ 3 = 9248) := by
  have hd : durerDiagEntries = {1, 4, 6, 7, 10, 11, 13, 16} := by
    ext x
    simp only [durerDiagEntries, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, hij, rfl⟩; fin_cases i <;> fin_cases j <;> simp_all [durerMatrix]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨3, 3, Or.inl rfl, rfl⟩, ⟨3, 0, Or.inr rfl, rfl⟩, ⟨2, 1, Or.inr rfl, rfl⟩,
        ⟨2, 2, Or.inl rfl, rfl⟩, ⟨1, 1, Or.inl rfl, rfl⟩, ⟨1, 2, Or.inr rfl, rfl⟩,
        ⟨0, 3, Or.inr rfl, rfl⟩, ⟨0, 0, Or.inl rfl, rfl⟩]
  have hn : durerNonDiagEntries = {2, 3, 5, 8, 9, 12, 14, 15} := by
    ext x
    simp only [durerNonDiagEntries, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, hij, rfl⟩; fin_cases i <;> fin_cases j <;> simp_all [durerMatrix]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, 2, by decide, rfl⟩, ⟨0, 1, by decide, rfl⟩, ⟨1, 0, by decide, rfl⟩,
        ⟨1, 3, by decide, rfl⟩, ⟨2, 0, by decide, rfl⟩, ⟨2, 3, by decide, rfl⟩,
        ⟨3, 2, by decide, rfl⟩, ⟨3, 1, by decide, rfl⟩]
  rw [hd, hn]
  refine ⟨rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-! ### Part 2: No `15`–`14` adjacency in any of the 384 most-perfect squares over `ℤ` -/

/-- Every graph automorphism of the hypercube `Q_n` commutes with `antipode`. -/
theorem hypercubeAut_antipode {n : ℕ}
    (φ : SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n)
    (x : Fin n → Bool) :
    φ (antipode x) = antipode (φ x) := by
  rcases SimpleGraph.exists_perm_xor_of_hypercubeGraph_iso φ with ⟨σ, a, hφ⟩
  funext i
  rw [antipode_apply, hφ, hφ, antipode_apply]
  cases x (σ i) <;> cases a i <;> rfl

/-- Every graph automorphism of `Q_n` preserves adjacency in the folded hypercube `FQ_n`. -/
theorem hypercubeAut_preserves_foldedAdj {n : ℕ}
    (φ : SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n)
    {x y : Fin n → Bool} :
    (foldedHypercubeGraph n).Adj (φ x) (φ y) ↔ (foldedHypercubeGraph n).Adj x y := by
  rw [foldedHypercubeGraph_adj, foldedHypercubeGraph_adj, φ.map_rel_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hne, heq⟩
    exact ⟨φ.injective.ne_iff.mp hne,
      φ.injective (heq.trans (hypercubeAut_antipode φ x).symm)⟩
  · rintro ⟨hne, heq⟩
    exact ⟨φ.injective.ne_iff.mpr hne, heq ▸ hypercubeAut_antipode φ x⟩

/-- In `khajurahoSquare`, `15` appears uniquely at `(3, 2)` and `14` uniquely at `(0, 3)`. -/
theorem khajurahoSquare_fifteen_and_fourteen (p : Fin 2 → ZMod 4) :
    (khajurahoSquare p = 15 ↔ p = ![3, 2]) ∧
    (khajurahoSquare p = 14 ↔ p = ![0, 3]) := by
  rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
    simp only [vec2_eq_iff] <;> decide

/-- In `khajurahoSquare`, `15` and `14` are not adjacent in `torusGridGraph 2` (`C_4^2`) and not
even adjacent in `foldedHypercubeGraph 4` (`FQ_4`). -/
theorem khajurahoSquare_not_adj_fifteen_fourteen {p q : Fin 2 → ZMod 4}
    (hp : khajurahoSquare p = 15) (hq : khajurahoSquare q = 14) :
    ¬ (torusGridGraph 2).Adj p q ∧
      ¬ (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 p) (torusToHypercubeIso 2 q) := by
  rw [(khajurahoSquare_fifteen_and_fourteen p).1] at hp
  rw [(khajurahoSquare_fifteen_and_fourteen q).2] at hq
  subst hp; subst hq
  constructor
  · rw [torusGridGraph_adj]
    rintro ⟨k, -, h2⟩
    fin_cases k
    · exact absurd (h2 1 (by decide)) (by decide)
    · exact absurd (h2 0 (by decide)) (by decide)
  · rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit]
    rintro (⟨k, hk⟩ | ⟨-, hk⟩)
    · fin_cases k
      · exact absurd (congrFun hk 1) (by decide)
      · exact absurd (congrFun hk 2) (by decide)
      · exact absurd (congrFun hk 1) (by decide)
      · exact absurd (congrFun hk 1) (by decide)
    · exact absurd (congrFun hk 0) (by decide)

/-- Orbit dichotomy for Theorem `thm:384orbit`: for any two entries `a, b : ℕ`, either *all*
`384` most-perfect `4 × 4` magic squares have `a` and `b` adjacent in `C_4^2` (resp. `FQ_4`) or
*none* do. -/
theorem adj_dichotomy_of_isOrder4MostPerfect_two (a b : ℕ) :
    ((∀ M : (Fin 2 → ZMod 4) → ℕ, IsOrder4MostPerfect M →
        ∃ p q, M p = a ∧ M q = b ∧ (torusGridGraph 2).Adj p q) ∨
     (∀ M : (Fin 2 → ZMod 4) → ℕ, IsOrder4MostPerfect M →
        ∀ p q, M p = a → M q = b → ¬ (torusGridGraph 2).Adj p q)) ∧
    ((∀ M : (Fin 2 → ZMod 4) → ℕ, IsOrder4MostPerfect M →
        ∃ p q, M p = a ∧ M q = b ∧
          (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 p) (torusToHypercubeIso 2 q)) ∨
     (∀ M : (Fin 2 → ZMod 4) → ℕ, IsOrder4MostPerfect M →
        ∀ p q, M p = a → M q = b →
          ¬ (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 p) (torusToHypercubeIso 2 q))) := by
  constructor
  · by_cases h : ∃ p q, khajurahoSquare p = a ∧ khajurahoSquare q = b ∧
        (torusGridGraph 2).Adj p q
    · left
      intro M hM
      rcases ((isOrder4MostPerfect_two_iff_existsUnique_khajuraho_torusAut M).mp hM).exists
        with ⟨φ, hφ⟩
      rcases h with ⟨p₀, q₀, hp₀, hq₀, hadj⟩
      refine ⟨φ.symm p₀, φ.symm q₀, ?_, ?_, (φ.symm.map_rel_iff).mpr hadj⟩
      · simpa [hφ] using hp₀
      · simpa [hφ] using hq₀
    · right
      intro M hM p q hp hq hadj
      rcases ((isOrder4MostPerfect_two_iff_existsUnique_khajuraho_torusAut M).mp hM).exists
        with ⟨φ, hφ⟩
      apply h
      refine ⟨φ p, φ q, ?_, ?_, φ.map_rel_iff.mpr hadj⟩
      · simpa [hφ] using hp
      · simpa [hφ] using hq
  · by_cases h : ∃ p q, khajurahoSquare p = a ∧ khajurahoSquare q = b ∧
        (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 p) (torusToHypercubeIso 2 q)
    · left
      intro M hM
      rcases ((isOrder4MostPerfect_two_iff_existsUnique_khajuraho_torusAut M).mp hM).exists
        with ⟨φ, hφ⟩
      rcases h with ⟨p₀, q₀, hp₀, hq₀, hadj⟩
      let ψ := torusAutEquivHypercubeAut 2 φ
      have hconj : ∀ r : Fin 2 → ZMod 4,
          torusToHypercubeIso 2 (φ.symm r) = ψ.symm (torusToHypercubeIso 2 r) := fun r ↦ by
        refine ψ.eq_symm_apply.mpr ?_
        change torusAutEquivHypercubeAut 2 φ (torusToHypercubeIso 2 (φ.symm r)) = _
        rw [torusAutEquivHypercubeAut_apply, RelIso.symm_apply_apply, RelIso.apply_symm_apply]
      refine ⟨φ.symm p₀, φ.symm q₀, ?_, ?_, ?_⟩
      · simpa [hφ] using hp₀
      · simpa [hφ] using hq₀
      · rw [hconj p₀, hconj q₀]
        exact (hypercubeAut_preserves_foldedAdj ψ.symm).mpr hadj
    · right
      intro M hM p q hp hq hadj
      rcases ((isOrder4MostPerfect_two_iff_existsUnique_khajuraho_torusAut M).mp hM).exists
        with ⟨φ, hφ⟩
      let ψ := torusAutEquivHypercubeAut 2 φ
      have hconj : ∀ r : Fin 2 → ZMod 4,
          torusToHypercubeIso 2 (φ r) = ψ (torusToHypercubeIso 2 r) := fun r ↦ by
        change _ = torusAutEquivHypercubeAut 2 φ (torusToHypercubeIso 2 r)
        rw [torusAutEquivHypercubeAut_apply, RelIso.symm_apply_apply]
      apply h
      refine ⟨φ p, φ q, ?_, ?_, ?_⟩
      · simpa [hφ] using hp
      · simpa [hφ] using hq
      · rw [hconj p, hconj q]
        exact (hypercubeAut_preserves_foldedAdj ψ).mpr hadj

/-- No-15-14-adjacency theorem (Subsection `subsec:durer`): in *every* most-perfect `4 × 4`
magic square `M` over `ℤ` (all `384` of them), the entries `15` and `14` are neither adjacent on
the toroidal grid `C_4^2` nor adjacent on the folded tesseract `FQ_4` (via
`torusToHypercubeIso 2`). -/
theorem not_adj_fifteen_fourteen_of_isOrder4MostPerfect
    {M : (Fin 2 → ZMod 4) → ℕ} (hM : IsOrder4MostPerfect M)
    {p q : Fin 2 → ZMod 4} (hp : M p = 15) (hq : M q = 14) :
    ¬ (torusGridGraph 2).Adj p q ∧
      ¬ (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 p) (torusToHypercubeIso 2 q) := by
  rcases ((isOrder4MostPerfect_two_iff_existsUnique_khajuraho_torusAut M).mp hM).exists
    with ⟨φ, hφ⟩
  have h15 : khajurahoSquare (φ p) = 15 := by simpa [hφ] using hp
  have h14 : khajurahoSquare (φ q) = 14 := by simpa [hφ] using hq
  have hkh := khajurahoSquare_not_adj_fifteen_fourteen h15 h14
  let ψ := torusAutEquivHypercubeAut 2 φ
  have hconj : ∀ r : Fin 2 → ZMod 4,
      torusToHypercubeIso 2 (φ r) = ψ (torusToHypercubeIso 2 r) := fun r ↦ by
    change _ = torusAutEquivHypercubeAut 2 φ (torusToHypercubeIso 2 r)
    rw [torusAutEquivHypercubeAut_apply, RelIso.symm_apply_apply]
  refine ⟨fun hadj ↦ hkh.1 (φ.map_rel_iff.mpr hadj), fun hadj ↦ hkh.2 ?_⟩
  rw [hconj p, hconj q]
  exact (hypercubeAut_preserves_foldedAdj ψ).mpr hadj

/-- In particular, in no most-perfect `4 × 4` magic square over `ℤ` can `15` and `14` be
orthogonally adjacent as entries of the `4 × 4` matrix `order4SquareToMatrix M`. -/
theorem not_matrix_adj_fifteen_fourteen_of_isOrder4MostPerfect
    {M : (Fin 2 → ZMod 4) → ℕ} (hM : IsOrder4MostPerfect M)
    {i₁ j₁ i₂ j₂ : Fin 4}
    (h15 : order4SquareToMatrix M i₁ j₁ = 15)
    (h14 : order4SquareToMatrix M i₂ j₂ = 14) :
    ¬ ((i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) ∨
       (j₁ = j₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1))) := by
  let p : Fin 2 → ZMod 4 := ![((i₁ : ℕ) : ZMod 4), ((j₁ : ℕ) : ZMod 4)]
  let q : Fin 2 → ZMod 4 := ![((i₂ : ℕ) : ZMod 4), ((j₂ : ℕ) : ZMod 4)]
  have hnot := (not_adj_fifteen_fourteen_of_isOrder4MostPerfect hM
    (by simpa [order4SquareToMatrix_apply] using h15)
    (by simpa [order4SquareToMatrix_apply] using h14)).1
  intro hadj
  apply hnot
  rw [torusGridGraph_adj]
  rcases hadj with ⟨rfl, hj | hj⟩ | ⟨rfl, hi | hi⟩
  · refine ⟨1, Or.inr ?_, fun k hk ↦ by fin_cases k <;> [rfl; exact absurd rfl hk]⟩
    change ((j₂ : ℕ) : ZMod 4) - ((j₁ : ℕ) : ZMod 4) = 1
    rw [← hj]; push_cast; ring
  · refine ⟨1, Or.inl ?_, fun k hk ↦ by fin_cases k <;> [rfl; exact absurd rfl hk]⟩
    change ((j₁ : ℕ) : ZMod 4) - ((j₂ : ℕ) : ZMod 4) = 1
    rw [← hj]; push_cast; ring
  · refine ⟨0, Or.inr ?_, fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; rfl]⟩
    change ((i₂ : ℕ) : ZMod 4) - ((i₁ : ℕ) : ZMod 4) = 1
    rw [← hi]; push_cast; ring
  · refine ⟨0, Or.inl ?_, fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; rfl]⟩
    change ((i₁ : ℕ) : ZMod 4) - ((i₂ : ℕ) : ZMod 4) = 1
    rw [← hi]; push_cast; ring

/-! ### Part 3: The Most-Perfect 15–14 Magic Square over `𝔽₁₇` (Figure `fig:durer` right) -/

/-- The characteristic-17 Dürer tribute square over `ℕ`, from the right-hand panel of
Figure `fig:durer`. -/
def durerF17NatMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  !![7, 13, 9, 5;
     3, 11, 1, 2;
     8, 12, 10, 4;
     16, 15, 14, 6]

theorem durerF17NatMatrix_def :
    durerF17NatMatrix =
      !![7, 13, 9, 5;
         3, 11, 1, 2;
         8, 12, 10, 4;
         16, 15, 14, 6] := by
  rfl

/-- The characteristic-17 Dürer tribute square as a `Matrix (Fin 4) (Fin 4) (ZMod 17)`, from the
right-hand panel of Figure `fig:durer`. -/
def durerF17Matrix : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  !![7, 13, 9, 5;
     3, 11, 1, 2;
     8, 12, 10, 4;
     16, 15, 14, 6]

theorem durerF17Matrix_def :
    durerF17Matrix =
      !![(7 : ZMod 17), 13, 9, 5;
         3, 11, 1, 2;
         8, 12, 10, 4;
         16, 15, 14, 6] := by
  rfl

/-- Each entry of `durerF17Matrix` is the `ZMod 17` reduction of `durerF17NatMatrix`. -/
theorem durerF17Matrix_eq_natCast (i j : Fin 4) :
    durerF17Matrix i j = (durerF17NatMatrix i j : ZMod 17) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The characteristic-17 Dürer tribute square over `ℕ`, indexed by `(Fin 2 → ZMod 4)`. -/
def durerF17NatSquare (p : Fin 2 → ZMod 4) : ℕ :=
  durerF17NatMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩

theorem durerF17NatSquare_def :
    durerF17NatSquare = fun p ↦
      durerF17NatMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

@[simp]
theorem durerF17NatSquare_apply (p : Fin 2 → ZMod 4) :
    durerF17NatSquare p =
      durerF17NatMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

/-- Converting `durerF17NatSquare` back to a `4 × 4` matrix recovers `durerF17NatMatrix`. -/
theorem order4SquareToMatrix_durerF17NatSquare :
    order4SquareToMatrix durerF17NatSquare = durerF17NatMatrix := by
  ext i j; rw [order4SquareToMatrix_apply]; fin_cases i <;> fin_cases j <;> rfl

/-- The characteristic-17 Dürer tribute square over `ZMod 17`, indexed by `(Fin 2 → ZMod 4)`. -/
def durerF17Square (p : Fin 2 → ZMod 4) : ZMod 17 :=
  durerF17Matrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩

theorem durerF17Square_def :
    durerF17Square = fun p ↦
      durerF17Matrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

@[simp]
theorem durerF17Square_apply (p : Fin 2 → ZMod 4) :
    durerF17Square p =
      durerF17Matrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

/-- Each entry of `durerF17Square` is the `ZMod 17` reduction of `durerF17NatSquare`. -/
theorem durerF17Square_eq_natCast (p : Fin 2 → ZMod 4) :
    durerF17Square p = (durerF17NatSquare p : ZMod 17) := by
  rw [durerF17Square_apply, durerF17NatSquare_apply, durerF17Matrix_eq_natCast]

private def durerF17Inv : ℕ → Fin 4 × Fin 4
  | 1 => (1, 2) | 2 => (1, 3) | 3 => (1, 0) | 4 => (2, 3)
  | 5 => (0, 3) | 6 => (3, 3) | 7 => (0, 0) | 8 => (2, 0)
  | 9 => (0, 2) | 10 => (2, 2) | 11 => (1, 1) | 12 => (2, 1)
  | 13 => (0, 1) | 14 => (3, 2) | 15 => (3, 1) | 16 => (3, 0)
  | _ => (0, 0)

private theorem durerF17Inv_left (i j : Fin 4) :
    durerF17Inv (durerF17NatMatrix i j) = (i, j) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem durerF17Inv_right (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 16) :
    durerF17NatMatrix (durerF17Inv k).1 (durerF17Inv k).2 = k := by
  interval_cases k <;> rfl

/-- `durerF17NatMatrix` has entries `1, ..., 16`. -/
theorem durerF17NatMatrix_bijOn :
    Set.BijOn (fun p : Fin 4 × Fin 4 ↦ durerF17NatMatrix p.1 p.2) Set.univ (Set.Icc 1 16) := by
  refine ⟨fun ⟨i, j⟩ _ ↦ ?_, fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ ?_, fun k hk ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · dsimp only at h; rw [← durerF17Inv_left i₁ j₁, h, durerF17Inv_left i₂ j₂]
  · exact ⟨durerF17Inv k, Set.mem_univ _, durerF17Inv_right k hk.1 hk.2⟩

/-- `durerF17NatSquare` has entries `1, ..., 16`. -/
theorem durerF17NatSquare_bijOn : Set.BijOn durerF17NatSquare Set.univ (Set.Icc 1 16) := by
  have hfun : durerF17NatSquare =
      (fun p : Fin 4 × Fin 4 ↦ durerF17NatMatrix p.1 p.2) ∘ zmod4SqEquiv := rfl
  rw [hfun]
  exact durerF17NatMatrix_bijOn.comp zmod4SqEquiv.bijective.bijOn_univ

private theorem durerF17_multiset_aux {α : Type*} [Fintype α] (f : α → ℕ)
    (hbij : Set.BijOn f Set.univ (Set.Icc 1 16)) :
    Finset.univ.val.map (fun x ↦ (f x : ZMod 17)) =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by
  have hmap : Finset.univ.val.map f = (Finset.Icc 1 16).val := by
    refine (Multiset.Nodup.ext
      (Finset.univ.nodup.map fun a b h ↦ hbij.injOn (Set.mem_univ a) (Set.mem_univ b) h)
      (Finset.Icc 1 16).nodup).mpr fun k ↦ ?_
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨a, rfl⟩; exact hbij.mapsTo (Set.mem_univ a)
    · intro hk; rcases hbij.surjOn hk with ⟨a, _, ha⟩; exact ⟨a, ha⟩
  calc Finset.univ.val.map (fun x ↦ (f x : ZMod 17))
      = (Finset.univ.val.map f).map (Nat.cast : ℕ → ZMod 17) := by
          rw [Multiset.map_map]; rfl
    _ = (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by rw [hmap]

/-- `durerF17Square` has entry multiset `{1, 2, ..., 16} ⊂ ZMod 17`. -/
theorem durerF17Square_multiset :
    Finset.univ.val.map durerF17Square =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by
  have hfun : durerF17Square = fun p ↦ (durerF17NatSquare p : ZMod 17) :=
    funext durerF17Square_eq_natCast
  rw [hfun]
  exact durerF17_multiset_aux durerF17NatSquare durerF17NatSquare_bijOn

/-- `durerF17Matrix` has entry multiset `{1, 2, ..., 16} ⊂ ZMod 17`. -/
theorem durerF17Matrix_multiset :
    Finset.univ.val.map (fun p : Fin 4 × Fin 4 ↦ durerF17Matrix p.1 p.2) =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by
  have hfun : (fun p : Fin 4 × Fin 4 ↦ durerF17Matrix p.1 p.2) =
      fun p ↦ (durerF17NatMatrix p.1 p.2 : ZMod 17) :=
    funext fun p ↦ durerF17Matrix_eq_natCast p.1 p.2
  rw [hfun]
  exact durerF17_multiset_aux (fun p : Fin 4 × Fin 4 ↦ durerF17NatMatrix p.1 p.2)
    durerF17NatMatrix_bijOn

private def durerPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 1, 0, 2]
  invFun := ![2, 1, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def durerTesseractIso :
    SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4 :=
  SimpleGraph.hypercubeGraphPermFlip durerPerm ![true, false, true, true]

private theorem durerTesseractIso_antipode (z : Fin 4 → Bool) :
    durerTesseractIso (antipode z) = antipode (durerTesseractIso z) :=
  hypercubeAut_antipode durerTesseractIso z

private def durerTesseractFoldedIso :
    foldedHypercubeGraph 4 ≃g foldedHypercubeGraph 4 where
  toEquiv := durerTesseractIso.toEquiv
  map_rel_iff' := by
    intro x y
    change (foldedHypercubeGraph 4).Adj (durerTesseractIso x) (durerTesseractIso y) ↔
      (foldedHypercubeGraph 4).Adj x y
    exact hypercubeAut_preserves_foldedAdj durerTesseractIso

private theorem f17ExoticTesseract_eval (x : Fin 4 → Bool) :
    f17ExoticTesseract x =
      if Even ((if x 0 = true then (1 : ℕ) else 0) + (if x 1 = true then 1 else 0) +
          (if x 2 = true then 1 else 0) + (if x 3 = true then 1 else 0)) then
        (1 : ZMod 17) + ((if x 0 = true then (5 : ZMod 17) else 0) +
          (if x 1 = true then 6 else 0) + (if x 2 = true then 7 else 0) +
          (if x 3 = true then 14 else 0))
      else
        (1 : ZMod 17) + 0 + ((if x 0 ≠ true then (5 : ZMod 17) else 0) +
          (if x 1 ≠ true then 6 else 0) + (if x 2 ≠ true then 7 else 0) +
          (if x 3 ≠ true then 14 else 0)) := by
  have hsupp : vertexSupport x = Finset.univ.filter (fun i ↦ x i = true) := by
    ext i; simp [mem_vertexSupport]
  have hcompl : (vertexSupport x)ᶜ = Finset.univ.filter (fun i ↦ x i ≠ true) := by
    ext i; simp [mem_vertexSupport]
  have hcard : (vertexSupport x).card =
      (if x 0 = true then (1 : ℕ) else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) + (if x 3 = true then 1 else 0) := by
    rw [hsupp, Finset.card_filter, Fin.sum_univ_four]
  change coordHypercube (1 : ZMod 17) ![0, 5, 6, 7, 14] x = _
  by_cases hx : Even (vertexSupport x).card
  · have hxe : Even ((if x 0 = true then (1 : ℕ) else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) + (if x 3 = true then 1 else 0)) := hcard ▸ hx
    rw [coordHypercube_apply_even _ _ hx, hsupp, Finset.sum_filter, Fin.sum_univ_four]
    simp only [hxe, ↓reduceIte]
    rfl
  · have hxe : ¬ Even ((if x 0 = true then (1 : ℕ) else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) + (if x 3 = true then 1 else 0)) := hcard ▸ hx
    rw [coordHypercube_apply_odd _ _ hx, hcompl, Finset.sum_filter, Fin.sum_univ_four]
    simp only [hxe, ↓reduceIte]
    rfl

private theorem durerTesseract_torus (a b : ZMod 4) :
    durerTesseractIso (torusToHypercubeIso 2 ![a, b]) =
      ![!(grayCode b 1), grayCode a 1, !(grayCode a 0), !(grayCode b 0)] := by
  funext idx
  change SimpleGraph.hypercubeGraphPermFlip durerPerm ![true, false, true, true]
      (torusToHypercubeIso 2 ![a, b]) idx = _
  rw [SimpleGraph.hypercubeGraphPermFlip_apply, torusToHypercubeIso_apply]
  fin_cases idx <;> dsimp [durerPerm] <;> simp only [Bool.xor_true, Bool.xor_false]

private theorem durerF17Square_eq_exoticTesseract :
    durerF17Square =
      f17ExoticTesseract ∘ durerTesseractIso ∘ torusToHypercubeIso 2 := by
  funext p
  rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
    simp only [Function.comp_apply, durerTesseract_torus, f17ExoticTesseract_eval] <;>
    decide

/-- `durerF17Square` is a most-perfect `4 × 4` magic square over `𝔽₁₇` with magic constant `0`
(rows, columns, wraparound `2 × 2` subsquares, diagonals, pandiagonals, and 2-apart pairs all
sum to `0 mod 17`). -/
theorem durerF17Square_isMostPerfectWith :
    IsOrder4MostPerfectWith durerF17Square 0 := by
  rw [durerF17Square_eq_exoticTesseract]
  change IsOrder4MostPerfectWith
    ((f17ExoticTesseract ∘ durerTesseractIso) ∘ torusToHypercubeIso 2) 0
  rw [isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith]
  rcases SimpleGraph.exists_perm_xor_of_hypercubeGraph_iso durerTesseractIso with ⟨σ, a, hσ⟩
  refine ⟨?_, 0, by simp, ?_⟩
  · rw [isFaceMagicWith_iff]
    intro x i j hij
    have hflip : ∀ (k : Fin 4) (y : Fin 4 → Bool),
        durerTesseractIso (flipBit k y) = flipBit (σ⁻¹ k) (durerTesseractIso y) := fun k y ↦ by
      funext m
      by_cases hm : m = σ⁻¹ k
      · subst hm
        simp only [hσ, flipBit_apply_same]
        have hk : σ (σ⁻¹ k) = k := σ.apply_symm_apply k
        rw [hk, flipBit_apply_same]
        cases y k <;> cases a (σ⁻¹ k) <;> rfl
      · have hsm : σ m ≠ k := fun h ↦ hm (by rw [← h]; exact (σ.symm_apply_apply m).symm)
        rw [flipBit_apply_ne hm, hσ, hσ, flipBit_apply_ne hsm]
    have hfm := (isFaceMagicWith_iff _ _).mp f17ExoticTesseract_isFaceMagicWith
      (durerTesseractIso x) (σ⁻¹ i) (σ⁻¹ j) (σ⁻¹.injective.ne hij)
    simpa only [Function.comp_apply, hflip] using hfm
  · rw [isAssociativeWith_iff]
    intro x
    have ha := (isAssociativeWith_iff _ _).mp f17ExoticTesseract_isAssociativeWith
      (durerTesseractIso x)
    simpa only [Function.comp_apply, durerTesseractIso_antipode] using ha

/-- `durerF17Square` lies in the exotic `W(B_4)`-orbit of `f17ExoticTesseract`. -/
theorem durerF17Square_in_exotic_orbit :
    ∃ g : Hyperoctahedral 4,
      durerF17Square =
        f17ExoticTesseract ∘ hyperoctahedralToHypercubeAut 4 g ∘ torusToHypercubeIso 2 := by
  refine ⟨hypercubeAutEquivHyperoctahedral 4 durerTesseractIso, ?_⟩
  have hφ : hyperoctahedralToHypercubeAut 4
      (hypercubeAutEquivHyperoctahedral 4 durerTesseractIso) = durerTesseractIso :=
    (hypercubeAutEquivHyperoctahedral 4).symm_apply_apply durerTesseractIso
  rw [hφ]
  exact durerF17Square_eq_exoticTesseract

/-- `durerF17Square` is not equivalent to `f17StandardTesseract` under any automorphism of `FQ_4`
(via `C_4^2 ≃g Q_4`). -/
theorem durerF17Square_not_foldedAut_equiv :
    ¬ ∃ ψ : foldedHypercubeGraph 4 ≃g foldedHypercubeGraph 4,
        durerF17Square = f17StandardTesseract ∘ ψ ∘ torusToHypercubeIso 2 := by
  rintro ⟨ψ, hψ⟩
  apply f17ExoticTesseract_not_foldedAut_equiv
  refine ⟨durerTesseractFoldedIso.symm.trans ψ, funext fun x ↦ ?_⟩
  have h1 := congrFun (durerF17Square_eq_exoticTesseract.symm.trans hψ)
    ((torusToHypercubeIso 2).symm (durerTesseractFoldedIso.symm x))
  simp only [Function.comp_apply, RelIso.apply_symm_apply] at h1
  have hfold : durerTesseractIso (durerTesseractFoldedIso.symm x) = x :=
    durerTesseractIso.toEquiv.apply_symm_apply x
  rwa [hfold] at h1

/-- `durerF17Square` is not equivalent to `f17StandardTesseract` under any automorphism of `Q_4`. -/
theorem durerF17Square_not_hypercubeAut_equiv :
    ¬ ∃ φ : SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4,
        durerF17Square = f17StandardTesseract ∘ φ ∘ torusToHypercubeIso 2 := by
  rintro ⟨φ, hφ⟩
  apply f17ExoticTesseract_not_hypercubeAut_equiv
  refine ⟨durerTesseractIso.symm.trans φ, funext fun x ↦ ?_⟩
  have h1 := congrFun (durerF17Square_eq_exoticTesseract.symm.trans hφ)
    ((torusToHypercubeIso 2).symm (durerTesseractIso.symm x))
  simpa [Function.comp_apply] using h1

/-- `durerF17Square` does not lie in the `W(B_4)`-orbit of `f17StandardTesseract`. -/
theorem durerF17Square_not_hyperoctahedral_equiv :
    ¬ ∃ g : Hyperoctahedral 4,
        durerF17Square =
          f17StandardTesseract ∘ hyperoctahedralToHypercubeAut 4 g ∘ torusToHypercubeIso 2 :=
  fun ⟨_, hg⟩ ↦ durerF17Square_not_hypercubeAut_equiv ⟨_, hg⟩

/-- `durerF17Square` does not lie in the `Aut_graph(C_4 × C_4)`-orbit of the Khajuraho magic
square reduced modulo `17`. -/
theorem durerF17Square_not_torusAut_khajuraho_equiv :
    ¬ ∃ φ : torusGridGraph 2 ≃g torusGridGraph 2,
        durerF17Square = fun p ↦ (khajurahoSquare (φ p) : ZMod 17) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨g, hg⟩ := f17StandardSquare_in_khajuraho_orbit
  apply durerF17Square_not_hypercubeAut_equiv
  let ψ : SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4 :=
    ((torusToHypercubeIso 2).symm.trans φ).trans (torusToHypercubeIso 2)
  refine ⟨ψ.trans (hyperoctahedralToHypercubeAut 4 g), funext fun p ↦ ?_⟩
  have h1 := congrFun hφ p
  have h2 := congrFun hg (φ p)
  simpa [Function.comp_apply, ψ] using h1.trans h2

/-! ### Part 4: Items 1–7 of Subsection `subsec:durer` over `ℕ` -/

/-- Item 1 (`subsec:durer`): in `durerF17NatMatrix` (and `durerF17Matrix`), `15` and `14` sit
adjacent in the center of the bottom row at `(3, 1)` and `(3, 2)`, matching Dürer's square. -/
theorem durerF17_item1_fifteen_fourteen_adj :
    durerF17NatMatrix 3 1 = 15 ∧ durerF17NatMatrix 3 2 = 14 ∧
    durerF17Matrix 3 1 = 15 ∧ durerF17Matrix 3 2 = 14 ∧
    durerF17NatMatrix 3 1 = durerMatrix 3 1 ∧ durerF17NatMatrix 3 2 = durerMatrix 3 2 ∧
    (torusGridGraph 2).Adj ![3, 1] ![3, 2] ∧
    (foldedHypercubeGraph 4).Adj (torusToHypercubeIso 2 ![3, 1])
      (torusToHypercubeIso 2 ![3, 2]) := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide,
    durerSquare_fifteen_fourteen_adj.2.2.2.2.1,
    durerSquare_fifteen_fourteen_adj.2.2.2.2.2⟩
  · rw [durerF17Matrix_eq_natCast]; decide
  · rw [durerF17Matrix_eq_natCast]; decide

/-- Item 2 (`subsec:durer`, rows and columns): over `ℕ`, every row and column sums to a multiple
of `17`—specifically the row sums are `34, 17, 34, 51` and the column sums are `34, 51, 34, 17`. -/
theorem durerF17_item2_row_col_sums :
    (∀ i : Fin 4, 17 ∣ ∑ j : Fin 4, durerF17NatMatrix i j) ∧
    (∑ j : Fin 4, durerF17NatMatrix 0 j = 34) ∧
    (∑ j : Fin 4, durerF17NatMatrix 1 j = 17) ∧
    (∑ j : Fin 4, durerF17NatMatrix 2 j = 34) ∧
    (∑ j : Fin 4, durerF17NatMatrix 3 j = 51) ∧
    (∀ j : Fin 4, 17 ∣ ∑ i : Fin 4, durerF17NatMatrix i j) ∧
    (∑ i : Fin 4, durerF17NatMatrix i 0 = 34) ∧
    (∑ i : Fin 4, durerF17NatMatrix i 1 = 51) ∧
    (∑ i : Fin 4, durerF17NatMatrix i 2 = 34) ∧
    (∑ i : Fin 4, durerF17NatMatrix i 3 = 17) := by
  have hr0 : ∑ j : Fin 4, durerF17NatMatrix 0 j = 34 := by rw [Fin.sum_univ_four]; decide
  have hr1 : ∑ j : Fin 4, durerF17NatMatrix 1 j = 17 := by rw [Fin.sum_univ_four]; decide
  have hr2 : ∑ j : Fin 4, durerF17NatMatrix 2 j = 34 := by rw [Fin.sum_univ_four]; decide
  have hr3 : ∑ j : Fin 4, durerF17NatMatrix 3 j = 51 := by rw [Fin.sum_univ_four]; decide
  have hc0 : ∑ i : Fin 4, durerF17NatMatrix i 0 = 34 := by rw [Fin.sum_univ_four]; decide
  have hc1 : ∑ i : Fin 4, durerF17NatMatrix i 1 = 51 := by rw [Fin.sum_univ_four]; decide
  have hc2 : ∑ i : Fin 4, durerF17NatMatrix i 2 = 34 := by rw [Fin.sum_univ_four]; decide
  have hc3 : ∑ i : Fin 4, durerF17NatMatrix i 3 = 17 := by rw [Fin.sum_univ_four]; decide
  refine ⟨fun i ↦ ?_, hr0, hr1, hr2, hr3, fun j ↦ ?_, hc0, hc1, hc2, hc3⟩
  · fin_cases i
    · exact (hr0 ▸ (⟨2, rfl⟩ : 17 ∣ 34))
    · exact (hr1 ▸ (⟨1, rfl⟩ : 17 ∣ 17))
    · exact (hr2 ▸ (⟨2, rfl⟩ : 17 ∣ 34))
    · exact (hr3 ▸ (⟨3, rfl⟩ : 17 ∣ 51))
  · fin_cases j
    · exact (hc0 ▸ (⟨2, rfl⟩ : 17 ∣ 34))
    · exact (hc1 ▸ (⟨3, rfl⟩ : 17 ∣ 51))
    · exact (hc2 ▸ (⟨2, rfl⟩ : 17 ∣ 34))
    · exact (hc3 ▸ (⟨1, rfl⟩ : 17 ∣ 17))

private theorem zmod4_add_one_0 : (0 : ZMod 4) + 1 = 1 := rfl
private theorem zmod4_add_one_1 : (1 : ZMod 4) + 1 = 2 := rfl
private theorem zmod4_add_one_2 : (2 : ZMod 4) + 1 = 3 := rfl
private theorem zmod4_add_one_3 : (3 : ZMod 4) + 1 = 0 := rfl
private theorem zmod4_one_add_2 : (1 : ZMod 4) + 2 = 3 := rfl
private theorem zmod4_one_add_3 : (1 : ZMod 4) + 3 = 0 := rfl
private theorem zmod4_add_three_1 : (1 : ZMod 4) + 3 = 0 := rfl
private theorem zmod4_add_three_2 : (2 : ZMod 4) + 3 = 1 := rfl
private theorem zmod4_add_three_3 : (3 : ZMod 4) + 3 = 2 := rfl
private theorem zmod4_two_add_1 : (2 : ZMod 4) + 1 = 3 := rfl
private theorem zmod4_two_add_2 : (2 : ZMod 4) + 2 = 0 := rfl
private theorem zmod4_two_add_3 : (2 : ZMod 4) + 3 = 1 := rfl
private theorem zmod4_three_add_1 : (3 : ZMod 4) + 1 = 0 := rfl
private theorem zmod4_three_add_2 : (3 : ZMod 4) + 2 = 1 := rfl
private theorem zmod4_three_add_3 : (3 : ZMod 4) + 3 = 2 := rfl

private theorem vec2_add_two (a b : ZMod 4) :
    (![a, b] : Fin 2 → ZMod 4) + (fun _ ↦ 2) = ![a + 2, b + 2] := by
  funext k; fin_cases k <;> rfl

private theorem durerF17NatMatrix_table :
    durerF17NatMatrix 0 0 = 7 ∧ durerF17NatMatrix 0 1 = 13 ∧
    durerF17NatMatrix 0 2 = 9 ∧ durerF17NatMatrix 0 3 = 5 ∧
    durerF17NatMatrix 1 0 = 3 ∧ durerF17NatMatrix 1 1 = 11 ∧
    durerF17NatMatrix 1 2 = 1 ∧ durerF17NatMatrix 1 3 = 2 ∧
    durerF17NatMatrix 2 0 = 8 ∧ durerF17NatMatrix 2 1 = 12 ∧
    durerF17NatMatrix 2 2 = 10 ∧ durerF17NatMatrix 2 3 = 4 ∧
    durerF17NatMatrix 3 0 = 16 ∧ durerF17NatMatrix 3 1 = 15 ∧
    durerF17NatMatrix 3 2 = 14 ∧ durerF17NatMatrix 3 3 = 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem durerMatrix_table :
    durerMatrix 0 0 = 16 ∧ durerMatrix 0 1 = 3 ∧ durerMatrix 0 2 = 2 ∧ durerMatrix 0 3 = 13 ∧
    durerMatrix 1 0 = 5 ∧ durerMatrix 1 1 = 10 ∧ durerMatrix 1 2 = 11 ∧ durerMatrix 1 3 = 8 ∧
    durerMatrix 2 0 = 9 ∧ durerMatrix 2 1 = 6 ∧ durerMatrix 2 2 = 7 ∧ durerMatrix 2 3 = 12 ∧
    durerMatrix 3 0 = 4 ∧ durerMatrix 3 1 = 15 ∧ durerMatrix 3 2 = 14 ∧ durerMatrix 3 3 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem durerF17NatSquare_table :
    durerF17NatSquare ![0, 0] = 7 ∧ durerF17NatSquare ![0, 1] = 13 ∧
    durerF17NatSquare ![0, 2] = 9 ∧ durerF17NatSquare ![0, 3] = 5 ∧
    durerF17NatSquare ![1, 0] = 3 ∧ durerF17NatSquare ![1, 1] = 11 ∧
    durerF17NatSquare ![1, 2] = 1 ∧ durerF17NatSquare ![1, 3] = 2 ∧
    durerF17NatSquare ![2, 0] = 8 ∧ durerF17NatSquare ![2, 1] = 12 ∧
    durerF17NatSquare ![2, 2] = 10 ∧ durerF17NatSquare ![2, 3] = 4 ∧
    durerF17NatSquare ![3, 0] = 16 ∧ durerF17NatSquare ![3, 1] = 15 ∧
    durerF17NatSquare ![3, 2] = 14 ∧ durerF17NatSquare ![3, 3] = 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Item 2 (`subsec:durer`, subsquares, diagonals, pandiagonals, and completeness): over `ℕ`,
every wraparound `2 × 2` subsquare sums to a multiple of `17`, every diagonal and pandiagonal
sums to exactly `34`, and every pair two apart on any pandiagonal sums to exactly `17`. -/
theorem durerF17_item2_subsquares_pandiagonals_complete :
    (∀ p : Fin 2 → ZMod 4, 17 ∣ subsquare2x2Sum durerF17NatSquare p) ∧
    durerF17NatMatrix.trace = 34 ∧
    antiDiagTrace durerF17NatMatrix = 34 ∧
    IsOrder4PandiagonalWith durerF17NatSquare 34 ∧
    IsOrder4CompleteWith durerF17NatSquare 17 := by
  have hcomp : IsOrder4CompleteWith durerF17NatSquare 17 := by
    rw [isOrder4CompleteWith_iff]
    intro p
    rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
      simp only [vec2_add_two, zmod4_add_two_0, zmod4_add_two_1, zmod4_add_two_2,
        zmod4_add_two_3, durerF17NatSquare_table]
  refine ⟨fun p ↦ ?_, ?_, ?_, ?_, hcomp⟩
  · rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
      simp only [subsquare2x2Sum_vec, zmod4_add_one_0, zmod4_add_one_1, zmod4_add_one_2,
        zmod4_add_one_3, durerF17NatSquare_table] <;>
      first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  · rw [Matrix.trace, Fin.sum_univ_four]; decide
  · rw [antiDiagTrace_def, Fin.sum_univ_four]; decide
  · exact (show (17 : ℕ) + 17 = 34 by norm_num) ▸ isOrder4Complete_implies_pandiagonal hcomp

/-- Item 3 (`subsec:durer`): pairing the first two down-and-right pandiagonals against the last
two produces the exact two 8-element sets of Dürer's diagonal and non-diagonal entries, agreeing
in sum (`68`), sum of squares (`748`), and sum of cubes (`9248`). -/
theorem durerF17_item3_pandiagonal_sets_barbeau :
    ((({0, 1} : Finset (ZMod 4)) ×ˢ (Finset.univ : Finset (ZMod 4))).image
        (fun p ↦ durerF17NatSquare ![p.2, p.1 + p.2]) = durerDiagEntries) ∧
    ((({2, 3} : Finset (ZMod 4)) ×ˢ (Finset.univ : Finset (ZMod 4))).image
        (fun p ↦ durerF17NatSquare ![p.2, p.1 + p.2]) = durerNonDiagEntries) ∧
    (∑ j ∈ ({0, 1} : Finset (ZMod 4)), ∑ t : ZMod 4, durerF17NatSquare ![t, j + t] = 68 ∧
     ∑ j ∈ ({2, 3} : Finset (ZMod 4)), ∑ t : ZMod 4, durerF17NatSquare ![t, j + t] = 68) ∧
    (∑ j ∈ ({0, 1} : Finset (ZMod 4)), ∑ t : ZMod 4, durerF17NatSquare ![t, j + t] ^ 2 = 748 ∧
     ∑ j ∈ ({2, 3} : Finset (ZMod 4)), ∑ t : ZMod 4, durerF17NatSquare ![t, j + t] ^ 2 = 748) ∧
    (∑ j ∈ ({0, 1} : Finset (ZMod 4)), ∑ t : ZMod 4, durerF17NatSquare ![t, j + t] ^ 3 = 9248 ∧
     ∑ j ∈ ({2, 3} : Finset (ZMod 4)), ∑ t : ZMod 4, durerF17NatSquare ![t, j + t] ^ 3 = 9248) := by
  have h1 : (({0, 1} : Finset (ZMod 4)) ×ˢ (Finset.univ : Finset (ZMod 4))).image
      (fun p ↦ durerF17NatSquare ![p.2, p.1 + p.2]) = durerDiagEntries := by
    rw [durerDiagEntries_barbeau.1]; ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, t, rfl | rfl, rfl⟩ <;>
        rcases zmod4_eq_cases t with rfl | rfl | rfl | rfl <;>
        simp only [zero_add, add_zero, zmod4_add_one_1, zmod4_one_add_2,
          zmod4_one_add_3, durerF17NatSquare_table] <;>
        decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨1, 1, Or.inr rfl, by decide⟩, ⟨1, 2, Or.inr rfl, by decide⟩,
        ⟨0, 3, Or.inl rfl, by decide⟩, ⟨0, 0, Or.inl rfl, by decide⟩,
        ⟨0, 2, Or.inl rfl, by decide⟩, ⟨0, 1, Or.inl rfl, by decide⟩,
        ⟨1, 0, Or.inr rfl, by decide⟩, ⟨1, 3, Or.inr rfl, by decide⟩]
  have h2 : (({2, 3} : Finset (ZMod 4)) ×ˢ (Finset.univ : Finset (ZMod 4))).image
      (fun p ↦ durerF17NatSquare ![p.2, p.1 + p.2]) = durerNonDiagEntries := by
    rw [durerDiagEntries_barbeau.2.1]; ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, t, rfl | rfl, rfl⟩ <;>
        rcases zmod4_eq_cases t with rfl | rfl | rfl | rfl <;>
        simp only [add_zero, zmod4_two_add_1, zmod4_two_add_2, zmod4_two_add_3,
          zmod4_three_add_1, zmod4_three_add_2, zmod4_three_add_3,
          durerF17NatSquare_table] <;>
        decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨2, 1, Or.inl rfl, by decide⟩, ⟨3, 1, Or.inr rfl, by decide⟩,
        ⟨3, 0, Or.inr rfl, by decide⟩, ⟨2, 2, Or.inl rfl, by decide⟩,
        ⟨2, 0, Or.inl rfl, by decide⟩, ⟨3, 2, Or.inr rfl, by decide⟩,
        ⟨3, 3, Or.inr rfl, by decide⟩, ⟨2, 3, Or.inl rfl, by decide⟩]
  refine ⟨h1, h2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (rw [Finset.sum_pair (by decide), sum_zmod4, sum_zmod4];
     simp only [zero_add, add_zero, zmod4_add_one_1, zmod4_one_add_2, zmod4_one_add_3,
       zmod4_two_add_1, zmod4_two_add_2, zmod4_two_add_3, zmod4_three_add_1,
       zmod4_three_add_2, zmod4_three_add_3, durerF17NatSquare_table]; norm_num)

/-- Item 4 (`subsec:durer`): the two `34`-rows (rows `0` and `2`) agree in sum of squares (`324`),
and the two `34`-columns (columns `0` and `2`) agree in sum of squares (`378`), analogous to
Dürer's paired rows and columns (whose paired sums of squares equal `748`). -/
theorem durerF17_item4_thirtyFour_rows_cols_sq_sum :
    (∑ j : Fin 4, durerF17NatMatrix 0 j = 34 ∧
     ∑ j : Fin 4, durerF17NatMatrix 2 j = 34 ∧
     ∑ j : Fin 4, durerF17NatMatrix 0 j ^ 2 = 324 ∧
     ∑ j : Fin 4, durerF17NatMatrix 2 j ^ 2 = 324) ∧
    (∑ i : Fin 4, durerF17NatMatrix i 0 = 34 ∧
     ∑ i : Fin 4, durerF17NatMatrix i 2 = 34 ∧
     ∑ i : Fin 4, durerF17NatMatrix i 0 ^ 2 = 378 ∧
     ∑ i : Fin 4, durerF17NatMatrix i 2 ^ 2 = 378) ∧
    (∑ j : Fin 4, durerMatrix 0 j ^ 2 + ∑ j : Fin 4, durerMatrix 1 j ^ 2 = 748 ∧
     ∑ j : Fin 4, durerMatrix 2 j ^ 2 + ∑ j : Fin 4, durerMatrix 3 j ^ 2 = 748 ∧
     ∑ i : Fin 4, durerMatrix i 0 ^ 2 + ∑ i : Fin 4, durerMatrix i 1 ^ 2 = 748 ∧
     ∑ i : Fin 4, durerMatrix i 2 ^ 2 + ∑ i : Fin 4, durerMatrix i 3 ^ 2 = 748) := by
  simp only [Fin.sum_univ_four, durerF17NatMatrix_table, durerMatrix_table]
  norm_num

/-- Item 5 (`subsec:durer`): the `17`-row (`row 1`) together with the `51`-column (`col 1`) matches
the `51`-row (`row 3`) together with the `17`-column (`col 3`), both in sum (`68`) and in sum of
squares (`794`). -/
theorem durerF17_item5_crosswise_row_col :
    (∑ j : Fin 4, durerF17NatMatrix 1 j = 17 ∧
     ∑ i : Fin 4, durerF17NatMatrix i 1 = 51 ∧
     ∑ j : Fin 4, durerF17NatMatrix 3 j = 51 ∧
     ∑ i : Fin 4, durerF17NatMatrix i 3 = 17) ∧
    (∑ j : Fin 4, durerF17NatMatrix 1 j + ∑ i : Fin 4, durerF17NatMatrix i 1 = 68 ∧
     ∑ j : Fin 4, durerF17NatMatrix 3 j + ∑ i : Fin 4, durerF17NatMatrix i 3 = 68) ∧
    (∑ j : Fin 4, durerF17NatMatrix 1 j ^ 2 + ∑ i : Fin 4, durerF17NatMatrix i 1 ^ 2 = 794 ∧
     ∑ j : Fin 4, durerF17NatMatrix 3 j ^ 2 + ∑ i : Fin 4, durerF17NatMatrix i 3 ^ 2 = 794) := by
  simp only [Fin.sum_univ_four, durerF17NatMatrix_table]
  norm_num

/-- Item 6 (`subsec:durer`): the eight `2 × 2` subsquares summing to `34` pair up perfectly under
the diagonal shift `p ↦ p + ![2, 2]`, matching in both sum (`34`) and sum of squares (`348`,
`372`, `338`, `366`) in every case. -/
theorem durerF17_item6_thirtyFour_subsquares_pair :
    (Finset.univ.filter fun p : Fin 2 → ZMod 4 ↦ subsquare2x2Sum durerF17NatSquare p = 34) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 2], ![2, 3], ![3, 2], ![3, 3]} ∧
    (∀ p : Fin 2 → ZMod 4, subsquare2x2Sum durerF17NatSquare p = 34 →
      p + ![2, 2] ≠ p ∧
      subsquare2x2Sum durerF17NatSquare (p + ![2, 2]) = 34 ∧
      subsquare2x2SqSum durerF17NatSquare (p + ![2, 2]) =
        subsquare2x2SqSum durerF17NatSquare p) ∧
    (subsquare2x2SqSum durerF17NatSquare ![0, 0] = 348 ∧
     subsquare2x2SqSum durerF17NatSquare ![2, 2] = 348 ∧
     subsquare2x2SqSum durerF17NatSquare ![0, 1] = 372 ∧
     subsquare2x2SqSum durerF17NatSquare ![2, 3] = 372 ∧
     subsquare2x2SqSum durerF17NatSquare ![1, 0] = 338 ∧
     subsquare2x2SqSum durerF17NatSquare ![3, 2] = 338 ∧
     subsquare2x2SqSum durerF17NatSquare ![1, 1] = 366 ∧
     subsquare2x2SqSum durerF17NatSquare ![3, 3] = 366) := by
  have h00 : subsquare2x2SqSum durerF17NatSquare ![0, 0] = 348 := by
    simp only [subsquare2x2SqSum_vec, zero_add, durerF17NatSquare_table]; norm_num
  have h22 : subsquare2x2SqSum durerF17NatSquare ![2, 2] = 348 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_2, durerF17NatSquare_table]; norm_num
  have h01 : subsquare2x2SqSum durerF17NatSquare ![0, 1] = 372 := by
    simp only [subsquare2x2SqSum_vec, zero_add, zmod4_add_one_1, durerF17NatSquare_table]; norm_num
  have h23 : subsquare2x2SqSum durerF17NatSquare ![2, 3] = 372 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_2, zmod4_add_one_3,
      durerF17NatSquare_table]; norm_num
  have h10 : subsquare2x2SqSum durerF17NatSquare ![1, 0] = 338 := by
    simp only [subsquare2x2SqSum_vec, zero_add, zmod4_add_one_1, durerF17NatSquare_table]; norm_num
  have h32 : subsquare2x2SqSum durerF17NatSquare ![3, 2] = 338 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_3, zmod4_add_one_2,
      durerF17NatSquare_table]; norm_num
  have h11 : subsquare2x2SqSum durerF17NatSquare ![1, 1] = 366 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_1, durerF17NatSquare_table]; norm_num
  have h33 : subsquare2x2SqSum durerF17NatSquare ![3, 3] = 366 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_3, durerF17NatSquare_table]; norm_num
  have hfilt : (Finset.univ.filter fun p : Fin 2 → ZMod 4 ↦
      subsquare2x2Sum durerF17NatSquare p = 34) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 2], ![2, 3], ![3, 2], ![3, 3]} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hp
      rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
        simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1,
          zmod4_add_one_2, zmod4_add_one_3, durerF17NatSquare_table] at hp
      all_goals
        first
        | (exfalso; revert hp; norm_num; done)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1,
          zmod4_add_one_2, zmod4_add_one_3, durerF17NatSquare_table]
  refine ⟨hfilt, fun p hp ↦ ?_, ⟨h00, h22, h01, h23, h10, h32, h11, h33⟩⟩
  have hmem : p ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 2], ![2, 3], ![3, 2], ![3, 3]} :
      Finset (Fin 2 → ZMod 4)) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [vec2_add_zmod4, zmod4_add_two_0, zmod4_add_two_1, zmod4_add_two_2,
      zmod4_add_two_3]
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zmod4_add_one_2, durerF17NatSquare_table],
      by rw [h22, h00]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zmod4_add_one_2, zmod4_add_one_3,
        durerF17NatSquare_table],
      by rw [h23, h01]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zmod4_add_one_3, zmod4_add_one_2,
        durerF17NatSquare_table],
      by rw [h32, h10]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zmod4_add_one_3, durerF17NatSquare_table],
      by rw [h33, h11]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zero_add, durerF17NatSquare_table],
      by rw [h00, h22]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1,
        durerF17NatSquare_table],
      by rw [h01, h23]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1,
        durerF17NatSquare_table],
      by rw [h10, h32]⟩
  · exact ⟨by decide,
      by simp only [subsquare2x2Sum_vec, zmod4_add_one_1, durerF17NatSquare_table],
      by rw [h11, h33]⟩

/-- The four `17`-subsquares and four `51`-subsquares of `durerF17NatSquare`. -/
theorem durerF17_subsquares_17_and_51 :
    (Finset.univ.filter fun p : Fin 2 → ZMod 4 ↦ subsquare2x2Sum durerF17NatSquare p = 17) =
      {![0, 2], ![0, 3], ![1, 2], ![1, 3]} ∧
    (Finset.univ.filter fun p : Fin 2 → ZMod 4 ↦ subsquare2x2Sum durerF17NatSquare p = 51) =
      {![2, 0], ![2, 1], ![3, 0], ![3, 1]} := by
  constructor
  · ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hp
      rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
        simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1,
          zmod4_add_one_2, zmod4_add_one_3, durerF17NatSquare_table] at hp
      all_goals
        first
        | (exfalso; revert hp; norm_num; done)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;>
        simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1, zmod4_add_one_2,
          zmod4_add_one_3, durerF17NatSquare_table]
  · ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hp
      rcases zmod4Sq_cases p with ⟨_, _, rfl, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
        simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1,
          zmod4_add_one_2, zmod4_add_one_3, durerF17NatSquare_table] at hp
      all_goals
        first
        | (exfalso; revert hp; norm_num; done)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;>
        simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1, zmod4_add_one_2,
          zmod4_add_one_3, durerF17NatSquare_table]

/-- Item 7 (`subsec:durer`, general crosswise partition): for *any* partition `A ⊔ A'` of the
four `17`-subsquares `S₁₇ = {![0, 2], ![0, 3], ![1, 2], ![1, 3]}` into two pairs, pairing `A`
crosswise with `(S₁₇ \ A) + ![2, 2]` (two `51`-subsquares) and `S₁₇ \ A` with `A + ![2, 2]`
partitions the eight non-`34` subsquares into two disjoint groups of two `17`-subsquares and two
`51`-subsquares, each with sum `136` and sum of squares `1568`. -/
theorem durerF17_item7_crosswise_subsquares_general
    (A : Finset (Fin 2 → ZMod 4))
    (hA_sub : A ⊆ ({![0, 2], ![0, 3], ![1, 2], ![1, 3]} : Finset (Fin 2 → ZMod 4)))
    (hA_card : A.card = 2) :
    let S17 : Finset (Fin 2 → ZMod 4) := {![0, 2], ![0, 3], ![1, 2], ![1, 3]}
    let S51 : Finset (Fin 2 → ZMod 4) := {![2, 0], ![2, 1], ![3, 0], ![3, 1]}
    let A' := S17 \ A
    let B := A'.image (· + ![2, 2])
    let B' := A.image (· + ![2, 2])
    let G₁ := A ∪ B
    let G₂ := A' ∪ B'
    Disjoint G₁ G₂ ∧ G₁ ∪ G₂ = S17 ∪ S51 ∧
    B ⊆ S51 ∧ B' ⊆ S51 ∧ B.card = 2 ∧ B'.card = 2 ∧
    (∑ p ∈ G₁, subsquare2x2Sum durerF17NatSquare p = 136) ∧
    (∑ p ∈ G₂, subsquare2x2Sum durerF17NatSquare p = 136) ∧
    (∑ p ∈ G₁, subsquare2x2SqSum durerF17NatSquare p = 1568) ∧
    (∑ p ∈ G₂, subsquare2x2SqSum durerF17NatSquare p = 1568) := by
  dsimp only
  set S17 : Finset (Fin 2 → ZMod 4) := {![0, 2], ![0, 3], ![1, 2], ![1, 3]}
  set S51 : Finset (Fin 2 → ZMod 4) := {![2, 0], ![2, 1], ![3, 0], ![3, 1]}
  have hS17_card : S17.card = 4 := by
    rw [Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  have hdisj_17_51 : Disjoint S17 S51 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S17, S51, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl | rfl <;>
      rcases hp2 with h | h | h | h <;> exact absurd h (by decide)
  have hshift_inj : Function.Injective (fun p : Fin 2 → ZMod 4 ↦ p + ![2, 2]) :=
    fun p q h ↦ add_right_cancel h
  have hS17_shift : S17.image (· + ![2, 2]) = S51 := by
    simp only [S17, S51, Finset.image_insert, Finset.image_singleton, vec2_add_zmod4,
      zmod4_add_two_0, zmod4_add_two_1, zmod4_add_two_2, zmod4_add_two_3]
  have hsum17 : ∀ p ∈ S17, subsquare2x2Sum durerF17NatSquare p = 17 := by
    intro p hp; simp only [S17, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [subsquare2x2Sum_vec, zero_add, zmod4_add_one_1, zmod4_add_one_2, zmod4_add_one_3,
        durerF17NatSquare_table]
  have hsum51 : ∀ p ∈ S17, subsquare2x2Sum durerF17NatSquare (p + ![2, 2]) = 51 := by
    intro p hp; simp only [S17, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [vec2_add_zmod4, zmod4_add_two_1, zmod4_add_two_2,
        zmod4_add_two_3, subsquare2x2Sum_vec, zero_add, zmod4_add_one_1, zmod4_add_one_2,
        zmod4_add_one_3, durerF17NatSquare_table]
  have hsq02 : subsquare2x2SqSum durerF17NatSquare ![0, 2] = 111 := by
    simp only [subsquare2x2SqSum_vec, zero_add, zmod4_add_one_2,
      durerF17NatSquare_table]; norm_num
  have hsq03 : subsquare2x2SqSum durerF17NatSquare ![0, 3] = 87 := by
    simp only [subsquare2x2SqSum_vec, zero_add, zmod4_add_one_3,
      durerF17NatSquare_table]; norm_num
  have hsq12 : subsquare2x2SqSum durerF17NatSquare ![1, 2] = 121 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_1, zmod4_add_one_2,
      durerF17NatSquare_table]; norm_num
  have hsq13 : subsquare2x2SqSum durerF17NatSquare ![1, 3] = 93 := by
    simp only [subsquare2x2SqSum_vec, zmod4_add_one_1, zmod4_add_one_3,
      durerF17NatSquare_table]; norm_num
  have hsq_shift : ∀ p ∈ S17, subsquare2x2SqSum durerF17NatSquare (p + ![2, 2]) =
      subsquare2x2SqSum durerF17NatSquare p + 578 := by
    intro p hp; simp only [S17, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hsq02]; simp only [vec2_add_zmod4, zmod4_add_two_2,
        subsquare2x2SqSum_vec, zero_add, zmod4_add_one_2, durerF17NatSquare_table]; norm_num
    · rw [hsq03]; simp only [vec2_add_zmod4, zmod4_add_two_3,
        subsquare2x2SqSum_vec, zero_add, zmod4_add_one_1, zmod4_add_one_2,
        durerF17NatSquare_table]; norm_num
    · rw [hsq12]; simp only [vec2_add_zmod4, zmod4_add_two_1, zmod4_add_two_2,
        subsquare2x2SqSum_vec, zmod4_add_one_3, zero_add, durerF17NatSquare_table]; norm_num
    · rw [hsq13]; simp only [vec2_add_zmod4, zmod4_add_two_1, zmod4_add_two_3,
        subsquare2x2SqSum_vec, zmod4_add_one_3, zmod4_add_one_1,
        durerF17NatSquare_table]; norm_num
  have htot17 : ∑ p ∈ S17, subsquare2x2SqSum durerF17NatSquare p = 412 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hsq02, hsq03, hsq12, hsq13]
    norm_num
  have hA'_sub : S17 \ A ⊆ S17 := Finset.sdiff_subset
  have hA'_card : (S17 \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset hA_sub, hS17_card, hA_card]
  have hB_sub : (S17 \ A).image (· + ![2, 2]) ⊆ S51 := by
    rw [← hS17_shift]; exact Finset.image_subset_image hA'_sub
  have hB'_sub : A.image (· + ![2, 2]) ⊆ S51 := by
    rw [← hS17_shift]; exact Finset.image_subset_image hA_sub
  have hB_card : ((S17 \ A).image (· + ![2, 2])).card = 2 := by
    rw [Finset.card_image_of_injective _ hshift_inj, hA'_card]
  have hB'_card : (A.image (· + ![2, 2])).card = 2 := by
    rw [Finset.card_image_of_injective _ hshift_inj, hA_card]
  have hdisj_AA' : Disjoint A (S17 \ A) := disjoint_sdiff_self_right
  have hdisj_BB' : Disjoint ((S17 \ A).image (· + ![2, 2])) (A.image (· + ![2, 2])) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨p, hp1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨q, hq2, hpeq⟩
    exact Finset.disjoint_left.mp hdisj_AA' ((hshift_inj hpeq) ▸ hq2) hp1
  have hdisj_AB : Disjoint A ((S17 \ A).image (· + ![2, 2])) :=
    hdisj_17_51.mono hA_sub hB_sub
  have hdisj_A'B' : Disjoint (S17 \ A) (A.image (· + ![2, 2])) :=
    hdisj_17_51.mono hA'_sub hB'_sub
  have hdisj_G : Disjoint (A ∪ (S17 \ A).image (· + ![2, 2]))
      ((S17 \ A) ∪ A.image (· + ![2, 2])) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_AA',
        hdisj_17_51.mono hA_sub hB'_sub⟩,
      Finset.disjoint_union_right.mpr ⟨(hdisj_17_51.mono hA'_sub hB_sub).symm, hdisj_BB'⟩⟩
  have hun_A : A ∪ (S17 \ A) = S17 := Finset.union_sdiff_of_subset hA_sub
  have hun_B : (S17 \ A).image (· + ![2, 2]) ∪ A.image (· + ![2, 2]) = S51 := by
    rw [← Finset.image_union, Finset.union_comm (S17 \ A) A, hun_A, hS17_shift]
  have hun_G : (A ∪ (S17 \ A).image (· + ![2, 2])) ∪ ((S17 \ A) ∪ A.image (· + ![2, 2])) =
      S17 ∪ S51 := by
    calc _ = (A ∪ (S17 \ A)) ∪ ((S17 \ A).image (· + ![2, 2]) ∪ A.image (· + ![2, 2])) := by
            ext x; simp only [Finset.mem_union]; tauto
      _ = S17 ∪ S51 := by rw [hun_A, hun_B]
  have hsum_split : ∑ p ∈ A, subsquare2x2SqSum durerF17NatSquare p +
      ∑ p ∈ S17 \ A, subsquare2x2SqSum durerF17NatSquare p = 412 := by
    rw [← Finset.sum_union hdisj_AA', hun_A, htot17]
  refine ⟨hdisj_G, hun_G, hB_sub, hB'_sub, hB_card, hB'_card, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_union hdisj_AB, Finset.sum_image (fun x _ y _ h ↦ hshift_inj h),
      Finset.sum_congr rfl fun p hp ↦ hsum17 p (hA_sub hp),
      Finset.sum_congr rfl fun p hp ↦ hsum51 p (hA'_sub hp),
      Finset.sum_const, Finset.sum_const, hA_card, hA'_card]; norm_num
  · rw [Finset.sum_union hdisj_A'B', Finset.sum_image (fun x _ y _ h ↦ hshift_inj h),
      Finset.sum_congr rfl fun p hp ↦ hsum17 p (hA'_sub hp),
      Finset.sum_congr rfl fun p hp ↦ hsum51 p (hA_sub hp),
      Finset.sum_const, Finset.sum_const, hA'_card, hA_card]; norm_num
  · rw [Finset.sum_union hdisj_AB, Finset.sum_image (fun x _ y _ h ↦ hshift_inj h),
      Finset.sum_congr rfl fun p hp ↦ hsq_shift p (hA'_sub hp),
      Finset.sum_add_distrib, Finset.sum_const, hA'_card, ← add_assoc, hsum_split]; norm_num
  · rw [Finset.sum_union hdisj_A'B', Finset.sum_image (fun x _ y _ h ↦ hshift_inj h),
      Finset.sum_congr rfl fun p hp ↦ hsq_shift p (hA_sub hp),
      Finset.sum_add_distrib, Finset.sum_const, hA_card, ← add_assoc,
      add_comm (∑ p ∈ S17 \ A, _) (∑ p ∈ A, _), hsum_split]; norm_num

/-- Item 7 (`subsec:durer`, explicit crosswise partition): the disjoint groups
`G₁ = {![0, 2], ![0, 3], ![3, 0], ![3, 1]}` and `G₂ = {![1, 2], ![1, 3], ![2, 0], ![2, 1]}` each
consist of two `17`-subsquares and two `51`-subsquares, partition the eight non-`34` subsquares,
and each have sum `136` and sum of squares `1568`. -/
theorem durerF17_item7_crosswise_subsquares_explicit :
    let G₁ : Finset (Fin 2 → ZMod 4) := {![0, 2], ![0, 3], ![3, 0], ![3, 1]}
    let G₂ : Finset (Fin 2 → ZMod 4) := {![1, 2], ![1, 3], ![2, 0], ![2, 1]}
    Disjoint G₁ G₂ ∧
    G₁ ∪ G₂ = {![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 0], ![2, 1], ![3, 0], ![3, 1]} ∧
    (∑ p ∈ G₁, subsquare2x2Sum durerF17NatSquare p = 136) ∧
    (∑ p ∈ G₂, subsquare2x2Sum durerF17NatSquare p = 136) ∧
    (∑ p ∈ G₁, subsquare2x2SqSum durerF17NatSquare p = 1568) ∧
    (∑ p ∈ G₂, subsquare2x2SqSum durerF17NatSquare p = 1568) := by
  dsimp only
  set A : Finset (Fin 2 → ZMod 4) := {![0, 2], ![0, 3]}
  have hgen := durerF17_item7_crosswise_subsquares_general A
    (by intro p hp; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp ⊢; tauto)
    (by rw [Finset.card_pair]; decide)
  dsimp only at hgen
  have hA' : ({![0, 2], ![0, 3], ![1, 2], ![1, 3]} : Finset (Fin 2 → ZMod 4)) \ A =
      {![1, 2], ![1, 3]} := by
    ext p; simp only [A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hn⟩
      · exact absurd (Or.inl rfl) hn
      · exact absurd (Or.inr rfl) hn
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> decide
  have hB : ({![1, 2], ![1, 3]} : Finset (Fin 2 → ZMod 4)).image (· + ![2, 2]) =
      {![3, 0], ![3, 1]} := by
    simp only [Finset.image_insert, Finset.image_singleton, vec2_add_zmod4,
      zmod4_add_two_1, zmod4_add_two_2, zmod4_add_two_3]
  have hB' : A.image (· + ![2, 2]) = {![2, 0], ![2, 1]} := by
    simp only [A, Finset.image_insert, Finset.image_singleton, vec2_add_zmod4,
      zmod4_add_two_0, zmod4_add_two_2, zmod4_add_two_3]
  have hG1 : A ∪ ({![0, 2], ![0, 3], ![1, 2], ![1, 3]} \ A).image (· + ![2, 2]) =
      {![0, 2], ![0, 3], ![3, 0], ![3, 1]} := by
    rw [hA', hB]; ext p; simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hG2 : ({![0, 2], ![0, 3], ![1, 2], ![1, 3]} \ A) ∪ A.image (· + ![2, 2]) =
      {![1, 2], ![1, 3], ![2, 0], ![2, 1]} := by
    rw [hA', hB']; ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hU : ({![0, 2], ![0, 3], ![1, 2], ![1, 3]} : Finset (Fin 2 → ZMod 4)) ∪
      {![2, 0], ![2, 1], ![3, 0], ![3, 1]} =
      {![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 0], ![2, 1], ![3, 0], ![3, 1]} := by
    ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hG1, hG2, hU] at hgen
  exact ⟨hgen.1, hgen.2.1, hgen.2.2.2.2.2.2.1, hgen.2.2.2.2.2.2.2.1,
    hgen.2.2.2.2.2.2.2.2.1, hgen.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2609_26762
