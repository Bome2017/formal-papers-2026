module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04589.Pairs
public import Papers.arxiv_2609_04589.StructureBridge

/-!
# Full-Period, Affine, and Prime-Quotient Structural Audits at Lengths 42, 46, and 52

Formal verification of all structural exclusion properties for the reversible quaternary Legendre
pair representatives at lengths `42`, `46`, and `52` from Nikita Lebedev, *Quaternary Legendre
Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80* (`arXiv:2609.04589`,
Section `\ref{sec:structure}`):

1. Full cyclic period (`full_period_42`, `full_period_46`, `full_period_52`).
2. Exact ordered affine stabilizer `{(1, 0), (-1, 0)}` (`ordered_affine_stab_42`,
   `ordered_affine_stab_46`, `ordered_affine_stab_52`).
3. Pairwise affine non-equivalence even after complementation, at both the Gray-row level
   (`no_affine_comp_pairwise_42`, `no_affine_comp_pairwise_46`, `no_affine_comp_pairwise_52`)
   and the negative-support block level (`no_affine_or_compl_blocks_42`,
   `no_affine_or_compl_blocks_46`, `no_affine_or_compl_blocks_52`).
4. Prime-quotient `(7, 23, 13)` multiplier stabilizers `{1, -1}` (`quotient_mul_stab_*`), exact
   nonzero-residue value multiplicities (`quotient_multiplicities_*`), and non-one-character
   exclusions against `α + β χ` for any `χ` constant on quadratic residue/nonresidue classes
   (`quotient_not_one_char_*`).

## Source correspondence

* `main.tex` (Section `\label{sec:structure}`, lines 495–507):
  row periods, ordered affine stabilizers, pairwise affine+complement block non-equivalence,
  and prime-quotient `(7, 23, 13)` multiplier stabilizers, multiplicities, and non-one-character
  exclusions for lengths `42`, `46`, and `52`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

/-! ### Structural Audits for Length `42` (`d = 6, p = 7`) -/

section Structure42

/-- Each of the four inverse Gray rows of `(seqA42, seqB42)` has full period `42`. -/
theorem full_period_42 :
    (∀ t : ZMod 42, (∀ j, ZMod.grayRowPos seqA42 (j + t) = ZMod.grayRowPos seqA42 j) → t = 0) ∧
    (∀ t : ZMod 42, (∀ j, ZMod.grayRowNeg seqA42 (j + t) = ZMod.grayRowNeg seqA42 j) → t = 0) ∧
    (∀ t : ZMod 42, (∀ j, ZMod.grayRowPos seqB42 (j + t) = ZMod.grayRowPos seqB42 j) → t = 0) ∧
    (∀ t : ZMod 42, (∀ j, ZMod.grayRowNeg seqB42 (j + t) = ZMod.grayRowNeg seqB42 j) → t = 0) := by
  rw [seqA42_def, seqB42_def]
  exact ⟨full_period_of_checkFullPeriodList (posRowList_length stA42 rfl)
      (grayRowPos_seqOfDigits_eq_getD stA42 rfl) rfl,
    full_period_of_checkFullPeriodList (negRowList_length stA42 rfl)
      (grayRowNeg_seqOfDigits_eq_getD stA42 rfl) rfl,
    full_period_of_checkFullPeriodList (posRowList_length stB42 rfl)
      (grayRowPos_seqOfDigits_eq_getD stB42 rfl) rfl,
    full_period_of_checkFullPeriodList (negRowList_length stB42 rfl)
      (grayRowNeg_seqOfDigits_eq_getD stB42 rfl) rfl⟩

/-- The ordered affine stabilizer of the four-row tuple of `(seqA42, seqB42)` in
`(ZMod 42)ˣ × ZMod 42` is exactly `{(1, 0), (-1, 0)}`. -/
theorem ordered_affine_stab_42 (a : (ZMod 42)ˣ) (b : ZMod 42) :
    ((∀ j, ZMod.grayRowPos seqA42 ((a : ZMod 42) * j + b) = ZMod.grayRowPos seqA42 j) ∧
      (∀ j, ZMod.grayRowNeg seqA42 ((a : ZMod 42) * j + b) = ZMod.grayRowNeg seqA42 j) ∧
      (∀ j, ZMod.grayRowPos seqB42 ((a : ZMod 42) * j + b) = ZMod.grayRowPos seqB42 j) ∧
      (∀ j, ZMod.grayRowNeg seqB42 ((a : ZMod 42) * j + b) = ZMod.grayRowNeg seqB42 j)) ↔
      (((a : ZMod 42) = 1 ∧ b = 0) ∨ ((a : ZMod 42) = -1 ∧ b = 0)) := by
  have hrev := reversible_42
  rw [seqA42_def, seqB42_def] at hrev ⊢
  exact ordered_affine_stab_of_check (ℓ := 42) (by decide)
    (posRowList_length (ℓ := 42) stA42 rfl)
    (grayRowPos_seqOfDigits_eq_getD (ℓ := 42) stA42 rfl)
    (grayRowNeg_seqOfDigits_eq_getD (ℓ := 42) stA42 rfl)
    (grayRowPos_seqOfDigits_eq_getD (ℓ := 42) stB42 rfl)
    (grayRowNeg_seqOfDigits_eq_getD (ℓ := 42) stB42 rfl)
    hrev.1 hrev.2.1 hrev.2.2.1 hrev.2.2.2 rfl a b

/-- No two distinct Gray rows among the four rows of `(seqA42, seqB42)` are affinely equivalent
even up to sign complementation. -/
theorem no_affine_comp_pairwise_42 :
    let rows : Fin 4 → ZMod 42 → ℤ :=
      ![ZMod.grayRowPos seqA42, ZMod.grayRowNeg seqA42,
        ZMod.grayRowPos seqB42, ZMod.grayRowNeg seqB42]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod 42)ˣ) (b : ZMod 42) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod 42, rows u ((a : ZMod 42) * j + b) = sgn * rows v j) := by
  rw [seqA42_def, seqB42_def]
  exact no_affine_comp_pairwise_of_checks (posRowList_length (ℓ := 42) stA42 rfl)
    (negRowList_length (ℓ := 42) stA42 rfl) (posRowList_length (ℓ := 42) stB42 rfl)
    (grayRowPos_seqOfDigits_eq_getD stA42 rfl) (grayRowNeg_seqOfDigits_eq_getD stA42 rfl)
    (grayRowPos_seqOfDigits_eq_getD stB42 rfl) (grayRowNeg_seqOfDigits_eq_getD stB42 rfl)
    rfl rfl rfl rfl rfl rfl

/-- No two distinct negative-support blocks of `(seqA42, seqB42)` are affinely equivalent even
after complementation. -/
theorem no_affine_or_compl_blocks_42 :
    let blocks : Fin 4 → Finset (ZMod 42) :=
      ![Finset.negSupportFinset (ZMod.grayRowPos seqA42),
        Finset.negSupportFinset (ZMod.grayRowNeg seqA42),
        Finset.negSupportFinset (ZMod.grayRowPos seqB42),
        Finset.negSupportFinset (ZMod.grayRowNeg seqB42)]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod 42)ˣ) (b : ZMod 42),
      blocks u ≠ (blocks v).image (fun j ↦ (a : ZMod 42) * j + b) ∧
        blocks u ≠ (blocks v)ᶜ.image (fun j ↦ (a : ZMod 42) * j + b) :=
  no_affine_or_compl_blocks_pairwise_of_checks
    (grayRowPos_seqOfDigits_eq_one_or_neg_one stA42)
    (grayRowNeg_seqOfDigits_eq_one_or_neg_one stA42)
    (grayRowPos_seqOfDigits_eq_one_or_neg_one stB42)
    (grayRowNeg_seqOfDigits_eq_one_or_neg_one stB42)
    no_affine_comp_pairwise_42

/-- At the prime quotient `42 / 6 = 7`, every integer compressed Gray row of `(seqA42, seqB42)`
has multiplier stabilizer `{1, -1}` in `(ZMod 7)ˣ`. -/
theorem quotient_mul_stab_42 :
    let hd : 6 ∣ 42 := by decide
    (∀ a : (ZMod 7)ˣ, (∀ m : ZMod 7,
        ZMod.halfIntCompress hd (ZMod.grayRowPos seqA42) ((a : ZMod 7) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowPos seqA42) m) ↔
        (a : ZMod 7) = 1 ∨ (a : ZMod 7) = -1) ∧
    (∀ a : (ZMod 7)ˣ, (∀ m : ZMod 7,
        ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA42) ((a : ZMod 7) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA42) m) ↔
        (a : ZMod 7) = 1 ∨ (a : ZMod 7) = -1) ∧
    (∀ a : (ZMod 7)ˣ, (∀ m : ZMod 7,
        ZMod.halfIntCompress hd (ZMod.grayRowPos seqB42) ((a : ZMod 7) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowPos seqB42) m) ↔
        (a : ZMod 7) = 1 ∨ (a : ZMod 7) = -1) ∧
    (∀ a : (ZMod 7)ˣ, (∀ m : ZMod 7,
        ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB42) ((a : ZMod 7) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB42) m) ↔
        (a : ZMod 7) = 1 ∨ (a : ZMod 7) = -1) := by
  intro hd
  have hrev := reversible_42
  rw [seqA42_def, seqB42_def] at hrev ⊢
  exact ⟨mul_stab_of_check (p := 7) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stA42 rfl))
      (divisor_compression_int_even hd hrev.1) rfl,
    mul_stab_of_check (p := 7) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stA42 rfl))
      (divisor_compression_int_even hd hrev.2.1) rfl,
    mul_stab_of_check (p := 7) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stB42 rfl))
      (divisor_compression_int_even hd hrev.2.2.1) rfl,
    mul_stab_of_check (p := 7) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stB42 rfl))
      (divisor_compression_int_even hd hrev.2.2.2) rfl⟩

/-- Exact nonzero-residue value multiplicities on `ZMod 7 \ {0}` for all four `6`-compressed
Gray rows of `(seqA42, seqB42)`: `{2, 2, 2}`, `{2, 4}`, `{2, 2, 2}`, and `{2, 2, 2}`. -/
theorem quotient_multiplicities_42 :
    let hd : 6 ∣ 42 := by decide
    let nz : Finset (ZMod 7) := (Finset.univ : Finset (ZMod 7)).erase 0
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowPos seqA42)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowPos seqA42) m = v)) =
      ({2, 2, 2} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA42)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA42) m = v)) =
      ({2, 4} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowPos seqB42)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowPos seqB42) m = v)) =
      ({2, 2, 2} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB42)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB42) m = v)) =
      ({2, 2, 2} : Multiset ℕ) := by
  intro hd nz
  rw [seqA42_def, seqB42_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 6 7 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stA42 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 6 7 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stA42 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 6 7 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stB42 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 6 7 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stB42 rfl))).trans
      (by decide)

/-- None of the four `6`-compressed Gray rows of `(seqA42, seqB42)` on `ZMod 7` has the
one-character form `α + β χ` for any `χ` invariant under `IsSquare` on nonzero residues. -/
theorem quotient_not_one_char_42 :
    let hd : 6 ∣ 42 := by decide
    ∀ (χ : ZMod 7 → ℤ),
      (∀ u v : ZMod 7, u ≠ 0 → v ≠ 0 → (IsSquare u ↔ IsSquare v) → χ u = χ v) →
      ∀ α β : ℚ,
        (¬ ∀ m : ZMod 7, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowPos seqA42) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 7, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA42) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 7, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowPos seqB42) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 7, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB42) m : ℚ) = α + β * (χ m : ℚ)) := by
  intro hd χ hχ α β
  rw [seqA42_def, seqB42_def]
  exact not_one_char_four_rows (d := 6) (ℓ := 42) hd rfl rfl
    1 3 1 3 1 3 1 3 rfl χ hχ α β

end Structure42

/-! ### Structural Audits for Length `46` (`d = 2, p = 23`) -/

section Structure46

/-- Each of the four inverse Gray rows of `(seqA46, seqB46)` has full period `46`. -/
theorem full_period_46 :
    (∀ t : ZMod 46, (∀ j, ZMod.grayRowPos seqA46 (j + t) = ZMod.grayRowPos seqA46 j) → t = 0) ∧
    (∀ t : ZMod 46, (∀ j, ZMod.grayRowNeg seqA46 (j + t) = ZMod.grayRowNeg seqA46 j) → t = 0) ∧
    (∀ t : ZMod 46, (∀ j, ZMod.grayRowPos seqB46 (j + t) = ZMod.grayRowPos seqB46 j) → t = 0) ∧
    (∀ t : ZMod 46, (∀ j, ZMod.grayRowNeg seqB46 (j + t) = ZMod.grayRowNeg seqB46 j) → t = 0) := by
  rw [seqA46_def, seqB46_def]
  exact ⟨full_period_of_checkFullPeriodList (posRowList_length stA46 rfl)
      (grayRowPos_seqOfDigits_eq_getD stA46 rfl) rfl,
    full_period_of_checkFullPeriodList (negRowList_length stA46 rfl)
      (grayRowNeg_seqOfDigits_eq_getD stA46 rfl) rfl,
    full_period_of_checkFullPeriodList (posRowList_length stB46 rfl)
      (grayRowPos_seqOfDigits_eq_getD stB46 rfl) rfl,
    full_period_of_checkFullPeriodList (negRowList_length stB46 rfl)
      (grayRowNeg_seqOfDigits_eq_getD stB46 rfl) rfl⟩

/-- The ordered affine stabilizer of the four-row tuple of `(seqA46, seqB46)` in
`(ZMod 46)ˣ × ZMod 46` is exactly `{(1, 0), (-1, 0)}`. -/
theorem ordered_affine_stab_46 (a : (ZMod 46)ˣ) (b : ZMod 46) :
    ((∀ j, ZMod.grayRowPos seqA46 ((a : ZMod 46) * j + b) = ZMod.grayRowPos seqA46 j) ∧
      (∀ j, ZMod.grayRowNeg seqA46 ((a : ZMod 46) * j + b) = ZMod.grayRowNeg seqA46 j) ∧
      (∀ j, ZMod.grayRowPos seqB46 ((a : ZMod 46) * j + b) = ZMod.grayRowPos seqB46 j) ∧
      (∀ j, ZMod.grayRowNeg seqB46 ((a : ZMod 46) * j + b) = ZMod.grayRowNeg seqB46 j)) ↔
      (((a : ZMod 46) = 1 ∧ b = 0) ∨ ((a : ZMod 46) = -1 ∧ b = 0)) := by
  have hrev := reversible_46
  rw [seqA46_def, seqB46_def] at hrev ⊢
  exact ordered_affine_stab_of_check (ℓ := 46) (by decide)
    (posRowList_length (ℓ := 46) stA46 rfl)
    (grayRowPos_seqOfDigits_eq_getD (ℓ := 46) stA46 rfl)
    (grayRowNeg_seqOfDigits_eq_getD (ℓ := 46) stA46 rfl)
    (grayRowPos_seqOfDigits_eq_getD (ℓ := 46) stB46 rfl)
    (grayRowNeg_seqOfDigits_eq_getD (ℓ := 46) stB46 rfl)
    hrev.1 hrev.2.1 hrev.2.2.1 hrev.2.2.2 rfl a b

/-- No two distinct Gray rows among the four rows of `(seqA46, seqB46)` are affinely equivalent
even up to sign complementation. -/
theorem no_affine_comp_pairwise_46 :
    let rows : Fin 4 → ZMod 46 → ℤ :=
      ![ZMod.grayRowPos seqA46, ZMod.grayRowNeg seqA46,
        ZMod.grayRowPos seqB46, ZMod.grayRowNeg seqB46]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod 46)ˣ) (b : ZMod 46) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod 46, rows u ((a : ZMod 46) * j + b) = sgn * rows v j) := by
  rw [seqA46_def, seqB46_def]
  exact no_affine_comp_pairwise_of_checks (posRowList_length (ℓ := 46) stA46 rfl)
    (negRowList_length (ℓ := 46) stA46 rfl) (posRowList_length (ℓ := 46) stB46 rfl)
    (grayRowPos_seqOfDigits_eq_getD stA46 rfl) (grayRowNeg_seqOfDigits_eq_getD stA46 rfl)
    (grayRowPos_seqOfDigits_eq_getD stB46 rfl) (grayRowNeg_seqOfDigits_eq_getD stB46 rfl)
    rfl rfl rfl rfl rfl rfl

/-- No two distinct negative-support blocks of `(seqA46, seqB46)` are affinely equivalent even
after complementation. -/
theorem no_affine_or_compl_blocks_46 :
    let blocks : Fin 4 → Finset (ZMod 46) :=
      ![Finset.negSupportFinset (ZMod.grayRowPos seqA46),
        Finset.negSupportFinset (ZMod.grayRowNeg seqA46),
        Finset.negSupportFinset (ZMod.grayRowPos seqB46),
        Finset.negSupportFinset (ZMod.grayRowNeg seqB46)]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod 46)ˣ) (b : ZMod 46),
      blocks u ≠ (blocks v).image (fun j ↦ (a : ZMod 46) * j + b) ∧
        blocks u ≠ (blocks v)ᶜ.image (fun j ↦ (a : ZMod 46) * j + b) :=
  no_affine_or_compl_blocks_pairwise_of_checks
    (grayRowPos_seqOfDigits_eq_one_or_neg_one stA46)
    (grayRowNeg_seqOfDigits_eq_one_or_neg_one stA46)
    (grayRowPos_seqOfDigits_eq_one_or_neg_one stB46)
    (grayRowNeg_seqOfDigits_eq_one_or_neg_one stB46)
    no_affine_comp_pairwise_46

/-- At the prime quotient `46 / 2 = 23`, every integer compressed Gray row of `(seqA46, seqB46)`
has multiplier stabilizer `{1, -1}` in `(ZMod 23)ˣ`. -/
theorem quotient_mul_stab_46 :
    let hd : 2 ∣ 46 := by decide
    (∀ a : (ZMod 23)ˣ, (∀ m : ZMod 23,
        ZMod.halfIntCompress hd (ZMod.grayRowPos seqA46) ((a : ZMod 23) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowPos seqA46) m) ↔
        (a : ZMod 23) = 1 ∨ (a : ZMod 23) = -1) ∧
    (∀ a : (ZMod 23)ˣ, (∀ m : ZMod 23,
        ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA46) ((a : ZMod 23) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA46) m) ↔
        (a : ZMod 23) = 1 ∨ (a : ZMod 23) = -1) ∧
    (∀ a : (ZMod 23)ˣ, (∀ m : ZMod 23,
        ZMod.halfIntCompress hd (ZMod.grayRowPos seqB46) ((a : ZMod 23) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowPos seqB46) m) ↔
        (a : ZMod 23) = 1 ∨ (a : ZMod 23) = -1) ∧
    (∀ a : (ZMod 23)ˣ, (∀ m : ZMod 23,
        ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB46) ((a : ZMod 23) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB46) m) ↔
        (a : ZMod 23) = 1 ∨ (a : ZMod 23) = -1) := by
  intro hd
  have hrev := reversible_46
  rw [seqA46_def, seqB46_def] at hrev ⊢
  exact ⟨mul_stab_of_check (p := 23) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stA46 rfl))
      (divisor_compression_int_even hd hrev.1) rfl,
    mul_stab_of_check (p := 23) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stA46 rfl))
      (divisor_compression_int_even hd hrev.2.1) rfl,
    mul_stab_of_check (p := 23) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stB46 rfl))
      (divisor_compression_int_even hd hrev.2.2.1) rfl,
    mul_stab_of_check (p := 23) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stB46 rfl))
      (divisor_compression_int_even hd hrev.2.2.2) rfl⟩

/-- Exact nonzero-residue value multiplicities on `ZMod 23 \ {0}` for all four `2`-compressed
Gray rows of `(seqA46, seqB46)`: `{6, 8, 8}`, `{4, 4, 14}`, `{6, 6, 10}`, and `{4, 4, 14}`. -/
theorem quotient_multiplicities_46 :
    let hd : 2 ∣ 46 := by decide
    let nz : Finset (ZMod 23) := (Finset.univ : Finset (ZMod 23)).erase 0
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowPos seqA46)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowPos seqA46) m = v)) =
      ({6, 8, 8} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA46)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA46) m = v)) =
      ({4, 4, 14} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowPos seqB46)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowPos seqB46) m = v)) =
      ({6, 6, 10} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB46)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB46) m = v)) =
      ({4, 4, 14} : Multiset ℕ) := by
  intro hd nz
  rw [seqA46_def, seqB46_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 2 23 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stA46 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 2 23 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stA46 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 2 23 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stB46 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 2 23 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stB46 rfl))).trans
      (by decide)

/-- None of the four `2`-compressed Gray rows of `(seqA46, seqB46)` on `ZMod 23` has the
one-character form `α + β χ` for any `χ` invariant under `IsSquare` on nonzero residues. -/
theorem quotient_not_one_char_46 :
    let hd : 2 ∣ 46 := by decide
    ∀ (χ : ZMod 23 → ℤ),
      (∀ u v : ZMod 23, u ≠ 0 → v ≠ 0 → (IsSquare u ↔ IsSquare v) → χ u = χ v) →
      ∀ α β : ℚ,
        (¬ ∀ m : ZMod 23, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowPos seqA46) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 23, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA46) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 23, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowPos seqB46) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 23, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB46) m : ℚ) = α + β * (χ m : ℚ)) := by
  intro hd χ hχ α β
  rw [seqA46_def, seqB46_def]
  exact not_one_char_four_rows (d := 2) (ℓ := 46) hd rfl rfl
    1 5 1 7 1 2 1 7 rfl χ hχ α β

end Structure46

/-! ### Structural Audits for Length `52` (`d = 4, p = 13`) -/

section Structure52

/-- Each of the four inverse Gray rows of `(seqA52, seqB52)` has full period `52`. -/
theorem full_period_52 :
    (∀ t : ZMod 52, (∀ j, ZMod.grayRowPos seqA52 (j + t) = ZMod.grayRowPos seqA52 j) → t = 0) ∧
    (∀ t : ZMod 52, (∀ j, ZMod.grayRowNeg seqA52 (j + t) = ZMod.grayRowNeg seqA52 j) → t = 0) ∧
    (∀ t : ZMod 52, (∀ j, ZMod.grayRowPos seqB52 (j + t) = ZMod.grayRowPos seqB52 j) → t = 0) ∧
    (∀ t : ZMod 52, (∀ j, ZMod.grayRowNeg seqB52 (j + t) = ZMod.grayRowNeg seqB52 j) → t = 0) := by
  rw [seqA52_def, seqB52_def]
  exact ⟨full_period_of_checkFullPeriodList (posRowList_length stA52 rfl)
      (grayRowPos_seqOfDigits_eq_getD stA52 rfl) rfl,
    full_period_of_checkFullPeriodList (negRowList_length stA52 rfl)
      (grayRowNeg_seqOfDigits_eq_getD stA52 rfl) rfl,
    full_period_of_checkFullPeriodList (posRowList_length stB52 rfl)
      (grayRowPos_seqOfDigits_eq_getD stB52 rfl) rfl,
    full_period_of_checkFullPeriodList (negRowList_length stB52 rfl)
      (grayRowNeg_seqOfDigits_eq_getD stB52 rfl) rfl⟩

/-- The ordered affine stabilizer of the four-row tuple of `(seqA52, seqB52)` in
`(ZMod 52)ˣ × ZMod 52` is exactly `{(1, 0), (-1, 0)}`. -/
theorem ordered_affine_stab_52 (a : (ZMod 52)ˣ) (b : ZMod 52) :
    ((∀ j, ZMod.grayRowPos seqA52 ((a : ZMod 52) * j + b) = ZMod.grayRowPos seqA52 j) ∧
      (∀ j, ZMod.grayRowNeg seqA52 ((a : ZMod 52) * j + b) = ZMod.grayRowNeg seqA52 j) ∧
      (∀ j, ZMod.grayRowPos seqB52 ((a : ZMod 52) * j + b) = ZMod.grayRowPos seqB52 j) ∧
      (∀ j, ZMod.grayRowNeg seqB52 ((a : ZMod 52) * j + b) = ZMod.grayRowNeg seqB52 j)) ↔
      (((a : ZMod 52) = 1 ∧ b = 0) ∨ ((a : ZMod 52) = -1 ∧ b = 0)) := by
  have hrev := reversible_52
  rw [seqA52_def, seqB52_def] at hrev ⊢
  exact ordered_affine_stab_of_check (ℓ := 52) (by decide)
    (posRowList_length (ℓ := 52) stA52 rfl)
    (grayRowPos_seqOfDigits_eq_getD (ℓ := 52) stA52 rfl)
    (grayRowNeg_seqOfDigits_eq_getD (ℓ := 52) stA52 rfl)
    (grayRowPos_seqOfDigits_eq_getD (ℓ := 52) stB52 rfl)
    (grayRowNeg_seqOfDigits_eq_getD (ℓ := 52) stB52 rfl)
    hrev.1 hrev.2.1 hrev.2.2.1 hrev.2.2.2 rfl a b

/-- No two distinct Gray rows among the four rows of `(seqA52, seqB52)` are affinely equivalent
even up to sign complementation. -/
theorem no_affine_comp_pairwise_52 :
    let rows : Fin 4 → ZMod 52 → ℤ :=
      ![ZMod.grayRowPos seqA52, ZMod.grayRowNeg seqA52,
        ZMod.grayRowPos seqB52, ZMod.grayRowNeg seqB52]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod 52)ˣ) (b : ZMod 52) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod 52, rows u ((a : ZMod 52) * j + b) = sgn * rows v j) := by
  rw [seqA52_def, seqB52_def]
  exact no_affine_comp_pairwise_of_checks (posRowList_length (ℓ := 52) stA52 rfl)
    (negRowList_length (ℓ := 52) stA52 rfl) (posRowList_length (ℓ := 52) stB52 rfl)
    (grayRowPos_seqOfDigits_eq_getD stA52 rfl) (grayRowNeg_seqOfDigits_eq_getD stA52 rfl)
    (grayRowPos_seqOfDigits_eq_getD stB52 rfl) (grayRowNeg_seqOfDigits_eq_getD stB52 rfl)
    rfl rfl rfl rfl rfl rfl

/-- No two distinct negative-support blocks of `(seqA52, seqB52)` are affinely equivalent even
after complementation. -/
theorem no_affine_or_compl_blocks_52 :
    let blocks : Fin 4 → Finset (ZMod 52) :=
      ![Finset.negSupportFinset (ZMod.grayRowPos seqA52),
        Finset.negSupportFinset (ZMod.grayRowNeg seqA52),
        Finset.negSupportFinset (ZMod.grayRowPos seqB52),
        Finset.negSupportFinset (ZMod.grayRowNeg seqB52)]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod 52)ˣ) (b : ZMod 52),
      blocks u ≠ (blocks v).image (fun j ↦ (a : ZMod 52) * j + b) ∧
        blocks u ≠ (blocks v)ᶜ.image (fun j ↦ (a : ZMod 52) * j + b) :=
  no_affine_or_compl_blocks_pairwise_of_checks
    (grayRowPos_seqOfDigits_eq_one_or_neg_one stA52)
    (grayRowNeg_seqOfDigits_eq_one_or_neg_one stA52)
    (grayRowPos_seqOfDigits_eq_one_or_neg_one stB52)
    (grayRowNeg_seqOfDigits_eq_one_or_neg_one stB52)
    no_affine_comp_pairwise_52

/-- At the prime quotient `52 / 4 = 13`, every integer compressed Gray row of `(seqA52, seqB52)`
has multiplier stabilizer `{1, -1}` in `(ZMod 13)ˣ`. -/
theorem quotient_mul_stab_52 :
    let hd : 4 ∣ 52 := by decide
    (∀ a : (ZMod 13)ˣ, (∀ m : ZMod 13,
        ZMod.halfIntCompress hd (ZMod.grayRowPos seqA52) ((a : ZMod 13) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowPos seqA52) m) ↔
        (a : ZMod 13) = 1 ∨ (a : ZMod 13) = -1) ∧
    (∀ a : (ZMod 13)ˣ, (∀ m : ZMod 13,
        ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA52) ((a : ZMod 13) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA52) m) ↔
        (a : ZMod 13) = 1 ∨ (a : ZMod 13) = -1) ∧
    (∀ a : (ZMod 13)ˣ, (∀ m : ZMod 13,
        ZMod.halfIntCompress hd (ZMod.grayRowPos seqB52) ((a : ZMod 13) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowPos seqB52) m) ↔
        (a : ZMod 13) = 1 ∨ (a : ZMod 13) = -1) ∧
    (∀ a : (ZMod 13)ˣ, (∀ m : ZMod 13,
        ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB52) ((a : ZMod 13) * m) =
          ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB52) m) ↔
        (a : ZMod 13) = 1 ∨ (a : ZMod 13) = -1) := by
  intro hd
  have hrev := reversible_52
  rw [seqA52_def, seqB52_def] at hrev ⊢
  exact ⟨mul_stab_of_check (p := 13) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stA52 rfl))
      (divisor_compression_int_even hd hrev.1) rfl,
    mul_stab_of_check (p := 13) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stA52 rfl))
      (divisor_compression_int_even hd hrev.2.1) rfl,
    mul_stab_of_check (p := 13) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stB52 rfl))
      (divisor_compression_int_even hd hrev.2.2.1) rfl,
    mul_stab_of_check (p := 13) (by decide)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stB52 rfl))
      (divisor_compression_int_even hd hrev.2.2.2) rfl⟩

/-- Exact nonzero-residue value multiplicities on `ZMod 13 \ {0}` for all four `4`-compressed
Gray rows of `(seqA52, seqB52)`: `{2, 2, 2, 6}`, `{2, 10}`, `{2, 2, 2, 6}`, and `{4, 4, 4}`. -/
theorem quotient_multiplicities_52 :
    let hd : 4 ∣ 52 := by decide
    let nz : Finset (ZMod 13) := (Finset.univ : Finset (ZMod 13)).erase 0
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowPos seqA52)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowPos seqA52) m = v)) =
      ({2, 2, 2, 6} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA52)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA52) m = v)) =
      ({2, 10} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowPos seqB52)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowPos seqB52) m = v)) =
      ({2, 2, 2, 6} : Multiset ℕ) ∧
    ((Finset.image (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB52)) nz).val.map
        fun v ↦ #(nz.filter fun m ↦ ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB52) m = v)) =
      ({4, 4, 4} : Multiset ℕ) := by
  intro hd nz
  rw [seqA52_def, seqB52_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 4 13 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stA52 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 4 13 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stA52 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 4 13 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowPos_seqOfDigits_eq_getD stB52 rfl))).trans
      (by decide)
  · exact (multiset_nonzero_counts_of_list (by decide) (compRowList_length 4 13 _)
      (halfIntCompress_eq_compRowList_getD hd (grayRowNeg_seqOfDigits_eq_getD stB52 rfl))).trans
      (by decide)

/-- None of the four `4`-compressed Gray rows of `(seqA52, seqB52)` on `ZMod 13` has the
one-character form `α + β χ` for any `χ` invariant under `IsSquare` on nonzero residues. -/
theorem quotient_not_one_char_52 :
    let hd : 4 ∣ 52 := by decide
    ∀ (χ : ZMod 13 → ℤ),
      (∀ u v : ZMod 13, u ≠ 0 → v ≠ 0 → (IsSquare u ↔ IsSquare v) → χ u = χ v) →
      ∀ α β : ℚ,
        (¬ ∀ m : ZMod 13, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowPos seqA52) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 13, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqA52) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 13, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowPos seqB52) m : ℚ) = α + β * (χ m : ℚ)) ∧
        (¬ ∀ m : ZMod 13, m ≠ 0 →
          (ZMod.halfIntCompress hd (ZMod.grayRowNeg seqB52) m : ℚ) = α + β * (χ m : ℚ)) := by
  intro hd χ hχ α β
  rw [seqA52_def, seqB52_def]
  exact not_one_char_four_rows (d := 4) (ℓ := 52) hd rfl rfl
    1 2 2 3 1 4 1 4 rfl χ hχ α β

end Structure52

end Papers.arxiv_2609_04589
