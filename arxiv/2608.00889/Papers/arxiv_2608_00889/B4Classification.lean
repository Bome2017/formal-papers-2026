module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sakunkoo, Annabella Sakunkoo, Dana
   Paquin, "Collinear Interior Lattice Points in Triangles Satisfying $B(T)\in\{4,5\}$",
   arXiv:2608.00889, https://arxiv.org/abs/2608.00889. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.AlderTotient
public import Papers.arxiv_2608_00889.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Non-Collinearity Criterion, Alder's Totient Link, and $B(T) = 4$ Classification

Non-collinearity criterion for canonical $B(T) = 4$ lattice triangles, properties of Alder's
$(m, 2)$-totient function, exact counting link to valid parameters $3 \le a \le k$, and exclusion
of all $B4$-collinear integers $k \ge 4$ with $k \neq 5$:

1. **Vertical-line non-collinearity criterion**: counts the interior lattice points of
   `(0, 0), (1, 0), (a, 2k + 2)` on the vertical line $x = 1$, equates the count with both
   $\lfloor (2k + 1) / a \rfloor$ and $\lceil (2k + 2) / a \rceil - 1$, establishes the bounds
   $2 \le \lfloor (2k + 1) / a \rfloor \le k - 1$ for $4 \le k$ and $3 \le a \le k$, and deduces
   non-collinearity whenever a valid $a \in [3, k]$ exists
   (`Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_of_isValidB4`,
   `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_exists_validB4`).
2. **Alder's $(m, 2)$-totient properties**: bridges multiplicativity and the prime-power formula
   to `PaperLib.NumberTheory.ArithmeticFunction.AlderTotient`
   (`Papers.arxiv_2608_00889.alderTwoTotient_isMultiplicative`,
   `Papers.arxiv_2608_00889.alderTwoTotient_prime_pow_formula`) and verifies the odd-prime
   congruence equivalence clarifying a minor proof-step typo
   (`Papers.arxiv_2608_00889.alderTwoTotient_proof_congruence_note`).
3. **Link to $B4$-collinearity and $k \ge 6$ exclusion**: constructs an explicit bijection proving
   that the number of valid $a \in [3, k]$ equals `Nat.alderTwoTotient (k + 1) - 1`
   (`Papers.arxiv_2608_00889.card_validB4_Icc_eq_alderTwoTotient_sub_one`), characterizes when
   such a parameter exists for $k \ge 4$
   (`Papers.arxiv_2608_00889.exists_validB4_Icc_iff_one_lt_alderTwoTotient`), proves
   `Nat.alderTwoTotient (k + 1) = 1 ↔ k = 5` for $k \ge 4$
   (`Papers.arxiv_2608_00889.alderTwoTotient_succ_eq_one_iff`), and concludes that no $k \ge 4$
   with $k \neq 5$ (in particular $k \ge 6$) is $B4$-collinear
   (`Papers.arxiv_2608_00889.not_isBnCollinear_four_of_ge_four_ne_five`,
   `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_six_le`).

## Main declarations

* `Papers.arxiv_2608_00889.ncard_interior_canonical_b4_on_vertical_line`,
  `Papers.arxiv_2608_00889.intDiv_eq_floor_b4`,
  `Papers.arxiv_2608_00889.intDiv_eq_ceil_sub_one_b4`,
  `Papers.arxiv_2608_00889.div_eq_toNat_floor_b4`,
  `Papers.arxiv_2608_00889.div_eq_toNat_ceil_sub_one_b4`,
  `Papers.arxiv_2608_00889.two_le_div_of_le`,
  `Papers.arxiv_2608_00889.div_le_sub_one_of_three_le`,
  `Papers.arxiv_2608_00889.vertical_line_count_bounds`,
  `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_of_isValidB4`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_exists_validB4`.
* `Papers.arxiv_2608_00889.alderTwoTotient_isMultiplicative`,
  `Papers.arxiv_2608_00889.alderTwoTotient_prime_pow_formula`,
  `Papers.arxiv_2608_00889.alderTwoTotient_proof_congruence_note`.
* `Papers.arxiv_2608_00889.instDecidableIsValidB4`,
  `Papers.arxiv_2608_00889.card_validB4_Icc_eq_alderTwoTotient_sub_one`,
  `Papers.arxiv_2608_00889.exists_validB4_Icc_iff_one_lt_alderTwoTotient`,
  `Papers.arxiv_2608_00889.alderTwoTotient_succ_eq_one_iff`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_ge_four_ne_five`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_six_le`.

## Source correspondence

* `main.tex` (Sections 3–4):
  - Theorem 9 (Section 3, `main.tex:268–289`):
    `Papers.arxiv_2608_00889.ncard_interior_canonical_b4_on_vertical_line`,
    `Papers.arxiv_2608_00889.intDiv_eq_floor_b4`,
    `Papers.arxiv_2608_00889.intDiv_eq_ceil_sub_one_b4`,
    `Papers.arxiv_2608_00889.div_eq_toNat_floor_b4`,
    `Papers.arxiv_2608_00889.div_eq_toNat_ceil_sub_one_b4`,
    `Papers.arxiv_2608_00889.two_le_div_of_le`,
    `Papers.arxiv_2608_00889.div_le_sub_one_of_three_le`,
    `Papers.arxiv_2608_00889.vertical_line_count_bounds`,
    `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_of_isValidB4`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_exists_validB4`.
  - Section 3.1, Lemmas 10–11 (`main.tex:293–315`):
    `Papers.arxiv_2608_00889.alderTwoTotient_isMultiplicative`,
    `Papers.arxiv_2608_00889.alderTwoTotient_prime_pow_formula`,
    `Papers.arxiv_2608_00889.alderTwoTotient_proof_congruence_note`.
  - Theorem 12 (Section 3.2, `main.tex:321–340`):
    `Papers.arxiv_2608_00889.card_validB4_Icc_eq_alderTwoTotient_sub_one`,
    `Papers.arxiv_2608_00889.exists_validB4_Icc_iff_one_lt_alderTwoTotient`.
  - Theorem 13 and Section 4 (`main.tex:344–372`):
    `Papers.arxiv_2608_00889.alderTwoTotient_succ_eq_one_iff`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_ge_four_ne_five`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_six_le`.
-/

@[expose] public section

open Set Polygon

namespace Papers.arxiv_2608_00889

/-! ### Section 3: A Non-Collinearity Criterion for $B(T) = 4$ -/

section NonCollinearityCriterion

/-- Number of interior lattice points of the canonical triangle `(0, 0), (1, 0), (a, 2 * k + 2)`
lying on the vertical line `x = 1`, for `2 ≤ a`. -/
theorem ncard_interior_canonical_b4_on_vertical_line (k : ℕ) {a : ℤ} (ha : 2 ≤ a) :
    (latticePoints
        (interior (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)).closedInterior) ∩
      {z : Fin 2 → ℤ | z 0 = 1}).ncard =
      (2 * k + 1) / a.natAbs := by
  let q : ℕ := (2 * k + 1) / a.natAbs
  let f : ℕ → Fin 2 → ℤ := fun m ↦ ![(1 : ℤ), (m : ℤ)]
  have ha_abs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
  have ha_pos : 0 < a.natAbs := by omega
  have hset :
      latticePoints
          (interior (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)).closedInterior) ∩
        {z : Fin 2 → ℤ | z 0 = 1} =
      f '' (↑(Finset.Icc 1 q) : Set ℕ) := by
    ext z
    simp only [mem_inter_iff, mem_interior_canonicalLatticeTriangle_vec_iff, mem_ofPred_eq,
      mem_image, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hz1, h1, _⟩, hz0⟩
      refine ⟨(z 1).toNat, ⟨by omega, ?_⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le ha_pos]
        have hm : ((z 1).toNat : ℤ) = z 1 := Int.toNat_of_nonneg (by omega)
        have hmul : (a.natAbs : ℤ) * ((z 1).toNat : ℤ) ≤ 2 * (k : ℤ) + 1 := by
          rw [ha_abs, hm]; rw [hz0, mul_one] at h1; omega
        have hmul_n : a.natAbs * (z 1).toNat ≤ 2 * k + 1 := by exact_mod_cast hmul
        rw [mul_comm]; exact hmul_n
      · ext i; fin_cases i
        · simp [f, hz0]
        · simp [f, Int.toNat_of_nonneg (by omega : 0 ≤ z 1)]
    · rintro ⟨m, ⟨hm1, hmq⟩, rfl⟩
      have hmul : m * a.natAbs ≤ 2 * k + 1 := (Nat.le_div_iff_mul_le ha_pos).mp hmq
      have hmul_z : a * (m : ℤ) ≤ 2 * (k : ℤ) + 1 := by
        rw [← ha_abs]; exact_mod_cast (by rw [mul_comm]; exact hmul)
      have hpos_m : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm1
      have hpos_prod : 0 < (a - 1) * (m : ℤ) := mul_pos (by omega) hpos_m
      refine ⟨⟨hpos_m, ?_, ?_⟩, rfl⟩ <;>
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] <;> omega
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    have h1 := congrFun h 1
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact Int.ofNat.inj h1
  rw [hset, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- The integer division `(2 * k + 1) / a.natAbs` equals `Int.floor ((2 * k + 1) / a)` for
`1 ≤ a`. -/
theorem intDiv_eq_floor_b4 (k : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    (((2 * k + 1) / a.natAbs : ℕ) : ℤ) = Int.floor ((2 * (k : ℝ) + 1) / (a : ℝ)) := by
  have ha_abs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
  have ha_pos : 0 < a.natAbs := by omega
  have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < a)
  let q : ℕ := (2 * k + 1) / a.natAbs
  have hle_n : q * a.natAbs ≤ 2 * k + 1 := Nat.div_mul_le_self (2 * k + 1) a.natAbs
  have hlt_n : 2 * k + 1 < (q + 1) * a.natAbs :=
    (Nat.lt_mul_div_succ (2 * k + 1) ha_pos).trans_eq (mul_comm _ _)
  have hle_r : ((q : ℤ) : ℝ) * (a : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    rw [← ha_abs]; exact_mod_cast hle_n
  have hlt_r : 2 * (k : ℝ) + 1 < (((q : ℤ) + 1 : ℤ) : ℝ) * (a : ℝ) := by
    rw [← ha_abs]; exact_mod_cast hlt_n
  symm
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ ha_real).mpr hle_r, (div_lt_iff₀ ha_real).mpr (by exact_mod_cast hlt_r)⟩

/-- The integer division `(2 * k + 1) / a.natAbs` equals `Int.ceil ((2 * k + 2) / a) - 1` for
`1 ≤ a`. -/
theorem intDiv_eq_ceil_sub_one_b4 (k : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    (((2 * k + 1) / a.natAbs : ℕ) : ℤ) = Int.ceil ((2 * (k : ℝ) + 2) / (a : ℝ)) - 1 := by
  have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < a)
  let m : ℤ := Int.floor ((2 * (k : ℝ) + 1) / (a : ℝ))
  have hm := Int.floor_eq_iff.mp (rfl : m = Int.floor ((2 * (k : ℝ) + 1) / (a : ℝ)))
  have hle_z : m * a ≤ 2 * (k : ℤ) + 1 := by exact_mod_cast (le_div_iff₀ ha_real).mp hm.1
  have hlt_r : 2 * (k : ℝ) + 1 < ((m + 1 : ℤ) : ℝ) * (a : ℝ) := by
    push_cast; exact (div_lt_iff₀ ha_real).mp hm.2
  have hlt_z : 2 * (k : ℤ) + 1 < (m + 1) * a := by exact_mod_cast hlt_r
  have hlt_b : (m : ℝ) * (a : ℝ) < 2 * (k : ℝ) + 2 := by
    exact_mod_cast (by omega : m * a < 2 * (k : ℤ) + 2)
  have hle_b : 2 * (k : ℝ) + 2 ≤ ((m + 1 : ℤ) : ℝ) * (a : ℝ) := by
    exact_mod_cast (by omega : 2 * (k : ℤ) + 2 ≤ (m + 1) * a)
  have hceil : Int.ceil ((2 * (k : ℝ) + 2) / (a : ℝ)) = m + 1 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, (div_le_iff₀ ha_real).mpr hle_b⟩
    rw [show (((m + 1 : ℤ) : ℝ) - 1) = (m : ℝ) by push_cast; ring]
    exact (lt_div_iff₀ ha_real).mpr hlt_b
  rw [intDiv_eq_floor_b4 k ha, hceil]
  change m = m + 1 - 1
  omega

/-- Natural-number `.toNat` floor equality `(2 * k + 1) / a.natAbs = ⌊(2k + 1) / a⌋.toNat` for
`1 ≤ a`. -/
theorem div_eq_toNat_floor_b4 (k : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    (2 * k + 1) / a.natAbs = (Int.floor ((2 * (k : ℝ) + 1) / (a : ℝ))).toNat := by
  have h := congrArg Int.toNat (intDiv_eq_floor_b4 k ha)
  rwa [Int.toNat_natCast] at h

/-- Natural-number `.toNat` ceiling equality `(2 * k + 1) / a.natAbs = (⌈(2k + 2) / a⌉ - 1).toNat`
for `1 ≤ a`. -/
theorem div_eq_toNat_ceil_sub_one_b4 (k : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    (2 * k + 1) / a.natAbs = (Int.ceil ((2 * (k : ℝ) + 2) / (a : ℝ)) - 1).toNat := by
  have h := congrArg Int.toNat (intDiv_eq_ceil_sub_one_b4 k ha)
  rwa [Int.toNat_natCast] at h

/-- Lower bound `2 ≤ (2 * k + 1) / a.natAbs` whenever `1 ≤ a` and `a ≤ k`. -/
theorem two_le_div_of_le {k : ℕ} {a : ℤ} (ha : 1 ≤ a) (hak : a ≤ k) :
    2 ≤ (2 * k + 1) / a.natAbs := by
  have ha_pos : 0 < a.natAbs := by omega
  rw [Nat.le_div_iff_mul_le ha_pos]
  omega

/-- Upper bound `(2 * k + 1) / a.natAbs ≤ k - 1` whenever `2 ≤ k` and `3 ≤ a`. -/
theorem div_le_sub_one_of_three_le {k : ℕ} (hk : 2 ≤ k) {a : ℤ} (ha3 : 3 ≤ a) :
    (2 * k + 1) / a.natAbs ≤ k - 1 := by
  have ha_pos : 0 < a.natAbs := by omega
  have ha_ge : 3 ≤ a.natAbs := by omega
  have hlt : (2 * k + 1) / a.natAbs < k := by
    rw [Nat.div_lt_iff_lt_mul ha_pos]
    calc
      2 * k + 1 < 3 * k := by omega
      _ ≤ a.natAbs * k := Nat.mul_le_mul_right k ha_ge
      _ = k * a.natAbs := mul_comm _ _
  omega

/-- Combined vertical-line count bounds `2 ≤ (2 * k + 1) / a.natAbs ≤ k - 1` for `4 ≤ k` and
`3 ≤ a ≤ k`. -/
theorem vertical_line_count_bounds {k : ℕ} (hk : 4 ≤ k) {a : ℤ} (ha3 : 3 ≤ a) (hak : a ≤ k) :
    2 ≤ (2 * k + 1) / a.natAbs ∧ (2 * k + 1) / a.natAbs ≤ k - 1 :=
  ⟨two_le_div_of_le (by omega) hak, div_le_sub_one_of_three_le (by omega) ha3⟩

/-- If `4 ≤ k` and `3 ≤ a ≤ k` is valid for `B(T) = 4`, then the interior lattice points of the
canonical triangle `(0, 0), (1, 0), (a, 2 * k + 2)` are not collinear. -/
theorem not_areInteriorLatticePointsCollinear_of_isValidB4 {k : ℕ} (hk : 4 ≤ k)
    {a : ℤ} (ha3 : 3 ≤ a) (hak : a ≤ k) (hvalid : IsValidB4 a k) :
    ¬ AreInteriorLatticePointsCollinear
      (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)) := by
  let T := canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)
  let I : Set (Fin 2 → ℤ) := latticePoints (interior T.closedInterior)
  let V : Set (Fin 2 → ℤ) := I ∩ {z : Fin 2 → ℤ | z 0 = 1}
  have hp1 : ![1, 1] ∈ I :=
    (mem_interior_canonicalLatticeTriangle_iff a (2 * (k : ℤ) + 2) (by omega) 1 1).mpr (by omega)
  have hp2 : ![1, 2] ∈ I :=
    (mem_interior_canonicalLatticeTriangle_iff a (2 * (k : ℤ) + 2) (by omega) 1 2).mpr (by omega)
  have hbdd : Bornology.IsBounded (interior T.closedInterior) := by
    rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior]
    exact T.toPolygon.isBounded_hull.subset interior_subset
  have hV_fin : V.Finite := (finite_latticePoints_of_isBounded hbdd).subset inter_subset_left
  have hI_card : I.ncard = k := by
    have hcnt := interiorLatticeCount_canonical_b4_of_isValidB4 hvalid
    rwa [interiorLatticeCount_def] at hcnt
  have hV_card : V.ncard = (2 * k + 1) / a.natAbs :=
    ncard_interior_canonical_b4_on_vertical_line k (by omega)
  have hV_lt : V.ncard < I.ncard := by
    have hbound := (vertical_line_count_bounds hk ha3 hak).2
    omega
  have hnot_sub : ¬ I ⊆ V := fun hsub ↦
    not_lt_of_ge (Set.ncard_le_ncard hsub hV_fin) hV_lt
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z, hzI, hz_notV⟩ := hnot_sub
  have hz0 : z 0 ≠ 1 := fun hz0_eq ↦ hz_notV ⟨hzI, hz0_eq⟩
  have hdet : intDet2 ((![1, 2] : Fin 2 → ℤ) - ![1, 1]) (z - ![1, 1]) ≠ 0 := by
    simp only [intDet2_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  exact not_areInteriorLatticePointsCollinear_of_intDet2_ne_zero hp1 hp2 hzI hdet

/-- For `4 ≤ k`, the existence of a valid `a` with `3 ≤ a ≤ k` implies that `k` is not
`B4`-collinear. -/
theorem not_isBnCollinear_four_of_exists_validB4 {k : ℕ} (hk : 4 ≤ k)
    (hex : ∃ a : ℤ, 3 ≤ a ∧ a ≤ k ∧ IsValidB4 a k) : ¬ IsBnCollinear 4 k := by
  intro hcol
  obtain ⟨a, ha3, hak, hvalid⟩ := hex
  have hcanon := (isBnCollinear_four_iff_forall_isValidB4 (by omega)).mp hcol a hvalid
  exact not_areInteriorLatticePointsCollinear_of_isValidB4 hk ha3 hak hvalid hcanon

end NonCollinearityCriterion

/-! ### Section 3.1: Alder's $(m, 2)$-Totient Properties -/

section AlderTotientLinks

/-- `ArithmeticFunction.alderTwoTotient` is multiplicative. -/
theorem alderTwoTotient_isMultiplicative :
    ArithmeticFunction.alderTwoTotient.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_alderTwoTotient

/-- Prime-power closed form for `Nat.alderTwoTotient`: `p ^ (c - 1)` when `p = 2` and
`(p - 2) * p ^ (c - 1)` when `p ≠ 2`, for prime `p` and `0 < c`. -/
theorem alderTwoTotient_prime_pow_formula {p c : ℕ} (hp : p.Prime) (hc : 0 < c) :
    Nat.alderTwoTotient (p ^ c) =
      if p = 2 then p ^ (c - 1) else (p - 2) * p ^ (c - 1) := by
  rw [Nat.alderTwoTotient_prime_pow hp hc]
  split_ifs with hp2
  · subst hp2; rfl
  · rfl

/-- Over `ZMod p` for an odd prime `p ≠ 2`, `2 * r + 1 = 1` holds iff `r = 0`, whereas
`2 * r + 1 = 0` holds iff `r = -(2⁻¹)`. -/
theorem alderTwoTotient_proof_congruence_note {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : ZMod p) :
    ((2 : ZMod p) * r + 1 = 1 ↔ r = 0) ∧
      ((2 : ZMod p) * r + 1 = 0 ↔ r = -((2 : ZMod p)⁻¹)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    rw [ZMod.natCast_eq_zero_iff] at hcast
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hcast |>.resolve_left hp.ne_one)
  constructor
  · constructor
    · intro h
      have hmul : (2 : ZMod p) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left h2_ne
    · intro hr; rw [hr, mul_zero, zero_add]
  · constructor
    · intro h
      have hmul : (2 : ZMod p) * r = -1 := eq_neg_of_add_eq_zero_left h
      calc
        r = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * r) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
        _ = (2 : ZMod p)⁻¹ * (-1) := by rw [hmul]
        _ = -((2 : ZMod p)⁻¹) := by ring
    · intro hr
      rw [hr, mul_neg, mul_inv_cancel₀ h2_ne, neg_add_cancel]

end AlderTotientLinks

/-! ### Section 3.2 and 4: Link to `IsValidB4` and $B(T) = 4$ Classification -/

section B4LinkAndClassification

/-- Computable `Decidable` instance for `Papers.arxiv_2608_00889.IsValidB4`. -/
instance instDecidableIsValidB4 (a : ℤ) (k : ℕ) : Decidable (IsValidB4 a k) :=
  decidable_of_iff' _ isValidB4_iff

private lemma coprime_succ_self (k : ℕ) : Nat.Coprime k (k + 1) :=
  Nat.coprime_of_dvd fun _ hp h1 h2 ↦ hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)

private lemma coprime_two_mul_add_one_succ (k : ℕ) : Nat.Coprime (2 * k + 1) (k + 1) :=
  Nat.coprime_of_dvd fun _ hp h1 h2 ↦
    hp.not_dvd_one ((Nat.dvd_add_right h1).mp (by
      simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using h2.mul_left 2))

private lemma validB4_odd_iff {k r : ℕ} :
    IsValidB4 (2 * (r : ℤ) + 1) k ↔
      Nat.Coprime r (k + 1) ∧ Nat.Coprime (2 * r + 1) (k + 1) := by
  rw [isValidB4_iff]
  have hb : (2 * (k : ℤ) + 2) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
  have ha_sub : (2 * (r : ℤ) + 1) - 1 = ((2 * r : ℕ) : ℤ) := by push_cast; ring
  have ha_nat : (2 * (r : ℤ) + 1) = ((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hb, ha_sub, ha_nat, Int.gcd_natCast_natCast, Int.gcd_natCast_natCast]
  have hg1 : Nat.gcd (2 * r + 1) (2 * (k + 1)) = 1 ↔ Nat.Coprime (2 * r + 1) (k + 1) := by
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_right]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.coprime_two_right.mpr ⟨r, rfl⟩, h⟩⟩
  have hg2 : Nat.gcd (2 * r) (2 * (k + 1)) = 2 ↔ Nat.Coprime r (k + 1) := by
    rw [Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one]; omega
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exact ⟨hg2.mp h2, hg1.mp h1⟩
    · have hdvd := Nat.gcd_dvd_left (2 * r + 1) (2 * (k + 1))
      rw [h1] at hdvd
      omega
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨hg1.mpr h2, hg2.mpr h1⟩

private lemma validB4_even_iff {k r : ℕ} (hr : r ≤ k + 1) :
    IsValidB4 (2 * ((k + 1 - r : ℕ) : ℤ)) k ↔
      Nat.Coprime r (k + 1) ∧ Nat.Coprime (2 * r + 1) (k + 1) := by
  let r' : ℕ := k + 1 - r
  rw [isValidB4_iff]
  have hb : (2 * (k : ℤ) + 2) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
  have hodd_not_two : ¬ Int.gcd (2 * (r' : ℤ) - 1) (2 * (k : ℤ) + 2) = 2 := by
    intro h2
    have hdvd : (2 : ℤ) ∣ 2 * (r' : ℤ) - 1 := by
      simpa [h2] using Int.gcd_dvd_left (2 * (r' : ℤ) - 1) (2 * (k : ℤ) + 2)
    omega
  have ha_gcd : Int.gcd (2 * (r' : ℤ)) (2 * (k : ℤ) + 2) = 2 * Nat.gcd r' (k + 1) := by
    rw [hb, show (2 * (r' : ℤ)) = ((2 * r' : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast, Nat.gcd_mul_left]
  have hr_gcd : Nat.gcd r' (k + 1) = Nat.gcd r (k + 1) := by
    have hz : (r' : ℤ) = -(r : ℤ) + ((k + 1 : ℕ) : ℤ) * 1 := by omega
    rw [← Int.gcd_natCast_natCast r' (k + 1), ← Int.gcd_natCast_natCast r (k + 1), hz,
      Int.gcd_add_mul_left_left, Int.neg_gcd]
  have ha_sub_gcd : Int.gcd (2 * (r' : ℤ) - 1) (2 * (k : ℤ) + 2) =
      Nat.gcd (2 * r + 1) (k + 1) := by
    have hz : 2 * (r' : ℤ) - 1 =
        -((2 * r + 1 : ℕ) : ℤ) + ((2 * (k + 1) : ℕ) : ℤ) * 1 := by omega
    rw [hb, hz, Int.gcd_add_mul_left_left, Int.neg_gcd, Int.gcd_natCast_natCast]
    have hcop2 : Nat.Coprime (2 * r + 1) 2 := Nat.coprime_two_right.mpr ⟨r, rfl⟩
    refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2))
    exact (hcop2.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left
      (Nat.gcd_dvd_right _ _)
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
    · exact False.elim (hodd_not_two h2)
    · rw [ha_gcd, hr_gcd] at h1; rw [ha_sub_gcd] at h2
      exact ⟨Nat.coprime_iff_gcd_eq_one.mpr (by omega), Nat.coprime_iff_gcd_eq_one.mpr h2⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨?_, ?_⟩
    · rw [ha_gcd, hr_gcd, Nat.coprime_iff_gcd_eq_one.mp h1]
    · rw [ha_sub_gcd, Nat.coprime_iff_gcd_eq_one.mp h2]

private lemma card_validB4_Icc_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ((Finset.Icc (3 : ℤ) k).filter fun a ↦ IsValidB4 a k).card =
      Nat.alderTwoTotient (k + 1) - 1 := by
  let S : Finset ℤ := (Finset.Icc (3 : ℤ) k).filter fun a ↦ IsValidB4 a k
  let G : Finset ℕ :=
    (Finset.range (k + 1)).filter fun r ↦ Nat.Coprime r (k + 1) ∧ Nat.Coprime (2 * r + 1) (k + 1)
  let T : Finset ℕ := G.erase k
  have hkG : k ∈ G := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), coprime_succ_self k,
      coprime_two_mul_add_one_succ k⟩
  have hT_card : T.card = Nat.alderTwoTotient (k + 1) - 1 := by
    rw [Finset.card_erase_of_mem hkG, Nat.alderTwoTotient_def]
  let toFun : ℤ → ℕ := fun a ↦
    if a % 2 = 1 then ((a - 1) / 2).toNat else k + 1 - (a / 2).toNat
  let invFun : ℕ → ℤ := fun r ↦
    if 2 * r + 1 ≤ k then 2 * (r : ℤ) + 1 else 2 * ((k + 1 - r : ℕ) : ℤ)
  have hmem_T : ∀ a ∈ S, toFun a ∈ T := by
    intro a haS
    obtain ⟨haIcc, haValid⟩ := Finset.mem_filter.mp haS
    obtain ⟨ha3, hak⟩ := Finset.mem_Icc.mp haIcc
    rcases Int.emod_two_eq_zero_or_one a with ha_even | ha_odd
    · have ha_ne1 : a % 2 ≠ 1 := by omega
      let r : ℕ := k + 1 - (a / 2).toNat
      have ha_eq : a = 2 * ((k + 1 - r : ℕ) : ℤ) := by omega
      have hcop := (validB4_even_iff (by omega : r ≤ k + 1)).mp (ha_eq ▸ haValid)
      rw [show toFun a = r by simp [toFun, ha_ne1, r]]
      exact Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩⟩
    · let r : ℕ := ((a - 1) / 2).toNat
      have ha_eq : a = 2 * (r : ℤ) + 1 := by omega
      have hcop := validB4_odd_iff.mp (ha_eq ▸ haValid)
      rw [show toFun a = r by simp [toFun, ha_odd, r]]
      exact Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩⟩
  have hmem_S : ∀ r ∈ T, invFun r ∈ S := by
    intro r hrT
    obtain ⟨hr_ne_k, hrG⟩ := Finset.mem_erase.mp hrT
    obtain ⟨hr_range, hcop1, hcop2⟩ := Finset.mem_filter.mp hrG
    have hr_lt_k : r < k :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range)) hr_ne_k
    have hr_ne0 : r ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hcop1; omega
    by_cases hle : 2 * r + 1 ≤ k
    · simp only [invFun, hle, ↓reduceIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        validB4_odd_iff.mpr ⟨hcop1, hcop2⟩⟩
    · have h2r_ne_k : 2 * r ≠ k := fun heq ↦ by
        have hbad : 2 * r + 1 = k + 1 := by omega
        rw [hbad, Nat.coprime_self] at hcop2; omega
      have h2r_ne_succ : 2 * r ≠ k + 1 := fun heq ↦ by
        have hr1 : r = 1 := Nat.eq_one_of_dvd_coprimes hcop1 (dvd_refl r) ⟨2, by omega⟩
        omega
      simp only [invFun, hle, ↓reduceIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        (validB4_even_iff (by omega : r ≤ k + 1)).mpr ⟨hcop1, hcop2⟩⟩
  have hleft : ∀ a ∈ S, invFun (toFun a) = a := by
    intro a haS
    obtain ⟨ha3, hak⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1
    rcases Int.emod_two_eq_zero_or_one a with ha_even | ha_odd
    · have ha_ne1 : a % 2 ≠ 1 := by omega
      have hnot : ¬ 2 * (k + 1 - (a / 2).toNat) + 1 ≤ k := by omega
      simp only [toFun, ha_ne1, ↓reduceIte, invFun, hnot]; omega
    · have hle : 2 * ((a - 1) / 2).toNat + 1 ≤ k := by omega
      simp only [toFun, ha_odd, ↓reduceIte, invFun, hle]; omega
  have hright : ∀ r ∈ T, toFun (invFun r) = r := by
    intro r hrT
    obtain ⟨hr_ne_k, hrG⟩ := Finset.mem_erase.mp hrT
    have hr_lt_k : r < k :=
      lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrG).1)) hr_ne_k
    by_cases hle : 2 * r + 1 ≤ k
    · have hmod : (2 * (r : ℤ) + 1) % 2 = 1 := by omega
      simp only [invFun, hle, ↓reduceIte, toFun, hmod]; omega
    · have hmod : (2 * ((k + 1 - r : ℕ) : ℤ)) % 2 ≠ 1 := by omega
      simp only [invFun, hle, ↓reduceIte, toFun, hmod]; omega
  calc
    S.card = T.card := Finset.card_nbij' toFun invFun hmem_T hmem_S hleft hright
    _ = Nat.alderTwoTotient (k + 1) - 1 := hT_card

/-- The number of valid parameters `a ∈ [3, k]` for `B(T) = 4` equals
`Nat.alderTwoTotient (k + 1) - 1`. -/
theorem card_validB4_Icc_eq_alderTwoTotient_sub_one (k : ℕ) :
    ((Finset.Icc (3 : ℤ) k).filter fun a ↦ IsValidB4 a k).card =
      Nat.alderTwoTotient (k + 1) - 1 := by
  by_cases hk : k < 3
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.card_empty]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp [Nat.alderTwoTotient_one, Nat.alderTwoTotient_two, Nat.alderTwoTotient_three]
  · exact card_validB4_Icc_of_three_le (by omega)

/-- For `4 ≤ k`, a valid parameter `a ∈ [3, k]` exists if and only if
`1 < Nat.alderTwoTotient (k + 1)`. -/
theorem exists_validB4_Icc_iff_one_lt_alderTwoTotient {k : ℕ} (hk : 4 ≤ k) :
    (∃ a : ℤ, 3 ≤ a ∧ a ≤ k ∧ IsValidB4 a k) ↔ 1 < Nat.alderTwoTotient (k + 1) := by
  have hne :
      (∃ a : ℤ, 3 ≤ a ∧ a ≤ k ∧ IsValidB4 a k) ↔
        ((Finset.Icc (3 : ℤ) k).filter fun a ↦ IsValidB4 a k).Nonempty := by
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨a, ha3, hak, hv⟩ ↦ ⟨a, ⟨ha3, hak⟩, hv⟩,
      fun ⟨a, ⟨ha3, hak⟩, hv⟩ ↦ ⟨a, ha3, hak, hv⟩⟩
  rw [hne, ← Finset.card_pos, card_validB4_Icc_of_three_le (by omega)]
  omega

/-- For `4 ≤ k`, `Nat.alderTwoTotient (k + 1) = 1 ↔ k = 5`. -/
theorem alderTwoTotient_succ_eq_one_iff {k : ℕ} (hk : 4 ≤ k) :
    Nat.alderTwoTotient (k + 1) = 1 ↔ k = 5 := by
  rw [Nat.alderTwoTotient_eq_one_iff (Nat.succ_pos k)]
  omega

/-- No integer `k ≥ 4` with `k ≠ 5` is `B4`-collinear. -/
theorem not_isBnCollinear_four_of_ge_four_ne_five {k : ℕ} (hk : 4 ≤ k) (hk5 : k ≠ 5) :
    ¬ IsBnCollinear 4 k := by
  have hpos : 0 < Nat.alderTwoTotient (k + 1) :=
    Nat.alderTwoTotient_pos_iff.mpr (Nat.succ_pos k)
  have hne1 : Nat.alderTwoTotient (k + 1) ≠ 1 :=
    mt (alderTwoTotient_succ_eq_one_iff hk).mp hk5
  have hex := (exists_validB4_Icc_iff_one_lt_alderTwoTotient hk).mpr (by omega)
  exact not_isBnCollinear_four_of_exists_validB4 hk hex

/-- No integer `k ≥ 6` is `B4`-collinear. -/
theorem not_isBnCollinear_four_of_six_le {k : ℕ} (hk : 6 ≤ k) : ¬ IsBnCollinear 4 k :=
  not_isBnCollinear_four_of_ge_four_ne_five (by omega) (by omega)

end B4LinkAndClassification

end Papers.arxiv_2608_00889
