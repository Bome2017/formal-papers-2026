module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.NearlyBalancedSeeds
public import Papers.arxiv_2605_01387.StandardBricks

/-!
# Complete `(4, 5)`-Sector and Sharpness of Nearly Balanced Bricks

Formalizes Section 5
of `Stack_simplified.tex` (`arXiv:2605.01387v4`, lines 1853--2075)
under standard Lean axioms.

Using the characteristic-independent realizations of the four seed bricks
`(4, 4, 5; 2)`, `(4, 6, 5; 3)`, `E_{4, 5} = (4, 7, 5; 3)`, and `(4, 9, 5; 4)` together with the
three middle-extended residue representatives `(4, 5, 5; 3)`, `(4, 8, 5; 4)`, and `(4, 10, 5; 5)`
from `NearlyBalancedSeeds`, we establish sharpness of all seven residue classes modulo `7`,
identify `E_{4, 5}` as the minimal equality brick for `(4, 5)`, and stack powers of `E_{4, 5}`
onto the residue representatives to realize the sharp parameter type
`(4, b, 5; ⌈3b / 7⌉)` for every integer `b ≥ 4` over every field `K` (and in particular over
every field of characteristic zero).
-/

public section

namespace Papers.arxiv_2605_01387

/-! ### 1. Arithmetic for the `(4, 5)` Laffey Bound -/

section Arithmetic

private lemma laffey_45_div_eq (b : ℕ) :
    (b * (4 + 5) + 4 * 5) / (4 * 5 + 1) = (3 * b + 6) / 7 := by
  omega

/-- For every natural number `b`, `⌈3b / 7⌉ = (3b + 6) / 7`. -/
theorem laffey_45_ceil_eq (b : ℕ) :
    Nat.ceil ((3 * b : ℚ) / 7) = (3 * b + 6) / 7 := by
  have h1 := Subalgebra.laffeyExpr_def 4 b 5
  have h2 := Subalgebra.laffeyExpr_eq_ceil 4 b 5
  have hrat :
      ((b : ℚ) * ((4 : ℕ) + (5 : ℕ)) / ((4 : ℕ) * (5 : ℕ) + 1)) = (3 * b : ℚ) / 7 := by
    push_cast
    ring
  rw [hrat] at h2
  omega

private lemma laffey_45_div_add_seven_mul (r q : ℕ) :
    (3 * (r + 7 * q) + 6) / 7 = (3 * r + 6) / 7 + 3 * q := by
  omega

/-- Periodicity of `⌈3b / 7⌉` under shifts by multiples of `7`. -/
theorem laffey_45_ceil_add_seven_mul (r q : ℕ) :
    Nat.ceil ((3 * (r + 7 * q) : ℚ) / 7) = Nat.ceil ((3 * r : ℚ) / 7) + 3 * q := by
  have hrat : (3 * (r + 7 * q) : ℚ) / 7 = (3 * ((r + 7 * q : ℕ) : ℚ)) / 7 := by
    push_cast
    ring
  rw [hrat, laffey_45_ceil_eq, laffey_45_ceil_eq, laffey_45_div_add_seven_mul]

/-- Explicit formula for `Subalgebra.laffeyExpr 4 b 5` in terms of `⌈3b / 7⌉`. -/
theorem laffeyExpr_45_eq (b : ℕ) :
    Subalgebra.laffeyExpr 4 b 5 = 21 + Nat.ceil ((3 * b : ℚ) / 7) := by
  rw [Subalgebra.laffeyExpr_eq_ceil]
  have hrat :
      ((b : ℚ) * ((4 : ℕ) + (5 : ℕ)) / ((4 : ℕ) * (5 : ℕ) + 1)) = (3 * b : ℚ) / 7 := by
    push_cast
    ring
  rw [hrat]

/-- Every integer `b ≥ 4` decomposes as `b = r + 7 * q` with `4 ≤ r ≤ 10`, satisfying
`(3 * b + 6) / 7 = (3 * r + 6) / 7 + 3 * q` and `⌈3b / 7⌉ = (3 * b + 6) / 7`. -/
theorem exists_four_five_residue_decomp {b : ℕ} (hb : 4 ≤ b) :
    ∃ r q : ℕ, 4 ≤ r ∧ r ≤ 10 ∧ b = r + 7 * q ∧
      (3 * b + 6) / 7 = (3 * r + 6) / 7 + 3 * q ∧
      Nat.ceil ((3 * b : ℚ) / 7) = (3 * b + 6) / 7 := by
  refine ⟨(b - 4) % 7 + 4, (b - 4) / 7, by omega, by omega, by omega, by omega,
    laffey_45_ceil_eq b⟩

/-- Arithmetic invariants of the minimal equality brick `E_{4, 5}`:
`gcd(4 * 5 + 1, 4 + 5) = 3`. -/
theorem minBrickGcd_four_five : minBrickGcd 4 5 = 3 := by
  simp

/-- Arithmetic invariants of the minimal equality brick `E_{4, 5}`:
middle layer dimension `b_0(4, 5) = 7`. -/
theorem minBrickB0_four_five : minBrickB0 4 5 = 7 := by
  simp

/-- Arithmetic invariants of the minimal equality brick `E_{4, 5}`:
generator count `d_0(4, 5) = 3`. -/
theorem minBrickD0_four_five : minBrickD0 4 5 = 3 := by
  simp

end Arithmetic

/-! ### 2. Sharpness and Minimality of the `(4, 5)` Seed Bricks -/

section SharpSeeds

/-- Sharpness of the seed brick `(4, 4, 5; 2)` over every field `K`. -/
theorem isSharpType_4_4_5_2 (K : Type*) [Field K] :
    IsSharpType K 4 4 5 2 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_4_5_2 K, by decide⟩

/-- Sharpness of the seed brick `(4, 6, 5; 3)` over every field `K`. -/
theorem isSharpType_4_6_5_3 (K : Type*) [Field K] :
    IsSharpType K 4 6 5 3 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_6_5_3 K, by decide⟩

/-- Sharpness of the seed brick `E_{4, 5} = (4, 7, 5; 3)` over every field `K`. -/
theorem isSharpType_4_7_5_3 (K : Type*) [Field K] :
    IsSharpType K 4 7 5 3 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_7_5_3 K, by decide⟩

/-- Sharpness of the seed brick `(4, 9, 5; 4)` over every field `K`. -/
theorem isSharpType_4_9_5_4 (K : Type*) [Field K] :
    IsSharpType K 4 9 5 4 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_9_5_4 K, by decide⟩

/-- Exact equality of the primitive brick `E_{4, 5} = (4, 7, 5; 3)` over every field `K`. -/
theorem isExactEqualityType_4_7_5_3 (K : Type*) [Field K] :
    IsExactEqualityType K 4 7 5 3 := by
  rw [isExactEqualityType_iff]
  exact ⟨isRealizableParamType_4_7_5_3 K, by decide⟩

/-- Existence of the minimal equality brick `E_{4, 5} = (4, 7, 5; 3)` over every field `K`. -/
theorem isMinimalEqualityBrick_4_5 (K : Type*) [Field K] :
    IsMinimalEqualityBrick K 4 5 := by
  rw [isMinimalEqualityBrick_iff, minBrickB0_four_five, minBrickD0_four_five]
  exact isRealizableParamType_4_7_5_3 K

/-- Sharp bricks for `(4, 5)`: over every field `K` (and in particular over
every field of characteristic zero), all four parameter types `(4, 4, 5; 2)`, `(4, 6, 5; 3)`,
`(4, 7, 5; 3)`, and `(4, 9, 5; 4)` are realizable and sharp, `(4, 7, 5; 3)` is an exact equality
type, and the minimal equality brick `E_{4, 5}` exists. -/
theorem prop_E45 (K : Type*) [Field K] :
    IsRealizableParamType K 4 4 5 2 ∧ IsRealizableParamType K 4 6 5 3 ∧
      IsRealizableParamType K 4 7 5 3 ∧ IsRealizableParamType K 4 9 5 4 ∧
      IsSharpType K 4 4 5 2 ∧ IsSharpType K 4 6 5 3 ∧
      IsSharpType K 4 7 5 3 ∧ IsSharpType K 4 9 5 4 ∧
      IsExactEqualityType K 4 7 5 3 ∧ IsMinimalEqualityBrick K 4 5 :=
  ⟨isRealizableParamType_4_4_5_2 K, isRealizableParamType_4_6_5_3 K,
    isRealizableParamType_4_7_5_3 K, isRealizableParamType_4_9_5_4 K,
    isSharpType_4_4_5_2 K, isSharpType_4_6_5_3 K,
    isSharpType_4_7_5_3 K, isSharpType_4_9_5_4 K,
    isExactEqualityType_4_7_5_3 K, isMinimalEqualityBrick_4_5 K⟩

end SharpSeeds

/-! ### 3. Sharp Residue Representatives -/

section ResidueRepresentatives

/-- Sharpness of the middle-extended residue representative `(4, 5, 5; 3)` over every field `K`. -/
theorem isSharpType_4_5_5_3 (K : Type*) [Field K] :
    IsSharpType K 4 5 5 3 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_5_5_3 K, by decide⟩

/-- Sharpness of the middle-extended residue representative `(4, 8, 5; 4)` over every field `K`. -/
theorem isSharpType_4_8_5_4 (K : Type*) [Field K] :
    IsSharpType K 4 8 5 4 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_8_5_4 K, by decide⟩

/-- Sharpness of the middle-extended residue representative `(4, 10, 5; 5)` over every field `K`. -/
theorem isSharpType_4_10_5_5 (K : Type*) [Field K] :
    IsSharpType K 4 10 5 5 := by
  rw [isSharpType_iff]
  exact ⟨isRealizableParamType_4_10_5_5 K, by decide⟩

/-- Sharp residue representatives: for every residue `r` with
`4 ≤ r ≤ 10`, the parameter type `(4, r, 5; ⌈3r / 7⌉)` is sharp (and hence realizable) over
every field `K`. -/
theorem cor_45_residues (K : Type*) [Field K] {r : ℕ} (hr4 : 4 ≤ r) (hr10 : r ≤ 10) :
    IsSharpType K 4 r 5 ((3 * r + 6) / 7) ∧
      IsSharpType K 4 r 5 (Nat.ceil ((3 * r : ℚ) / 7)) := by
  have hdiv : IsSharpType K 4 r 5 ((3 * r + 6) / 7) := by
    interval_cases r
    · exact isSharpType_4_4_5_2 K
    · exact isSharpType_4_5_5_3 K
    · exact isSharpType_4_6_5_3 K
    · exact isSharpType_4_7_5_3 K
    · exact isSharpType_4_8_5_4 K
    · exact isSharpType_4_9_5_4 K
    · exact isSharpType_4_10_5_5 K
  exact ⟨hdiv, by rwa [laffey_45_ceil_eq]⟩

end ResidueRepresentatives

/-! ### 4. The Complete `(4, 5)`-Sector -/

section CompleteSector

/-- Realizability and sharpness across the entire `(4, 5)`-sector for all `b ≥ 4` over every
field `K`, obtained by stacking `q` copies of `E_{4, 5} = (4, 7, 5; 3)` onto the sharp residue
representative `T_r` with `b = r + 7 * q` and `4 ≤ r ≤ 10`. -/
theorem isSharpType_45_sector (K : Type*) [Field K] {b : ℕ} (hb : 4 ≤ b) :
    IsSharpType K 4 b 5 (Nat.ceil ((3 * b : ℚ) / 7)) := by
  obtain ⟨r, q, hr4, hr10, hbrq, hdiv, hceil⟩ := exists_four_five_residue_decomp hb
  have hres := (cor_45_residues K hr4 hr10).1
  cases q with
  | zero =>
    have hbr : b = r := by omega
    subst hbr
    exact (cor_45_residues K hr4 hr10).2
  | succ q' =>
    have hreal_r : IsRealizableParamType K 4 r 5 ((3 * r + 6) / 7) :=
      (isSharpType_iff K 4 r 5 _).mp hres |>.1
    have hE_pow : IsRealizableParamType K 4 ((q' + 1) * 7) 5 ((q' + 1) * 3) :=
      (isRealizableParamType_4_7_5_3 K).pow_stack (Nat.succ_pos q')
    have hstack :
        IsRealizableParamType K 4 (r + (q' + 1) * 7) 5
          ((3 * r + 6) / 7 + (q' + 1) * 3) :=
      hreal_r.stack hE_pow
    have hb_eq : r + (q' + 1) * 7 = b := by omega
    have hd_eq : (3 * r + 6) / 7 + (q' + 1) * 3 = Nat.ceil ((3 * b : ℚ) / 7) := by
      omega
    rw [hb_eq, hd_eq] at hstack
    rw [isSharpType_iff]
    exact ⟨hstack, by rw [laffey_45_div_eq, hceil]⟩

/-- Complete `(4, 5)`-sector: over every field `K` and for every
integer `b ≥ 4`, the parameter type `(4, b, 5; ⌈3b / 7⌉)` is sharp and realizable, so there exists
a local maximal commutative `K`-subalgebra of `M_{4 + b + 5}(K)` with cube-zero radical, Loewy
signature `(4, b, 5)`, and dimension `21 + ⌈3b / 7⌉`, attaining Laffey's signature-dependent
bound `Subalgebra.laffeyExpr 4 b 5`. -/
theorem thm_45_complete_ray (K : Type*) [Field K] {b : ℕ} (hb : 4 ≤ b) :
    IsSharpType K 4 b 5 (Nat.ceil ((3 * b : ℚ) / 7)) ∧
      IsRealizableParamType K 4 b 5 (Nat.ceil ((3 * b : ℚ) / 7)) ∧
      ∃ A : Subalgebra K (Matrix (Fin (4 + b + 5)) (Fin (4 + b + 5)) K),
        Subalgebra.IsMaximalCommutative A ∧
          IsLocalRing A ∧
          Subalgebra.nilpotencyDegree A = 3 ∧
          (∀ hdeg : Subalgebra.nilpotencyDegree A = 3,
            (fun i : Fin 3 ↦ Subalgebra.loewySig A (Fin.cast hdeg.symm i)) = ![4, b, 5]) ∧
          Module.finrank K A = 21 + Nat.ceil ((3 * b : ℚ) / 7) ∧
          Module.finrank K A = Subalgebra.laffeyExpr 4 b 5 := by
  have hsharp : IsSharpType K 4 b 5 (Nat.ceil ((3 * b : ℚ) / 7)) :=
    isSharpType_45_sector K hb
  have hreal : IsRealizableParamType K 4 b 5 (Nat.ceil ((3 * b : ℚ) / 7)) :=
    (isSharpType_iff K 4 b 5 _).mp hsharp |>.1
  obtain ⟨A, hA⟩ := (isRealizableParamType_iff K 4 b 5 _).mp hreal
  obtain ⟨hmax, hloc, _, hdeg, hsig, hdim⟩ :=
    (isCubeZeroThreeLayer_iff 4 b 5 _ A).mp hA
  have hdim21 : Module.finrank K A = 21 + Nat.ceil ((3 * b : ℚ) / 7) := by
    omega
  have hdim_laffey : Module.finrank K A = Subalgebra.laffeyExpr 4 b 5 := by
    rw [hdim, hsharp.laffeyExpr_eq]
  exact ⟨hsharp, hreal, A, hmax, hloc, hdeg, hsig, hdim21, hdim_laffey⟩

end CompleteSector

end Papers.arxiv_2605_01387

end
