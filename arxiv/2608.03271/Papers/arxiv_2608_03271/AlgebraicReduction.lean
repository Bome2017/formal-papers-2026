module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.Defs
public import Papers.arxiv_2608_03271.Preliminaries

/-!
# Algebraic Reduction for `arXiv:2608.03271`

This module formalizes the spectral-size enclosure for nonempty graphs, the bipartite (`χ = 2`)
case of the Tang--Elphick inequality and its equality characterization, and the quadratic
reduction showing that for `χ ≥ 3` the inequality is equivalent to `λ(G)^2 ≤ U_χ(s)` where
`s = |E(G)| - C(χ, 2)`.

## Main declarations

- `Papers.arxiv_2608_03271.tangElphickBound_congr`, `tangElphickEq_congr`: graph-isomorphism
  invariance of the inequality and equality predicates.
- `enclosure_of_edgeFinset_nonempty`: spectral and discriminant enclosures when `|E(G)| ≥ 1`.
- `tangElphickBound_of_chromaticNumber_eq_two`, `tangElphickEq_iff_of_chromaticNumber_eq_two`:
  complete proof and extremal characterization for `χ = 2`.
- `tangElphickBound_iff_leastAdjEigenvalue_sq_le_upperEigenSqBound`,
  `tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound`: quadratic reduction for
  `χ ≥ 3`.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`), Section 3
(first half of Proof of Theorem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

section IsomorphismTransfer

/-- Graph isomorphism preserves `tangElphickBound`. -/
theorem tangElphickBound_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    tangElphickBound G ↔ tangElphickBound H := by
  simp only [tangElphickBound_iff, congrArg ENat.toNat (SimpleGraph.chromaticNumber_congr e),
    e.card_edgeFinset_eq, e.leastAdjEigenvalue_eq]

/-- Graph isomorphism preserves `tangElphickEq`. -/
theorem tangElphickEq_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    tangElphickEq G ↔ tangElphickEq H := by
  simp only [tangElphickEq_iff, congrArg ENat.toNat (SimpleGraph.chromaticNumber_congr e),
    e.card_edgeFinset_eq, e.leastAdjEigenvalue_eq]

end IsomorphismTransfer

section EnclosureAndBipartite

/-- Basic chromatic, spectral, and discriminant enclosures for any finite simple graph with at
least one edge. -/
theorem enclosure_of_edgeFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    2 ≤ G.chromaticNumber.toNat ∧
      G.leastAdjEigenvalue ≤ -1 ∧
      1 ≤ G.leastAdjEigenvalue ^ 2 ∧
      G.leastAdjEigenvalue ^ 2 ≤ (G.edgeFinset.card : ℝ) ∧
      (G.leastAdjEigenvalue ^ 2 - 1) *
        (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)) ≤ 0 ∧
      1 ≤ (G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2 ∧
      0 ≤ ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
        4 * (G.leastAdjEigenvalue ^ 2 - 1) *
          (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)) := by
  have hchi : 2 ≤ G.chromaticNumber.toNat :=
    two_le_chromaticNumber_toNat_of_edgeFinset_nonempty hne
  have hlam : G.leastAdjEigenvalue ≤ -1 :=
    G.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty hne
  have hsq1 : 1 ≤ G.leastAdjEigenvalue ^ 2 := by nlinarith
  have hsqm : G.leastAdjEigenvalue ^ 2 ≤ (G.edgeFinset.card : ℝ) :=
    leastAdjEigenvalue_sq_le_size G hne
  have hprod : (G.leastAdjEigenvalue ^ 2 - 1) *
      (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsq1) (sub_nonpos.mpr hsqm)
  have hrhs : 1 ≤ (G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2 := by linarith
  have hrad : 0 ≤ ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2) ^ 2 -
      4 * (G.leastAdjEigenvalue ^ 2 - 1) *
        (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ)) := by
    nlinarith [sq_nonneg ((G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2)]
  exact ⟨hchi, hlam, hsq1, hsqm, hprod, hrhs, hrad⟩

/-- Every nonempty `2`-chromatic finite simple graph satisfies the Tang--Elphick inequality. -/
theorem tangElphickBound_of_chromaticNumber_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty)
    (hχ : G.chromaticNumber.toNat = 2) :
    tangElphickBound G := by
  obtain ⟨_, _, _, _, hprod, hrhs, _⟩ := enclosure_of_edgeFinset_nonempty hne
  rw [tangElphickBound_iff, hχ]
  norm_num
  set a : ℝ := (G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2
  set d : ℝ := a ^ 2 - 4 * (G.leastAdjEigenvalue ^ 2 - 1) *
    (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ))
  have ha_le_sqrt : a ≤ Real.sqrt d := by
    have hsq : a ^ 2 ≤ d := by dsimp [d]; linarith
    exact Real.le_sqrt_of_sq_le hsq
  linarith

/-- For a nonempty `2`-chromatic finite simple graph `G`, equality in the Tang--Elphick
inequality holds if and only if `λ(G)^2 = |E(G)|`. -/
theorem tangElphickEq_iff_sq_eq_of_chromaticNumber_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty)
    (hχ : G.chromaticNumber.toNat = 2) :
    tangElphickEq G ↔ G.leastAdjEigenvalue ^ 2 = (G.edgeFinset.card : ℝ) := by
  obtain ⟨_, _, _, hsqm, hprod, hrhs, _⟩ := enclosure_of_edgeFinset_nonempty hne
  rw [tangElphickEq_iff, hχ]
  set a : ℝ := (G.edgeFinset.card : ℝ) + 1 - G.leastAdjEigenvalue ^ 2
  set d : ℝ := a ^ 2 - 4 * (G.leastAdjEigenvalue ^ 2 - 1) *
    (G.leastAdjEigenvalue ^ 2 - (G.edgeFinset.card : ℝ))
  change (2 : ℝ) = a + Real.sqrt d ↔ G.leastAdjEigenvalue ^ 2 = (G.edgeFinset.card : ℝ)
  constructor
  · intro heq
    have ha_le_sqrt : a ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by dsimp [d]; linarith)
    have ha1 : a = 1 := by linarith
    dsimp [a] at ha1; linarith
  · intro hsq
    have ha1 : a = 1 := by dsimp [a]; linarith
    have hd1 : d = 1 := by dsimp [d]; rw [ha1, hsq]; ring
    rw [ha1, hd1, Real.sqrt_one]; norm_num

/-- For a nonempty `2`-chromatic finite simple graph `G`, equality in the Tang--Elphick
inequality holds if and only if `G` is extremal (`K_2 ⊔ (n - 2) K₁` or
`K_{a,b} ⊔ (n - a - b) K₁`). -/
theorem tangElphickEq_iff_of_chromaticNumber_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty)
    (hχ : G.chromaticNumber.toNat = 2) :
    tangElphickEq G ↔ isExtremalGraph G := by
  classical
  rw [tangElphickEq_iff_sq_eq_of_chromaticNumber_eq_two hne hχ,
    leastAdjEigenvalue_sq_eq_size_iff_completeBipartite G hne, isExtremalGraph_iff]
  constructor
  · exact fun h ↦ Or.inr ⟨hχ, h⟩
  · rintro (⟨hle, ⟨e⟩⟩ | ⟨_, h⟩)
    · rw [hχ] at e hle
      have hGeq : tangElphickEq G := (tangElphickEq_congr e).mpr
        (tangElphickEq_completeGraph_sum_bot le_rfl (Fintype.card V - 2))
      exact (leastAdjEigenvalue_sq_eq_size_iff_completeBipartite G hne).mp
        ((tangElphickEq_iff_sq_eq_of_chromaticNumber_eq_two hne hχ).mp hGeq)
    · exact h

end EnclosureAndBipartite

section QuadraticReduction

/-- Nonnegativity of the radicand `(s - 1)^2 + 2χ(χ - 1)s` in `U_χ(s)` for `χ ≥ 3` and
`s ≥ 0`. -/
theorem upperEigenSqBound_radicand_nonneg {χ : ℕ} (hχ : 3 ≤ χ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s := by
  have hχR : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hmul : 0 ≤ (χ : ℝ) * ((χ : ℝ) - 1) * s := mul_nonneg (by nlinarith) hs
  nlinarith [sq_nonneg (s - 1)]

/-- Auxiliary quadratic polynomial `f(x) = x^2 - 2(m + 1 - λ^2)x + 4(λ^2 - 1)(λ^2 - m)`. -/
def auxQuadraticF (m lamSq x : ℝ) : ℝ :=
  x ^ 2 - 2 * (m + 1 - lamSq) * x + 4 * (lamSq - 1) * (lamSq - m)

/-- Definitional expansion of `auxQuadraticF`. -/
lemma auxQuadraticF_def (m lamSq : ℝ) :
    auxQuadraticF m lamSq = fun x : ℝ ↦
      x ^ 2 - 2 * (m + 1 - lamSq) * x + 4 * (lamSq - 1) * (lamSq - m) := by
  rfl

/-- Evaluation formula for `auxQuadraticF`. -/
@[simp]
lemma auxQuadraticF_apply (m lamSq x : ℝ) :
    auxQuadraticF m lamSq x =
      x ^ 2 - 2 * (m + 1 - lamSq) * x + 4 * (lamSq - 1) * (lamSq - m) := by
  rfl

/-- Algebraic cancellation identity reducing `auxQuadraticF (s + k/2) L k` to
`4 * (L^2 - (s + 1) L - s * (k/2 - 1))`. -/
theorem auxQuadraticF_eq (s L k : ℝ) :
    auxQuadraticF (s + k / 2) L k = 4 * (L ^ 2 - (s + 1) * L - s * (k / 2 - 1)) := by
  rw [auxQuadraticF_apply]
  ring

private lemma quadratic_x_le_root {a c x : ℝ} (hc : c ≤ 0) (hx : 0 < x) :
    x ≤ a + Real.sqrt (a ^ 2 - c) ↔ x ^ 2 - 2 * a * x + c ≤ 0 := by
  set R : ℝ := Real.sqrt (a ^ 2 - c)
  have hR_sq : R ^ 2 = a ^ 2 - c := Real.sq_sqrt (by nlinarith [sq_nonneg a])
  have ha_le_R : a ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < x - (a - R) := by linarith
  have hfac : x ^ 2 - 2 * a * x + c = (x - (a - R)) * (x - (a + R)) := by
    linear_combination hR_sq
  rw [hfac]
  constructor
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle)
  · intro hprod
    have : x - (a + R) ≤ 0 := nonpos_of_mul_nonpos_right hprod hpos
    linarith

private lemma quadratic_x_eq_root {a c x : ℝ} (hc : c ≤ 0) (hx : 0 < x) :
    x = a + Real.sqrt (a ^ 2 - c) ↔ x ^ 2 - 2 * a * x + c = 0 := by
  set R : ℝ := Real.sqrt (a ^ 2 - c)
  have hR_sq : R ^ 2 = a ^ 2 - c := Real.sq_sqrt (by nlinarith [sq_nonneg a])
  have ha_le_R : a ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < x - (a - R) := by linarith
  have hfac : x ^ 2 - 2 * a * x + c = (x - (a - R)) * (x - (a + R)) := by
    linear_combination hR_sq
  rw [hfac, mul_eq_zero]
  constructor
  · intro h; exact Or.inr (sub_eq_zero.mpr h)
  · rintro (h | h)
    · linarith
    · exact sub_eq_zero.mp h

private lemma quadratic_L_le_upper {s k L : ℝ} (hs : 0 ≤ s) (hk : 2 ≤ k) (hL : 1 ≤ L) :
    L ^ 2 - (s + 1) * L - s * (k / 2 - 1) ≤ 0 ↔
      L ≤ (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * k * s)) / 2 := by
  set D : ℝ := (s - 1) ^ 2 + 2 * k * s
  set R : ℝ := Real.sqrt D
  have hD_id : D = (s + 1) ^ 2 + 4 * s * (k / 2 - 1) := by dsimp [D]; ring
  have hD_nn : 0 ≤ D := by dsimp [D]; nlinarith
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_nn
  have hs1_le_R : s + 1 ≤ R := Real.le_sqrt_of_sq_le (by rw [hD_id]; nlinarith)
  have hpos : 0 < L - (s + 1 - R) / 2 := by linarith
  have hfac : L ^ 2 - (s + 1) * L - s * (k / 2 - 1) =
      (L - (s + 1 - R) / 2) * (L - (s + 1 + R) / 2) := by
    linear_combination (1 / 4 : ℝ) * hR_sq + (1 / 4 : ℝ) * hD_id
  rw [hfac]
  constructor
  · intro hprod
    have : L - (s + 1 + R) / 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod hpos
    linarith
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle)

private lemma quadratic_L_eq_upper {s k L : ℝ} (hs : 0 ≤ s) (hk : 2 ≤ k) (hL : 1 ≤ L) :
    L ^ 2 - (s + 1) * L - s * (k / 2 - 1) = 0 ↔
      L = (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * k * s)) / 2 := by
  set D : ℝ := (s - 1) ^ 2 + 2 * k * s
  set R : ℝ := Real.sqrt D
  have hD_id : D = (s + 1) ^ 2 + 4 * s * (k / 2 - 1) := by dsimp [D]; ring
  have hD_nn : 0 ≤ D := by dsimp [D]; nlinarith
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_nn
  have hs1_le_R : s + 1 ≤ R := Real.le_sqrt_of_sq_le (by rw [hD_id]; nlinarith)
  have hpos : 0 < L - (s + 1 - R) / 2 := by linarith
  have hfac : L ^ 2 - (s + 1) * L - s * (k / 2 - 1) =
      (L - (s + 1 - R) / 2) * (L - (s + 1 + R) / 2) := by
    linear_combination (1 / 4 : ℝ) * hR_sq + (1 / 4 : ℝ) * hD_id
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact sub_eq_zero.mp h
  · intro h; exact Or.inr (sub_eq_zero.mpr h)

private lemma cast_choose_two_eq_half {χ : ℕ} (hχ : 1 ≤ χ) :
    ((χ.choose 2 : ℕ) : ℝ) = (χ : ℝ) * ((χ : ℝ) - 1) / 2 := by
  have hnat : 2 * χ.choose 2 = χ * (χ - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self χ).two_dvd]
  have hreal := congrArg (Nat.cast (R := ℝ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hχ] at hreal
  push_cast at hreal
  linarith

/-- For any finite simple graph `G` with at least one edge and `χ(G) ≥ 3`, the Tang--Elphick
inequality holds if and only if `λ(G)^2 ≤ U_χ(s)` where `s = |E(G)| - C(χ, 2)`. -/
theorem tangElphickBound_iff_leastAdjEigenvalue_sq_le_upperEigenSqBound {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty)
    (hχ : 3 ≤ G.chromaticNumber.toNat) :
    tangElphickBound G ↔
      G.leastAdjEigenvalue ^ 2 ≤
        upperEigenSqBound G.chromaticNumber.toNat
          ((G.edgeFinset.card - (G.chromaticNumber.toNat).choose 2 : ℕ) : ℝ) := by
  obtain ⟨_, _, hsq1, _, hprod, hrhs, _⟩ := enclosure_of_edgeFinset_nonempty hne
  set χ : ℕ := G.chromaticNumber.toNat
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set L : ℝ := G.leastAdjEigenvalue ^ 2
  set s : ℝ := ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ)
  set k : ℝ := (χ : ℝ) * ((χ : ℝ) - 1)
  have hχ1 : 1 ≤ χ := by omega
  have hχR : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hk_ge : 2 ≤ k := by dsimp [k]; nlinarith
  have hk_pos : 0 < k := by linarith
  have hk_nat : ((χ * (χ - 1) : ℕ) : ℝ) = k := by
    rw [Nat.cast_mul, Nat.cast_sub hχ1]; simp [k]
  have hm_eq : m = s + k / 2 := by
    have hle : χ.choose 2 ≤ G.edgeFinset.card := choose_two_le_card_edgeFinset G
    have hs_sub : s = m - ((χ.choose 2 : ℕ) : ℝ) := by
      simpa [s, m] using (Nat.cast_sub (R := ℝ) hle)
    rw [hs_sub, cast_choose_two_eq_half hχ1]; dsimp [k]; ring
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  rw [tangElphickBound_iff, upperEigenSqBound_apply, hk_nat]
  change k ≤ (m + 1 - L) + Real.sqrt ((m + 1 - L) ^ 2 - 4 * (L - 1) * (L - m)) ↔
    L ≤ (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s)) / 2
  rw [show ((m + 1 - L) ^ 2 - 4 * (L - 1) * (L - m)) =
      (m + 1 - L) ^ 2 - (4 * (L - 1) * (L - m)) by ring]
  rw [quadratic_x_le_root (by linarith) hk_pos]
  rw [show k ^ 2 - 2 * (m + 1 - L) * k + 4 * (L - 1) * (L - m) = auxQuadraticF m L k from
    (auxQuadraticF_apply m L k).symm]
  rw [hm_eq, auxQuadraticF_eq]
  rw [show (4 * (L ^ 2 - (s + 1) * L - s * (k / 2 - 1)) ≤ 0) ↔
      (L ^ 2 - (s + 1) * L - s * (k / 2 - 1) ≤ 0) by constructor <;> intro h <;> linarith]
  rw [quadratic_L_le_upper hs_nn hk_ge hsq1]
  simp only [k, mul_assoc]

/-- For any finite simple graph `G` with at least one edge and `χ(G) ≥ 3`, equality in the
Tang--Elphick inequality holds if and only if `λ(G)^2 = U_χ(s)` where `s = |E(G)| - C(χ, 2)`. -/
theorem tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty)
    (hχ : 3 ≤ G.chromaticNumber.toNat) :
    tangElphickEq G ↔
      G.leastAdjEigenvalue ^ 2 =
        upperEigenSqBound G.chromaticNumber.toNat
          ((G.edgeFinset.card - (G.chromaticNumber.toNat).choose 2 : ℕ) : ℝ) := by
  obtain ⟨_, _, hsq1, _, hprod, hrhs, _⟩ := enclosure_of_edgeFinset_nonempty hne
  set χ : ℕ := G.chromaticNumber.toNat
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set L : ℝ := G.leastAdjEigenvalue ^ 2
  set s : ℝ := ((G.edgeFinset.card - χ.choose 2 : ℕ) : ℝ)
  set k : ℝ := (χ : ℝ) * ((χ : ℝ) - 1)
  have hχ1 : 1 ≤ χ := by omega
  have hχR : (3 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hk_ge : 2 ≤ k := by dsimp [k]; nlinarith
  have hk_pos : 0 < k := by linarith
  have hk_nat : ((χ * (χ - 1) : ℕ) : ℝ) = k := by
    rw [Nat.cast_mul, Nat.cast_sub hχ1]; simp [k]
  have hm_eq : m = s + k / 2 := by
    have hle : χ.choose 2 ≤ G.edgeFinset.card := choose_two_le_card_edgeFinset G
    have hs_sub : s = m - ((χ.choose 2 : ℕ) : ℝ) := by
      simpa [s, m] using (Nat.cast_sub (R := ℝ) hle)
    rw [hs_sub, cast_choose_two_eq_half hχ1]; dsimp [k]; ring
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  rw [tangElphickEq_iff, upperEigenSqBound_apply, hk_nat]
  change k = (m + 1 - L) + Real.sqrt ((m + 1 - L) ^ 2 - 4 * (L - 1) * (L - m)) ↔
    L = (s + 1 + Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s)) / 2
  rw [show ((m + 1 - L) ^ 2 - 4 * (L - 1) * (L - m)) =
      (m + 1 - L) ^ 2 - (4 * (L - 1) * (L - m)) by ring]
  rw [quadratic_x_eq_root (by linarith) hk_pos]
  rw [show k ^ 2 - 2 * (m + 1 - L) * k + 4 * (L - 1) * (L - m) = auxQuadraticF m L k from
    (auxQuadraticF_apply m L k).symm]
  rw [hm_eq, auxQuadraticF_eq]
  rw [show (4 * (L ^ 2 - (s + 1) * L - s * (k / 2 - 1)) = 0) ↔
      (L ^ 2 - (s + 1) * L - s * (k / 2 - 1) = 0) by constructor <;> intro h <;> linarith]
  rw [quadratic_L_eq_upper hs_nn hk_ge hsq1]
  simp only [k, mul_assoc]

/-- Value of the upper bound `U_χ(s)` at `s = 0`: `U_χ(0) = 1`. -/
theorem upperEigenSqBound_zero (χ : ℕ) : upperEigenSqBound χ 0 = 1 := by
  rw [upperEigenSqBound_apply]
  norm_num

/-- Every graph `G ≃g K_χ ⊔ (n - χ) K₁` with `3 ≤ χ ≤ n` has `s = 0`, `λ(G)^2 = 1 = U_χ(0)`,
and achieves equality in the Tang--Elphick inequality. -/
theorem completeGraph_sum_bot_upperEigenSqBound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (hχ : 3 ≤ χ)
    (hiso : Nonempty (G ≃g SimpleGraph.completeGraph (Fin χ) ⊕g
      (⊥ : SimpleGraph (Fin (Fintype.card V - χ))))) :
    G.chromaticNumber.toNat = χ ∧
      G.edgeFinset.card - (G.chromaticNumber.toNat).choose 2 = 0 ∧
      G.leastAdjEigenvalue ^ 2 = 1 ∧
      G.leastAdjEigenvalue ^ 2 = upperEigenSqBound G.chromaticNumber.toNat 0 ∧
      tangElphickEq G := by
  classical
  obtain ⟨e⟩ := hiso
  have hchi : G.chromaticNumber.toNat = χ := by
    rw [congrArg ENat.toNat (SimpleGraph.chromaticNumber_congr e),
      chromaticNumber_toNat_completeGraph_sum_bot (by omega)]
  have hm : G.edgeFinset.card = χ.choose 2 := by
    rw [e.card_edgeFinset_eq, card_edgeFinset_completeGraph_sum_bot]
  have hlam : G.leastAdjEigenvalue = -1 := by
    rw [e.leastAdjEigenvalue_eq, leastAdjEigenvalue_completeGraph_sum_bot (by omega)]
  have hsq : G.leastAdjEigenvalue ^ 2 = 1 := by rw [hlam]; norm_num
  have htang : tangElphickEq G :=
    (tangElphickEq_congr e).mpr (tangElphickEq_completeGraph_sum_bot (by omega) _)
  refine ⟨hchi, by rw [hchi, hm, Nat.sub_self], hsq, ?_, htang⟩
  rw [hsq, upperEigenSqBound_zero]

end QuadraticReduction

end Papers.arxiv_2608_03271
