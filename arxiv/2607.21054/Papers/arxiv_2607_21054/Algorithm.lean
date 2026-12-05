module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Coordinates
public import Papers.arxiv_2607_21054.WordsToCoords
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.GroupTheory.Coxeter.Geometric.Sign
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Correctness of the Words-to-Coordinates Algorithm

Formalizes Section 4.1 (`Shadows.tex:803-1038`) and Theorem 1.1 (`Shadows.tex:82-84`) under
standard Lean axioms:

- Lemma `beforeturn`: crossed-root formulas for `(s₀ s₁ s₂)^m` and positivity of crossed roots
  for `γ₀(n)`.
- Crossed-root formulas (`x ≡ 0 (mod 6)`) and positivity for `γ₀(x) δ_{x+1}(y)`, root criterion
  for reducedness, and reducedness of every normal-form word `γᵢ(ν) δ_{i+ν+1}(μ)`.
- Lemma `triangles`: Euclidean side-length relations for equilateral-triangle trapeziums
  (with a concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`) and equilateral triangles.
- Proposition `correctcoords`: region and coordinate correctness of `wordsToCoords` on normal-form
  words `γᵢ(ν) δ_{i+ν+1}(μ)` (`ν > 0`).
- Lemma `cover`: repaired 7-case constructive surjectivity of `wordsToCoords` on normal forms
  onto all non-zero even coordinates.
- Main Theorem & Theorem 1.1: for every reduced word `ω` representing `w`, `wordsToCoords ω`
  and `wordsToCoordsLinear ω` recover the unique even coordinates `(n, m)` of `w`.

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Theorem 1.1 (`82-84`) and
  Section 4.1 (`803-1038`).

## Formalization Notes

- In Lemma `cover` (`Shadows.tex:1020, 1027, 1031`), the proof prints `\delta_{n+m-\epsilon_m+1}`
  in Case 2, `\delta_{1-n}` in Case 5, and `\delta_{m+1-\epsilon_m}(-n)` in Case 7; the repaired
  witnesses use `normalFormWord 0 (n+m-ε_m+1) (-m-1)`, `normalFormWord 1 (1-n) (m+n-1)`, and
  `normalFormWord 2 (-m+1-ε_m) (-n-1+ε_m)`.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### Crossed roots and Lemma `beforeturn` -/

/-- The `k`-th crossed root `s_{ω[0]} ⋯ s_{ω[k-1]}(α_{ω[k]})` of a word `ω` in `ZMod 3`. -/
noncomputable def crossedRoot (ω : List (ZMod 3)) (k : ℕ) (hk : k < ω.length) :
    ZMod 3 →₀ ℝ :=
  cs.geometricRepresentation (cs.wordProd (ω.take k)) (Finsupp.single ω[k] 1)

/-- Definition unfolding lemma for `crossedRoot`. -/
theorem crossedRoot_def (ω : List (ZMod 3)) (k : ℕ) (hk : k < ω.length) :
    crossedRoot ω k hk =
      cs.geometricRepresentation (cs.wordProd (ω.take k)) (Finsupp.single ω[k] 1) := by rfl

private noncomputable abbrev alpha0 : ZMod 3 →₀ ℝ := Finsupp.single 0 1
private noncomputable abbrev alpha1 : ZMod 3 →₀ ℝ := Finsupp.single 1 1
private noncomputable abbrev alpha2 : ZMod 3 →₀ ℝ := Finsupp.single 2 1

private theorem lin_ext {a₁ b₁ d₁ a₂ b₂ d₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hd : d₁ = d₂) :
    a₁ • alpha0 + b₁ • alpha1 + d₁ • alpha2 = a₂ • alpha0 + b₂ • alpha1 + d₂ • alpha2 := by
  rw [ha, hb, hd]

private theorem zmod3_ne_pair :
    (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by decide

private theorem zmod3_cases_alg (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem geomRep_s_single_eq (i : ZMod 3) :
    cs.geometricRepresentation (s i) (Finsupp.single i 1) = -Finsupp.single i 1 := by
  rw [s_def, cs.geometricRepresentation_simple,
    coxeterMatrixATilde2.geometricReflection_apply_single_self]

private theorem geomRep_s_single_ne {i j : ZMod 3} (hij : i ≠ j) :
    cs.geometricRepresentation (s i) (Finsupp.single j 1) =
      Finsupp.single i 1 + Finsupp.single j 1 := by
  rw [s_def, cs.geometricRepresentation_simple,
    show Finsupp.single j (1 : ℝ) = (0 : ℝ) • Finsupp.single i 1 + (1 : ℝ) • Finsupp.single j 1
      by simp,
    coxeterMatrixATilde2.geometricReflection_apply_pair, coxeterMatrixATilde2_off_diag hij]
  norm_num [Real.cos_pi_div_three]

private theorem geomRep_s0_lin (a b d : ℝ) :
    cs.geometricRepresentation (s 0) (a • alpha0 + b • alpha1 + d • alpha2) =
      (b + d - a) • alpha0 + b • alpha1 + d • alpha2 := by
  have h := zmod3_ne_pair
  simp only [map_add, map_smul, geomRep_s_single_eq 0, geomRep_s_single_ne h.1,
    geomRep_s_single_ne h.2.1]
  module

private theorem geomRep_s1_lin (a b d : ℝ) :
    cs.geometricRepresentation (s 1) (a • alpha0 + b • alpha1 + d • alpha2) =
      a • alpha0 + (a + d - b) • alpha1 + d • alpha2 := by
  have h := zmod3_ne_pair
  simp only [map_add, map_smul, geomRep_s_single_eq 1, geomRep_s_single_ne h.1.symm,
    geomRep_s_single_ne h.2.2]
  module

private theorem geomRep_s2_lin (a b d : ℝ) :
    cs.geometricRepresentation (s 2) (a • alpha0 + b • alpha1 + d • alpha2) =
      a • alpha0 + b • alpha1 + (a + b - d) • alpha2 := by
  have h := zmod3_ne_pair
  simp only [map_add, map_smul, geomRep_s_single_eq 2, geomRep_s_single_ne h.2.1.symm,
    geomRep_s_single_ne h.2.2.symm]
  module

private theorem geomRep_c_lin (a b d : ℝ) :
    cs.geometricRepresentation (s 0 * s 1 * s 2) (a • alpha0 + b • alpha1 + d • alpha2) =
      (2 * a + b - 2 * d) • alpha0 + (2 * a - d) • alpha1 + (a + b - d) • alpha2 := by
  rw [mul_assoc, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
    geomRep_s2_lin, geomRep_s1_lin, geomRep_s0_lin]
  refine lin_ext (by ring) (by ring) (by ring)

private theorem geomRep_c2_pow_lin (h : ℕ) (a b d : ℝ) :
    cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * h))
        (a • alpha0 + b • alpha1 + d • alpha2) =
      (a + 3 * (h : ℝ) * (a - d)) • alpha0 + (b + 3 * (h : ℝ) * (a - d)) • alpha1 +
        (d + 3 * (h : ℝ) * (a - d)) • alpha2 := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, sq, map_mul, mul_apply_eq_comp,
      map_mul, mul_apply_eq_comp, ih, geomRep_c_lin, geomRep_c_lin]
    push_cast
    refine lin_ext (by ring) (by ring) (by ring)

/-- Exact crossed-root formulas for `(s₀ s₁ s₂)^m` (`Shadows.tex:848-870`). -/
theorem beforeturn_formulas (h : ℕ) :
    let α₀ : ZMod 3 →₀ ℝ := Finsupp.single 0 1
    let α₁ : ZMod 3 →₀ ℝ := Finsupp.single 1 1
    let α₂ : ZMod 3 →₀ ℝ := Finsupp.single 2 1
    let c : W := s 0 * s 1 * s 2
    cs.geometricRepresentation (c ^ (2 * h)) α₀ =
      (3 * (h : ℝ) + 1) • α₀ + (3 * (h : ℝ)) • α₁ + (3 * (h : ℝ)) • α₂ ∧
    cs.geometricRepresentation (c ^ (2 * h)) (α₀ + α₁) =
      (3 * (h : ℝ) + 1) • α₀ + (3 * (h : ℝ) + 1) • α₁ + (3 * (h : ℝ)) • α₂ ∧
    cs.geometricRepresentation (c ^ (2 * h)) ((2 : ℝ) • α₀ + α₁ + α₂) =
      (3 * (h : ℝ) + 2) • α₀ + (3 * (h : ℝ) + 1) • α₁ + (3 * (h : ℝ) + 1) • α₂ ∧
    cs.geometricRepresentation (c ^ (2 * h + 1)) α₀ =
      (3 * (h : ℝ) + 2) • α₀ + (3 * (h : ℝ) + 2) • α₁ + (3 * (h : ℝ) + 1) • α₂ ∧
    cs.geometricRepresentation (c ^ (2 * h + 1)) (α₀ + α₁) =
      (3 * (h : ℝ) + 3) • α₀ + (3 * (h : ℝ) + 2) • α₁ + (3 * (h : ℝ) + 2) • α₂ ∧
    cs.geometricRepresentation (c ^ (2 * h + 1)) ((2 : ℝ) • α₀ + α₁ + α₂) =
      (3 * (h : ℝ) + 3) • α₀ + (3 * (h : ℝ) + 3) • α₁ + (3 * (h : ℝ) + 2) • α₂ := by
  dsimp only
  have h1 := geomRep_c2_pow_lin h 1 0 0
  have h2 := geomRep_c2_pow_lin h 1 1 0
  have h3 := geomRep_c2_pow_lin h 2 1 1
  simp only [one_smul, zero_smul, add_zero] at h1 h2 h3
  have e1 : cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * h)) alpha0 =
      (3 * (h : ℝ) + 1) • alpha0 + (3 * (h : ℝ)) • alpha1 + (3 * (h : ℝ)) • alpha2 := by
    rw [h1]; refine lin_ext (by ring) (by ring) (by ring)
  have e2 : cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * h)) (alpha0 + alpha1) =
      (3 * (h : ℝ) + 1) • alpha0 + (3 * (h : ℝ) + 1) • alpha1 + (3 * (h : ℝ)) • alpha2 := by
    rw [h2]; refine lin_ext (by ring) (by ring) (by ring)
  have e3 : cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * h))
      ((2 : ℝ) • alpha0 + alpha1 + alpha2) =
      (3 * (h : ℝ) + 2) • alpha0 + (3 * (h : ℝ) + 1) • alpha1 +
        (3 * (h : ℝ) + 1) • alpha2 := by
    rw [h3]; refine lin_ext (by ring) (by ring) (by ring)
  have step (a b d : ℝ) :
      cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * h + 1))
        (a • alpha0 + b • alpha1 + d • alpha2) =
      cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * h))
        (cs.geometricRepresentation (s 0 * s 1 * s 2)
          (a • alpha0 + b • alpha1 + d • alpha2)) := by
    rw [pow_succ, map_mul, mul_apply_eq_comp]
  refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
  · have hs := step 1 0 0
    rw [geomRep_c_lin, geomRep_c2_pow_lin] at hs
    simp only [one_smul, zero_smul, add_zero] at hs
    rw [hs]
    refine lin_ext (by ring) (by ring) (by ring)
  · have hs := step 1 1 0
    rw [geomRep_c_lin, geomRep_c2_pow_lin] at hs
    simp only [one_smul, zero_smul, add_zero] at hs
    rw [hs]
    refine lin_ext (by ring) (by ring) (by ring)
  · have hs := step 2 1 1
    rw [geomRep_c_lin, geomRep_c2_pow_lin] at hs
    simp only [one_smul] at hs
    rw [hs]
    refine lin_ext (by ring) (by ring) (by ring)

private theorem finsupp_pos_of_lin {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 < a • alpha0 + b • alpha1 + d • alpha2 := by
  have h := zmod3_ne_pair
  refine lt_of_le_of_ne (Finsupp.le_def.mpr fun x ↦ ?_) fun h0 ↦ ?_
  · rcases zmod3_cases_alg x with rfl | rfl | rfl <;>
      simp [h.1, h.1.symm, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm, ha.le, hb, hd]
  · have hx := congrArg (· (0 : ZMod 3)) h0
    simp [h.2.1.symm] at hx
    linarith

private theorem finsupp_pos_of_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsum : 0 < a + b + d) : 0 < a • alpha0 + b • alpha1 + d • alpha2 := by
  have h := zmod3_ne_pair
  refine lt_of_le_of_ne (Finsupp.le_def.mpr fun x ↦ ?_) fun h0 ↦ ?_
  · rcases zmod3_cases_alg x with rfl | rfl | rfl <;>
      simp [h.1, h.1.symm, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm, ha, hb, hd]
  · have h0x := congrArg (· (0 : ZMod 3)) h0
    have h1x := congrArg (· (1 : ZMod 3)) h0
    have h2x := congrArg (· (2 : ZMod 3)) h0
    simp [h.1, h.1.symm, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm] at h0x h1x h2x
    linarith

private theorem getElem_gammaWord_loc : ∀ (n : ℕ) (i : ZMod 3) (r : ℕ) (hr : r < n),
    (gammaWord i n)[r]'(by simpa using hr) = i + r
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => by simp
  | n + 1, i, r + 1, hr => by
    simp only [gammaWord_succ, List.getElem_cons_succ]
    rw [getElem_gammaWord_loc n (i + 1) r (Nat.lt_of_succ_lt_succ hr)]
    push_cast; ring

private theorem getElem_deltaWord_loc : ∀ (n : ℕ) (j : ZMod 3) (r : ℕ) (hr : r < n),
    (deltaWord j n)[r]'(by simpa using hr) = j - r
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => by simp
  | n + 1, j, r + 1, hr => by
    simp only [deltaWord_succ, List.getElem_cons_succ]
    rw [getElem_deltaWord_loc n (j - 1) r (Nat.lt_of_succ_lt_succ hr)]
    push_cast; ring

private theorem take_gammaWord (i : ZMod 3) (n k : ℕ) (hk : k ≤ n) :
    (gammaWord i n).take k = gammaWord i k := by
  induction n generalizing i k with
  | zero => simp [Nat.le_zero.mp hk]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [gammaWord_succ, ih (i + 1) k (Nat.le_of_succ_le_succ hk)]

private theorem wordProd_gammaWord_zero_three_mul (m : ℕ) :
    cs.wordProd (gammaWord 0 (3 * m)) = (s 0 * s 1 * s 2) ^ m := by
  induction m with
  | zero => simp [cs.wordProd_nil]
  | succ m ih =>
    have hg3 : gammaWord 0 3 = [0, 1, 2] := by
      simp [gammaWord_succ, gammaWord_zero,
        show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide]
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, gammaWord_add, cs.wordProd_append, ih,
      show (0 : ZMod 3) + ((3 * m : ℕ) : ZMod 3) = 0 by
        push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring,
      hg3, pow_succ]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_assoc]

/-- Lemma `beforeturn` (`Shadows.tex:803-891`): every crossed root of `γ₀(n)` is strictly
positive. -/
theorem crossedRoot_gammaWord_zero_pos (n k : ℕ) (hk : k < (gammaWord 0 n).length) :
    0 < crossedRoot (gammaWord 0 n) k hk := by
  rw [length_gammaWord] at hk
  rw [crossedRoot_def, take_gammaWord 0 n k hk.le, getElem_gammaWord_loc n 0 k hk, zero_add]
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ k = 3 * m + r :=
    ⟨k / 3, k % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod k 3).symm⟩
  rw [gammaWord_add, cs.wordProd_append, wordProd_gammaWord_zero_three_mul,
    show (0 : ZMod 3) + ((3 * m : ℕ) : ZMod 3) = 0 by
      push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring,
    show ((3 * m + r : ℕ) : ZMod 3) = (r : ZMod 3) by
      push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring]
  rcases Nat.even_or_odd m with ⟨h, hm⟩ | ⟨h, hm⟩ <;>
    [rw [show m = 2 * h by omega]; rw [show m = 2 * h + 1 by omega]] <;>
    have bf := beforeturn_formulas h <;> dsimp only at bf <;>
    interval_cases r <;>
    simp only [gammaWord_zero, gammaWord_succ, cs.wordProd_nil, cs.wordProd_cons, mul_one,
      ← s_def, map_mul, mul_apply_eq_comp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
  · rw [bf.1]; exact finsupp_pos_of_lin (by positivity) (by positivity) (by positivity)
  · rw [geomRep_s_single_ne zmod3_ne_pair.1, bf.2.1]
    exact finsupp_pos_of_lin (by positivity) (by positivity) (by positivity)
  · rw [geomRep_s_single_ne zmod3_ne_pair.2.2, map_add, geomRep_s_single_ne zmod3_ne_pair.1,
      geomRep_s_single_ne zmod3_ne_pair.2.1, show alpha0 + alpha1 + (alpha0 + alpha2) =
        (2 : ℝ) • alpha0 + alpha1 + alpha2 by module, bf.2.2.1]
    exact finsupp_pos_of_lin (by positivity) (by positivity) (by positivity)
  · rw [bf.2.2.2.1]; exact finsupp_pos_of_lin (by positivity) (by positivity) (by positivity)
  · rw [geomRep_s_single_ne zmod3_ne_pair.1, bf.2.2.2.2.1]
    exact finsupp_pos_of_lin (by positivity) (by positivity) (by positivity)
  · rw [geomRep_s_single_ne zmod3_ne_pair.2.2, map_add, geomRep_s_single_ne zmod3_ne_pair.1,
      geomRep_s_single_ne zmod3_ne_pair.2.1, show alpha0 + alpha1 + (alpha0 + alpha2) =
        (2 : ℝ) • alpha0 + alpha1 + alpha2 by module, bf.2.2.2.2.2]
    exact finsupp_pos_of_lin (by positivity) (by positivity) (by positivity)

/-! ### Crossed roots and reducedness of `normalFormWord` (`Shadows.tex:893-930`) -/

private theorem geomRep_d_lin (a b d : ℝ) :
    cs.geometricRepresentation (s 1 * s 0 * s 2) (a • alpha0 + b • alpha1 + d • alpha2) =
      (2 * b - d) • alpha0 + (a + 2 * b - 2 * d) • alpha1 + (a + b - d) • alpha2 := by
  rw [mul_assoc, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
    geomRep_s2_lin, geomRep_s0_lin, geomRep_s1_lin]
  refine lin_ext (by ring) (by ring) (by ring)

private theorem take_deltaWord (j : ZMod 3) (n k : ℕ) (hk : k ≤ n) :
    (deltaWord j n).take k = deltaWord j k := by
  induction n generalizing j k with
  | zero => simp [Nat.le_zero.mp hk]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [deltaWord_succ, ih (j - 1) k (Nat.le_of_succ_le_succ hk)]

private theorem crossedRoot_deltaWord_one (t : ℕ) :
    cs.geometricRepresentation (cs.wordProd (deltaWord 1 t))
        (Finsupp.single (1 - (t : ZMod 3)) 1) =
      if Even t then ((t / 2 : ℕ) : ℝ) • alpha0 + ((t / 2 + 1 : ℕ) : ℝ) • alpha1 +
        ((t / 2 : ℕ) : ℝ) • alpha2
      else ((t / 2 + 1 : ℕ) : ℝ) • alpha0 + ((t / 2 + 1 : ℕ) : ℝ) • alpha1 +
        ((t / 2 : ℕ) : ℝ) • alpha2 := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [cs.wordProd_nil]
    | 1 =>
      simp only [deltaWord_succ, deltaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
        ← s_def, Nat.cast_one, sub_self, show ¬Even (1 : ℕ) by decide, ↓reduceIte,
        Nat.reduceDiv, Nat.cast_zero, zero_add, zero_smul, one_smul]
      rw [geomRep_s_single_ne zmod3_ne_pair.1.symm]
      module
    | 2 =>
      simp only [deltaWord_succ, deltaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
        ← s_def, Nat.cast_ofNat, show (1 : ZMod 3) - 1 = 0 by decide,
        show (1 : ZMod 3) - 2 = 2 by decide, show Even (2 : ℕ) by decide, ↓reduceIte,
        Nat.reduceDiv, Nat.cast_one, one_smul, show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
      rw [map_mul, mul_apply_eq_comp, geomRep_s_single_ne zmod3_ne_pair.2.1, map_add,
        geomRep_s_single_ne zmod3_ne_pair.1.symm, geomRep_s_single_ne zmod3_ne_pair.2.2]
      module
    | m + 3 =>
      have hd3 : deltaWord 1 3 = [1, 0, 2] := by
        simp [deltaWord_succ, deltaWord_zero, show (0 : ZMod 3) - 1 = 2 by decide]
      have hsplit : deltaWord 1 (m + 3) = [1, 0, 2] ++ deltaWord 1 m := by
        rw [show m + 3 = 3 + m by omega, deltaWord_add, hd3,
          show (1 : ZMod 3) - ((3 : ℕ) : ZMod 3) = 1 by decide]
      have hidx : (1 : ZMod 3) - ((m + 3 : ℕ) : ZMod 3) = 1 - (m : ZMod 3) := by
        push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      rw [hsplit, cs.wordProd_append, map_mul, mul_apply_eq_comp, hidx, ih m (by omega),
        show cs.wordProd [1, 0, 2] = s 1 * s 0 * s 2 by
          simp [cs.wordProd_cons, ← s_def, mul_assoc]]
      by_cases hm : Even m
      · obtain ⟨k, rfl⟩ := hm
        have hm' : Even (2 * k) := even_two_mul k
        have hno : ¬Even (2 * k + 3) := Nat.not_even_iff_odd.mpr ⟨k + 1, by omega⟩
        simp only [show k + k = 2 * k by omega, hm', hno, ↓reduceIte,
          Nat.mul_div_right k Nat.zero_lt_two, show (2 * k + 3) / 2 = k + 1 by omega]
        rw [geomRep_d_lin]
        push_cast; refine lin_ext (by ring) (by ring) (by ring)
      · have hm0 := hm
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hm
        have hyes : Even (2 * k + 1 + 3) := ⟨k + 2, by omega⟩
        simp only [hm0, hyes, ↓reduceIte, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 + 3) / 2 = k + 2 by omega]
        rw [geomRep_d_lin]
        push_cast; refine lin_ext (by ring) (by ring) (by ring)

private theorem mapDomain_geomRep (k : ZMod 3) (ω : List (ZMod 3)) (v : ZMod 3 →₀ ℝ) :
    (cs.geometricRepresentation (cs.wordProd ω) v).mapDomain (· + k) =
      cs.geometricRepresentation (cs.wordProd (ω.map (· + k))) (v.mapDomain (· + k)) := by
  induction ω with
  | nil => simp [cs.wordProd_nil]
  | cons a t ih =>
    simp only [cs.wordProd_cons, List.map_cons, map_mul, mul_apply_eq_comp,
      cs.geometricRepresentation_simple]
    rw [coxeterMatrixATilde2.mapDomain_geometricReflection (M' := coxeterMatrixATilde2)
      (fun _ _ ↦ by simp only [coxeterMatrixATilde2_apply, add_left_inj]), ih]

private theorem geomRep_nullRoot (w : W) :
    cs.geometricRepresentation w (alpha0 + alpha1 + alpha2) = alpha0 + alpha1 + alpha2 := by
  refine cs.simple_induction_left (p := fun x ↦
    cs.geometricRepresentation x (alpha0 + alpha1 + alpha2) = alpha0 + alpha1 + alpha2) w
    (by simp) ?_
  intro x i ih
  rw [← s_def, map_mul, mul_apply_eq_comp, ih]
  have h111 : alpha0 + alpha1 + alpha2 =
      (1 : ℝ) • alpha0 + (1 : ℝ) • alpha1 + (1 : ℝ) • alpha2 := by simp
  rw [h111]
  rcases zmod3_cases_alg i with rfl | rfl | rfl
  · rw [geomRep_s0_lin]; refine lin_ext (by ring) (by ring) (by ring)
  · rw [geomRep_s1_lin]; refine lin_ext (by ring) (by ring) (by ring)
  · rw [geomRep_s2_lin]; refine lin_ext (by ring) (by ring) (by ring)

private theorem crossedRoot_deltaWord (r : ZMod 3) (t : ℕ) :
    cs.geometricRepresentation (cs.wordProd (deltaWord (r + 1) t))
        (Finsupp.single (r + 1 - (t : ZMod 3)) 1) =
      if Even t then
        Finsupp.single (r + 1) 1 + ((t / 2 : ℕ) : ℝ) • (alpha0 + alpha1 + alpha2)
      else
        Finsupp.single r 1 + Finsupp.single (r + 1) 1 +
          ((t / 2 : ℕ) : ℝ) • (alpha0 + alpha1 + alpha2) := by
  have hd : deltaWord (r + 1) t = (deltaWord 1 t).map (· + r) := by
    rw [map_add_deltaWord, add_comm 1 r]
  have hs : Finsupp.single (r + 1 - (t : ZMod 3)) (1 : ℝ) =
      (Finsupp.single (1 - (t : ZMod 3)) (1 : ℝ)).mapDomain (· + r) := by
    rw [Finsupp.mapDomain_single]; congr 1; ring
  have hsum : (alpha0 + alpha1 + alpha2).mapDomain (· + r) = alpha0 + alpha1 + alpha2 := by
    ext x
    have hinv : ∀ y : ZMod 3, (alpha0 + alpha1 + alpha2) y = 1 := by
      intro y; rcases zmod3_cases_alg y with rfl | rfl | rfl <;>
        simp [zmod3_ne_pair.1, zmod3_ne_pair.1.symm, zmod3_ne_pair.2.1, zmod3_ne_pair.2.1.symm,
          zmod3_ne_pair.2.2, zmod3_ne_pair.2.2.symm]
    have := hinv (x - r)
    rw [← Finsupp.mapDomain_apply_of_injective (add_left_injective r) (alpha0 + alpha1 + alpha2)
      (x - r), sub_add_cancel] at this
    rw [this, hinv x]
  rw [hd, hs, ← mapDomain_geomRep, crossedRoot_deltaWord_one]
  split_ifs
  · rw [show ((t / 2 : ℕ) : ℝ) • alpha0 + ((t / 2 + 1 : ℕ) : ℝ) • alpha1 +
        ((t / 2 : ℕ) : ℝ) • alpha2 =
        alpha1 + ((t / 2 : ℕ) : ℝ) • (alpha0 + alpha1 + alpha2) by push_cast; module,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hsum, add_comm 1 r]
  · rw [show ((t / 2 + 1 : ℕ) : ℝ) • alpha0 + ((t / 2 + 1 : ℕ) : ℝ) • alpha1 +
        ((t / 2 : ℕ) : ℝ) • alpha2 =
        (alpha0 + alpha1) + ((t / 2 : ℕ) : ℝ) • (alpha0 + alpha1 + alpha2) by
        push_cast; module,
      Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, hsum, zero_add, add_comm 1 r]

private theorem hbase_even_gamma0 (r : ℕ) (hr : r < 6) :
    cs.geometricRepresentation (cs.wordProd (gammaWord 0 r))
        (Finsupp.single ((r : ZMod 3) + 1) 1) =
      if Even r then alpha1 else alpha0 + alpha2 := by
  have h := zmod3_ne_pair
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have hg1 : gammaWord 0 1 = [0] := by simp [gammaWord_succ, gammaWord_zero]
  have hg2 : gammaWord 0 2 = [0, 1] := by simp [gammaWord_succ, gammaWord_zero]
  have hg3 : gammaWord 0 3 = [0, 1, 2] := by simp [gammaWord_succ, gammaWord_zero, h11]
  have hg4 : gammaWord 0 4 = [0, 1, 2, 0] := by simp [gammaWord_succ, gammaWord_zero, h11, h21]
  have hg5 : gammaWord 0 5 = [0, 1, 2, 0, 1] := by
    simp [gammaWord_succ, gammaWord_zero, h11, h21]
  interval_cases r
  · simp [gammaWord_zero, cs.wordProd_nil]
  · rw [hg1, show ((1 : ℕ) : ZMod 3) + 1 = 2 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def,
      show ¬Even (1 : ℕ) by decide, ↓reduceIte, geomRep_s_single_ne h.2.1]
  · rw [hg2, show ((2 : ℕ) : ZMod 3) + 1 = 0 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show Even (2 : ℕ) by decide, ↓reduceIte, map_add, geomRep_s_single_eq,
      geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm]
    abel
  · rw [hg3, show ((3 : ℕ) : ZMod 3) + 1 = 1 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show ¬Even (3 : ℕ) by decide, ↓reduceIte, map_add, map_neg, geomRep_s_single_eq,
      geomRep_s_single_ne h.1, geomRep_s_single_ne h.2.1,
      geomRep_s_single_ne h.2.2, geomRep_s_single_ne h.2.2.symm]
    abel
  · rw [hg4, show ((4 : ℕ) : ZMod 3) + 1 = 2 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show Even (4 : ℕ) by decide, ↓reduceIte, map_add, map_neg, geomRep_s_single_eq,
      geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm, geomRep_s_single_ne h.2.1,
      geomRep_s_single_ne h.2.1.symm, geomRep_s_single_ne h.2.2]
    abel
  · rw [hg5, show ((5 : ℕ) : ZMod 3) + 1 = 0 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show ¬Even (5 : ℕ) by decide, ↓reduceIte, map_add, map_neg, geomRep_s_single_eq,
      geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm, geomRep_s_single_ne h.2.1,
      geomRep_s_single_ne h.2.1.symm, geomRep_s_single_ne h.2.2, geomRep_s_single_ne h.2.2.symm]
    abel

private theorem hbase_odd_gamma0 (r : ℕ) (hr : r < 6) :
    cs.geometricRepresentation (cs.wordProd (gammaWord 0 r))
        (Finsupp.single (r : ZMod 3) 1 + Finsupp.single ((r : ZMod 3) + 1) 1) =
      if Even r then (alpha0 + alpha1) + ((r / 2 : ℕ) : ℝ) • (alpha0 + alpha1 + alpha2)
      else alpha0 + (((r + 1) / 2 : ℕ) : ℝ) • (alpha0 + alpha1 + alpha2) := by
  have h := zmod3_ne_pair
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have hg1 : gammaWord 0 1 = [0] := by simp [gammaWord_succ, gammaWord_zero]
  have hg2 : gammaWord 0 2 = [0, 1] := by simp [gammaWord_succ, gammaWord_zero]
  have hg3 : gammaWord 0 3 = [0, 1, 2] := by simp [gammaWord_succ, gammaWord_zero, h11]
  have hg4 : gammaWord 0 4 = [0, 1, 2, 0] := by simp [gammaWord_succ, gammaWord_zero, h11, h21]
  have hg5 : gammaWord 0 5 = [0, 1, 2, 0, 1] := by
    simp [gammaWord_succ, gammaWord_zero, h11, h21]
  interval_cases r
  · simp [gammaWord_zero, cs.wordProd_nil]
  · rw [hg1, show ((1 : ℕ) : ZMod 3) = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show ((1 + 1) / 2 : ℕ) = 1 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def,
      show ¬Even (1 : ℕ) by decide, ↓reduceIte, Nat.cast_one, one_smul, map_add,
      geomRep_s_single_ne h.1, geomRep_s_single_ne h.2.1]
    abel
  · rw [hg2, show ((2 : ℕ) : ZMod 3) = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
      show (2 / 2 : ℕ) = 1 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show Even (2 : ℕ) by decide, ↓reduceIte, Nat.cast_one, one_smul, map_add,
      geomRep_s_single_eq, geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm,
      geomRep_s_single_ne h.2.1, geomRep_s_single_ne h.2.2]
    abel
  · rw [hg3, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_add,
      show ((3 + 1) / 2 : ℕ) = 2 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show ¬Even (3 : ℕ) by decide, ↓reduceIte, Nat.cast_ofNat, map_add, map_neg,
      geomRep_s_single_eq, geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm,
      geomRep_s_single_ne h.2.1, geomRep_s_single_ne h.2.1.symm, geomRep_s_single_ne h.2.2,
      geomRep_s_single_ne h.2.2.symm]
    module
  · rw [hg4, show ((4 : ℕ) : ZMod 3) = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (4 / 2 : ℕ) = 2 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show Even (4 : ℕ) by decide, ↓reduceIte, Nat.cast_ofNat, map_add, map_neg,
      geomRep_s_single_eq, geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm,
      geomRep_s_single_ne h.2.1, geomRep_s_single_ne h.2.1.symm, geomRep_s_single_ne h.2.2,
      geomRep_s_single_ne h.2.2.symm]
    module
  · rw [hg5, show ((5 : ℕ) : ZMod 3) = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
      show ((5 + 1) / 2 : ℕ) = 3 by decide]
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul, mul_apply_eq_comp,
      show ¬Even (5 : ℕ) by decide, ↓reduceIte, Nat.cast_ofNat, map_add, map_neg,
      geomRep_s_single_eq, geomRep_s_single_ne h.1, geomRep_s_single_ne h.1.symm,
      geomRep_s_single_ne h.2.1, geomRep_s_single_ne h.2.1.symm, geomRep_s_single_ne h.2.2,
      geomRep_s_single_ne h.2.2.symm]
    module

private theorem crossedRoot_normalFormWord_zero_tail (x y t : ℕ) (ht : t < y) :
    crossedRoot (normalFormWord 0 x y) (x + t) (by simp; omega) =
      if Even t then
        (if Even x then ((t / 2 : ℕ) : ℝ) • alpha0 + ((t / 2 + 1 : ℕ) : ℝ) • alpha1 +
            ((t / 2 : ℕ) : ℝ) • alpha2
          else ((t / 2 + 1 : ℕ) : ℝ) • alpha0 + ((t / 2 : ℕ) : ℝ) • alpha1 +
            ((t / 2 + 1 : ℕ) : ℝ) • alpha2)
      else
        (if Even x then ((x / 2 + t / 2 + 1 : ℕ) : ℝ) • alpha0 +
            ((x / 2 + t / 2 + 1 : ℕ) : ℝ) • alpha1 + ((x / 2 + t / 2 : ℕ) : ℝ) • alpha2
          else (((x + 1) / 2 + t / 2 + 1 : ℕ) : ℝ) • alpha0 +
            (((x + 1) / 2 + t / 2 : ℕ) : ℝ) • alpha1 +
            (((x + 1) / 2 + t / 2 : ℕ) : ℝ) • alpha2) := by
  have htake : (normalFormWord 0 x y).take (x + t) =
      gammaWord 0 x ++ deltaWord ((x : ZMod 3) + 1) t := by
    rw [normalFormWord_def, List.take_append, length_gammaWord,
      List.take_of_length_le (by rw [length_gammaWord]; omega), show x + t - x = t by omega,
      take_deltaWord _ y t ht.le, zero_add]
  have hget :
      (normalFormWord 0 x y)[x + t]'(by simp; omega) = (x : ZMod 3) + 1 - (t : ZMod 3) := by
    have hlen : (gammaWord (0 : ZMod 3) x).length ≤ x + t := by rw [length_gammaWord]; omega
    simp only [normalFormWord_def, List.getElem_append_right hlen, length_gammaWord,
      show x + t - x = t by omega, zero_add, getElem_deltaWord_loc y _ t ht]
  rw [crossedRoot_def, htake, hget, cs.wordProd_append, map_mul, mul_apply_eq_comp,
    crossedRoot_deltaWord (x : ZMod 3) t]
  obtain ⟨q, r, hr, hx⟩ : ∃ q r, r < 6 ∧ x = 6 * q + r :=
    ⟨x / 6, x % 6, Nat.mod_lt _ (by omega), (Nat.div_add_mod x 6).symm⟩
  have hgx : cs.wordProd (gammaWord 0 x) =
      (s 0 * s 1 * s 2) ^ (2 * q) * cs.wordProd (gammaWord 0 r) := by
    rw [hx, gammaWord_add, cs.wordProd_append, show 6 * q = 3 * (2 * q) by omega,
      wordProd_gammaWord_zero_three_mul,
      show (0 : ZMod 3) + ((3 * (2 * q) : ℕ) : ZMod 3) = 0 by
        push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring]
  have hrx : (x : ZMod 3) = (r : ZMod 3) := by
    rw [hx]; push_cast; rw [show (6 : ZMod 3) = 0 by decide]; ring
  have hxev : Even x ↔ Even r := by
    simp only [hx, Nat.even_add, show Even (6 * q) from ⟨3 * q, by omega⟩, true_iff]
  have hxdiv : (Even x → x / 2 = 3 * q + r / 2) ∧ (¬Even x → (x + 1) / 2 = 3 * q + (r + 1) / 2) :=
    ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  rw [hgx, hrx]
  by_cases ht_ev : Even t
  · simp only [ht_ev, ↓reduceIte]
    rw [map_add, map_smul, geomRep_nullRoot, map_mul, mul_apply_eq_comp, hbase_even_gamma0 r hr]
    by_cases he : Even x
    · have hr' : Even r := hxev.mp he
      simp only [he, hr', ↓reduceIte]
      have hc := geomRep_c2_pow_lin q 0 1 0
      simp only [zero_smul, one_smul, zero_add, sub_zero, mul_zero, add_zero] at hc
      rw [hc]; push_cast; module
    · have hr' : ¬Even r := fun h ↦ he (hxev.mpr h)
      simp only [he, hr', ↓reduceIte]
      have hc := geomRep_c2_pow_lin q 1 0 1
      simp only [one_smul, zero_smul, add_zero, sub_self, mul_zero] at hc
      have hcc : cs.geometricRepresentation ((s 0 * s 1 * s 2) ^ (2 * q)) (alpha0 + alpha2) =
          alpha0 + alpha2 := by
        simpa [add_comm] using hc
      rw [hcc]; push_cast; module
  · simp only [ht_ev, ↓reduceIte]
    rw [map_add, map_smul, geomRep_nullRoot, map_mul, mul_apply_eq_comp, hbase_odd_gamma0 r hr]
    by_cases he : Even x
    · have hr' : Even r := hxev.mp he
      simp only [he, hr', ↓reduceIte]
      have hc := geomRep_c2_pow_lin q 1 1 0
      simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one] at hc
      rw [map_add, map_smul, geomRep_nullRoot, hc, hxdiv.1 he]
      push_cast; module
    · have hr' : ¬Even r := fun h ↦ he (hxev.mpr h)
      simp only [he, hr', ↓reduceIte]
      have hc := geomRep_c2_pow_lin q 1 0 0
      simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one, zero_add] at hc
      rw [map_add, map_smul, geomRep_nullRoot, hc, hxdiv.2 he]
      push_cast; module

/-- Exact `x ≡ 0 (mod 6)` crossed-root formulas for `γ₀(x) δ_{x+1}(y)` (`Shadows.tex:906-917`).
In 0-indexed positions `k = x + 2 * (r - 1)` and `k = x + 2 * r - 1` (`r ≥ 1`), these match
1-indexed `x + 2r - 1` and `x + 2r`. -/
theorem crossedRoot_normalFormWord_zero_mod6 {x y r : ℕ} (hx : x % 6 = 0) (hr : 1 ≤ r) :
    let α₀ : ZMod 3 →₀ ℝ := Finsupp.single 0 1
    let α₁ : ZMod 3 →₀ ℝ := Finsupp.single 1 1
    let α₂ : ZMod 3 →₀ ℝ := Finsupp.single 2 1
    (∀ hk : x + (2 * r - 2) < (normalFormWord 0 x y).length,
      crossedRoot (normalFormWord 0 x y) (x + (2 * r - 2)) hk =
        ((r : ℝ) - 1) • α₀ + (r : ℝ) • α₁ + ((r : ℝ) - 1) • α₂) ∧
    (∀ hk : x + (2 * r - 1) < (normalFormWord 0 x y).length,
      crossedRoot (normalFormWord 0 x y) (x + (2 * r - 1)) hk =
        ((r : ℝ) + ((x / 2 : ℕ) : ℝ)) • α₀ + ((r : ℝ) + ((x / 2 : ℕ) : ℝ)) • α₁ +
          ((r : ℝ) + ((x / 2 : ℕ) : ℝ) - 1) • α₂) := by
  have hevx : Even x := ⟨x / 2, by omega⟩
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have ht : 2 * r - 2 < y := by simp only [length_normalFormWord] at hk; omega
    have h := crossedRoot_normalFormWord_zero_tail x y (2 * r - 2) ht
    have hev : Even (2 * r - 2) := ⟨r - 1, by omega⟩
    simp only [hev, hevx, ↓reduceIte, show (2 * r - 2) / 2 = r - 1 by omega] at h
    rw [h]
    refine lin_ext (by rw [Nat.cast_sub hr]; push_cast; ring)
      (by rw [Nat.cast_add, Nat.cast_sub hr]; push_cast; ring)
      (by rw [Nat.cast_sub hr]; push_cast; ring)
  · have ht : 2 * r - 1 < y := by simp only [length_normalFormWord] at hk; omega
    have h := crossedRoot_normalFormWord_zero_tail x y (2 * r - 1) ht
    have hno : ¬Even (2 * r - 1) := Nat.not_even_iff_odd.mpr ⟨r - 1, by omega⟩
    simp only [hno, hevx, ↓reduceIte, show (2 * r - 1) / 2 = r - 1 by omega] at h
    rw [h, show x / 2 + (r - 1) + 1 = r + x / 2 by omega,
      show x / 2 + (r - 1) = r + x / 2 - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ r + x / 2)]
    push_cast
    refine lin_ext (by ring) (by ring) (by ring)

private theorem crossedRoot_congr {ω : List (ZMod 3)} {i j : ℕ} (hij : i = j)
    (hi : i < ω.length) (hj : j < ω.length) :
    crossedRoot ω i hi = crossedRoot ω j hj := by
  subst hij; rfl

/-- Every crossed root of `γ₀(x) δ_{x+1}(y)` is strictly positive (`Shadows.tex:893-919`). -/
theorem crossedRoot_normalFormWord_zero_pos (x y k : ℕ) (hk : k < (normalFormWord 0 x y).length) :
    0 < crossedRoot (normalFormWord 0 x y) k hk := by
  by_cases hkx : k < x
  · have hp := crossedRoot_gammaWord_zero_pos x k (by rwa [length_gammaWord])
    rw [crossedRoot_def] at hp ⊢
    have htake : (normalFormWord 0 x y).take k = (gammaWord 0 x).take k := by
      rw [normalFormWord_def,
        List.take_append_of_le_length (by rw [length_gammaWord]; exact hkx.le)]
    have hget : (normalFormWord 0 x y)[k]'hk =
        (gammaWord 0 x)[k]'(by rw [length_gammaWord]; exact hkx) := by
      simp only [normalFormWord_def]
      exact List.getElem_append_left (by rw [length_gammaWord]; exact hkx)
    rw [htake]; simp only [hget]; exact hp
  · have hty : k - x < y := by simp only [length_normalFormWord] at hk; omega
    have h := crossedRoot_normalFormWord_zero_tail x y (k - x) hty
    rw [crossedRoot_congr (by omega : k = x + (k - x)) hk (by simp; omega), h]
    split_ifs <;>
      exact finsupp_pos_of_nonneg (by positivity) (by positivity) (by positivity) (by positivity)

/-- Root criterion for reducedness (`Shadows.tex:929`): if every crossed root of `ω` is positive,
then `ω` is reduced. -/
theorem isReduced_of_crossedRoots_pos :
    ∀ ω : List (ZMod 3), (∀ (k : ℕ) (hk : k < ω.length), 0 < crossedRoot ω k hk) →
      cs.IsReduced ω := by
  intro ω hpos
  induction ω using List.reverseRecOn with
  | nil => simp [CoxeterSystem.IsReduced, cs.wordProd_nil, cs.length_one]
  | append_singleton ω' a ih =>
    have hpos' : ∀ (k : ℕ) (hk : k < ω'.length), 0 < crossedRoot ω' k hk := by
      intro k hk
      have hk' : k < (ω' ++ [a]).length := by simp; omega
      have h := hpos k hk'
      rw [crossedRoot_def, List.take_append_of_le_length hk.le,
        List.getElem_append_left hk] at h
      exact h
    have hred := ih hpos'
    have hlast := hpos ω'.length (by simp)
    rw [crossedRoot_def, List.take_append_of_le_length le_rfl, List.take_length,
      List.getElem_append_right le_rfl] at hlast
    simp only [Nat.sub_self, List.getElem_singleton] at hlast
    have hnd : ¬cs.IsRightDescent (cs.wordProd ω') a :=
      (cs.geometricRepresentation_single_pos_iff (cs.wordProd ω') a).mp hlast
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton,
      cs.not_isRightDescent_iff.mp hnd, hred.eq, List.length_append, List.length_singleton]

/-- Corollary (`Shadows.tex:924-930`): every word `γᵢ(x) δ_{x+i+1}(y)` is reduced in `Ã₂`. -/
theorem isReduced_normalFormWord (i : ZMod 3) (x y : ℕ) :
    cs.IsReduced (normalFormWord i x y) := by
  have h0 : cs.IsReduced (normalFormWord 0 x y) :=
    isReduced_of_crossedRoots_pos _ (crossedRoot_normalFormWord_zero_pos x y)
  have hmap : (normalFormWord i x y).map (· + (-i)) = normalFormWord 0 x y := by
    rw [normalFormWord_def, normalFormWord_def, List.map_append, map_add_gammaWord,
      map_add_deltaWord, add_neg_cancel, zero_add]
    congr 2; ring
  rw [CoxeterSystem.IsReduced]
  refine le_antisymm (cs.length_wordProd_le _) ?_
  obtain ⟨ω', hred, hprod⟩ := cs.exists_isReduced (cs.wordProd (normalFormWord i x y))
  have hle := cs.length_wordProd_le (ω'.map (· + (-i)))
  rw [← shiftAut_wordProd, ← hprod, shiftAut_wordProd, hmap, h0.eq, List.length_map,
    ← hred.eq, ← hprod] at hle
  simpa only [length_normalFormWord] using hle

/-! ### Lemma `triangles`: Euclidean trapeziums and equilateral triangles (`Shadows.tex:946-971`) -/

private theorem inner_sub_proj_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x u : V) (hu : inner ℝ u u = 1) :
    inner ℝ (x - inner ℝ x u • u) (x - inner ℝ x u • u) = ‖x‖ ^ 2 - (inner ℝ x u) ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm u x, hu, real_inner_self_eq_norm_sq]
  ring

/-- Lemma `triangles` (trapezium part, `Shadows.tex:946-969`): in a trapezium `ABCD` with
parallel bases `CD = t • (B - A)` (`0 ≤ t`) and base angles `π / 3` at `A` and `B`, the legs
satisfy `‖D - A‖ = ‖B - C‖` and `‖B - A‖ = ‖C - D‖ + ‖B - C‖`. -/
theorem isosceles_trapezium_sides {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C D : V} (hAB : A ≠ B) (hDA : D ≠ A) (hCB : C ≠ B)
    (hpar : ∃ t : ℝ, 0 ≤ t ∧ C - D = t • (B - A))
    (hA : InnerProductGeometry.angle (D - A) (B - A) = Real.pi / 3)
    (hB : InnerProductGeometry.angle (C - B) (A - B) = Real.pi / 3) :
    ‖D - A‖ = ‖B - C‖ ∧ ‖B - A‖ = ‖C - D‖ + ‖B - C‖ := by
  obtain ⟨t, ht0, ht⟩ := hpar
  set w : V := B - A
  have hw : w ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  set u : V := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ hnw]
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hw_eq : w = ‖w‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hnw, one_smul]
  have hDA_nz : ‖D - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hDA)
  have hCB_nz : ‖C - B‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hCB)
  have hDA_w : inner ℝ (D - A) w = ‖D - A‖ * ‖w‖ / 2 := by
    have hcos : Real.cos (InnerProductGeometry.angle (D - A) w) = 1 / 2 := by
      rw [hA, Real.cos_pi_div_three]
    have hle : |inner ℝ (D - A) w / (‖D - A‖ * ‖w‖)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact div_le_one_of_le₀ (abs_real_inner_le_norm _ _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [InnerProductGeometry.angle,
      Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2] at hcos
    exact ((div_eq_iff (mul_ne_zero hDA_nz hnw)).mp hcos).trans (by ring)
  have hCB_w : inner ℝ (C - B) (-w) = ‖C - B‖ * ‖w‖ / 2 := by
    have hcos : Real.cos (InnerProductGeometry.angle (C - B) (-w)) = 1 / 2 := by
      rw [show (-w : V) = A - B by simp [w], hB, Real.cos_pi_div_three]
    have hle : |inner ℝ (C - B) (-w) / (‖C - B‖ * ‖-w‖)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact div_le_one_of_le₀ (abs_real_inner_le_norm _ _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [InnerProductGeometry.angle,
      Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2, norm_neg] at hcos
    exact ((div_eq_iff (mul_ne_zero hCB_nz hnw)).mp hcos).trans (by ring)
  have hDA_u : inner ℝ (D - A) u = ‖D - A‖ / 2 := by
    simp only [u, inner_smul_right, hDA_w]
    field_simp
  have hCB_u : inner ℝ (C - B) u = -(‖C - B‖ / 2) := by
    simp only [u, inner_smul_right]
    rw [inner_neg_right] at hCB_w
    have h : inner ℝ (C - B) w = -(‖C - B‖ * ‖w‖ / 2) := by linarith
    rw [h]
    field_simp
  set v₁ : V := (D - A) - inner ℝ (D - A) u • u
  set v₂ : V := (C - B) - inner ℝ (C - B) u • u
  have hv₁_u : inner ℝ v₁ u = 0 := by
    simp [v₁, inner_sub_left, inner_smul_left, hu_norm]
  have hv₂_u : inner ℝ v₂ u = 0 := by
    simp [v₂, inner_sub_left, inner_smul_left, hu_norm]
  have hw_sub : B - A = ‖w‖ • u := hw_eq
  have hCD : C - D = (v₂ - v₁) + (‖w‖ + inner ℝ (C - B) u - inner ℝ (D - A) u) • u := by
    have h1 : C - D = (C - B) + (B - A) - (D - A) := by abel
    rw [h1, hw_sub]
    simp only [v₁, v₂]
    module
  have hv_eq :
      v₂ - v₁ = (t * ‖w‖ - (‖w‖ + inner ℝ (C - B) u - inner ℝ (D - A) u)) • u := by
    have h2 : C - D = (t * ‖w‖) • u := by
      conv_lhs => rw [ht, hw_eq]
      module
    rw [h2] at hCD
    have h3 : v₂ - v₁ =
        (t * ‖w‖) • u - (‖w‖ + inner ℝ (C - B) u - inner ℝ (D - A) u) • u :=
      eq_sub_of_add_eq hCD.symm
    rw [h3, ← sub_smul]
  have hcoef : t * ‖w‖ - (‖w‖ + inner ℝ (C - B) u - inner ℝ (D - A) u) = 0 := by
    have h0 : inner ℝ (v₂ - v₁) u = 0 := by rw [inner_sub_left, hv₂_u, hv₁_u, sub_zero]
    rw [hv_eq, inner_smul_left, RCLike.conj_to_real, huu, mul_one] at h0
    exact h0
  have hv12 : v₁ = v₂ := by
    have : v₂ - v₁ = 0 := by rw [hv_eq, hcoef, zero_smul]
    exact (sub_eq_zero.mp this).symm
  have hnv1 : inner ℝ v₁ v₁ = (3 / 4 : ℝ) * ‖D - A‖ ^ 2 := by
    rw [show v₁ = (D - A) - inner ℝ (D - A) u • u from rfl,
      inner_sub_proj_self (D - A) u huu, hDA_u]
    ring
  have hnv2 : inner ℝ v₂ v₂ = (3 / 4 : ℝ) * ‖C - B‖ ^ 2 := by
    rw [show v₂ = (C - B) - inner ℝ (C - B) u • u from rfl,
      inner_sub_proj_self (C - B) u huu, hCB_u]
    ring
  rw [hv12, hnv2] at hnv1
  have hsq : ‖D - A‖ ^ 2 = ‖C - B‖ ^ 2 := by linarith
  have hlen : ‖D - A‖ = ‖B - C‖ := by
    rw [← norm_sub_rev C B]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨hlen, ?_⟩
  have hCD_len : ‖C - D‖ = t * ‖w‖ := by
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  rw [hDA_u, hCB_u] at hcoef
  have hCB_len : ‖C - B‖ = ‖B - C‖ := norm_sub_rev C B
  have hw_len : ‖B - A‖ = ‖w‖ := rfl
  linarith

/-- Concrete non-vacuity witness for `isosceles_trapezium_sides` in `EuclideanSpace ℝ (Fin 2)`
(`Shadows.tex:953-956`). -/
theorem isosceles_trapezium_sides_nonvacuous :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
    let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, Real.sqrt 3]
    let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 3]
    A ≠ B ∧ D ≠ A ∧ C ≠ B ∧ (∃ t : ℝ, 0 ≤ t ∧ C - D = t • (B - A)) ∧
      InnerProductGeometry.angle (D - A) (B - A) = Real.pi / 3 ∧
      InnerProductGeometry.angle (C - B) (A - B) = Real.pi / 3 := by
  dsimp only
  set A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  set B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
  set C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, Real.sqrt 3]
  set D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 3]
  have hAB : A ≠ B := fun h ↦ by
    have := congrArg (·.ofLp 0) h; norm_num [A, B] at this
  have hDA : D ≠ A := fun h ↦ by
    have := congrArg (·.ofLp 0) h; norm_num [D, A] at this
  have hCB : C ≠ B := fun h ↦ by
    have := congrArg (·.ofLp 0) h; norm_num [C, B] at this
  have hpar : ∃ t : ℝ, 0 ≤ t ∧ C - D = t • (B - A) := by
    refine ⟨2 / 3, by norm_num, ?_⟩
    apply PiLp.ext; intro i; fin_cases i <;> norm_num [A, B, C, D]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq (x₀ x₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
      (hv0 : v.ofLp 0 = x₀) (hv1 : v.ofLp 1 = x₁) : ‖v‖ = Real.sqrt (x₀ ^ 2 + x₁ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv0, hv1, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hDA_n : ‖D - A‖ = 2 := by
    rw [hnorm_sq 1 (Real.sqrt 3) _ (by norm_num [D, A]) (by norm_num [D, A]), hsq3,
      show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBA_n : ‖B - A‖ = 6 := by
    rw [hnorm_sq 6 0 _ (by norm_num [B, A]) (by norm_num [B, A]),
      show (6 : ℝ) ^ 2 + 0 ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hCB_n : ‖C - B‖ = 2 := by
    rw [hnorm_sq (-1) (Real.sqrt 3) _ (by norm_num [C, B]) (by norm_num [C, B]), hsq3,
      show (-1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAB_n : ‖A - B‖ = 6 := by
    rw [norm_sub_rev]; exact hBA_n
  have hinner_A : inner ℝ (D - A) (B - A) = 6 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [A, B, D]
  have hinner_B : inner ℝ (C - B) (A - B) = 6 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [A, B, C]; norm_num
  have harccos : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨hAB, hDA, hCB, hpar, ?_, ?_⟩
  · rw [InnerProductGeometry.angle, hinner_A, hDA_n, hBA_n,
      show (6 : ℝ) / (2 * 6) = 1 / 2 by norm_num, harccos]
  · rw [InnerProductGeometry.angle, hinner_B, hCB_n, hAB_n,
      show (6 : ℝ) / (2 * 6) = 1 / 2 by norm_num, harccos]

/-- Lemma `triangles` (equilateral part, `Shadows.tex:970`): a triangle with two angles equal to
`π / 3` is equilateral. -/
theorem equilateral_of_angles_pi_div_three {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A B C : V}
    (hA : InnerProductGeometry.angle (B - A) (C - A) = Real.pi / 3)
    (hB : InnerProductGeometry.angle (C - B) (A - B) = Real.pi / 3) :
    ‖B - A‖ = ‖C - B‖ ∧ ‖C - B‖ = ‖A - C‖ := by
  set x : V := B - A
  set y : V := C - A
  have hpi : Real.pi / 2 ≠ Real.pi / 3 := by linarith [Real.pi_pos]
  have hy : y ≠ 0 := fun hy0 ↦ by
    rw [hy0, InnerProductGeometry.angle_zero_right] at hA
    exact hpi hA
  have hxy : InnerProductGeometry.angle x y = Real.pi / 3 := hA
  have hxx_y : InnerProductGeometry.angle x (x - y) = Real.pi / 3 := by
    rw [show x - y = B - C by simp [x, y], InnerProductGeometry.angle_comm,
      ← InnerProductGeometry.angle_neg_neg, neg_sub, show -x = A - B by simp [x]]
    exact hB
  have hsum := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi x hy
  have hyy_x : InnerProductGeometry.angle y (y - x) = Real.pi / 3 := by linarith
  have hne_pi : InnerProductGeometry.angle x y ≠ Real.pi := by
    rw [hxy]; linarith [Real.pi_pos]
  have hlen1 : ‖x‖ = ‖y‖ :=
    InnerProductGeometry.norm_eq_of_angle_sub_eq_angle_sub_rev_of_angle_ne_pi
      (by rw [hxx_y, hyy_x]) hne_pi
  have hne_pi2 : InnerProductGeometry.angle (-x) (y - x) ≠ Real.pi := by
    have : InnerProductGeometry.angle (-x) (y - x) = Real.pi / 3 := by
      have hyx : y - x = C - B := by simp [x, y]
      have hnx : -x = A - B := by simp [x]
      rw [InnerProductGeometry.angle_comm, hyx, hnx]; exact hB
    rw [this]; linarith [Real.pi_pos]
  have hlen2 : ‖-x‖ = ‖y - x‖ := by
    refine InnerProductGeometry.norm_eq_of_angle_sub_eq_angle_sub_rev_of_angle_ne_pi ?_ hne_pi2
    rw [show (-x) - (y - x) = -y by abel, InnerProductGeometry.angle_neg_neg, hxy,
      show (y - x) - (-x) = y by abel, InnerProductGeometry.angle_comm, hyy_x]
  rw [norm_neg] at hlen2
  have hlen_CB : ‖B - A‖ = ‖C - B‖ := by simpa [x, y, sub_sub_sub_cancel_right] using hlen2
  have hlen_AC : ‖B - A‖ = ‖A - C‖ := by simpa [x, y, norm_sub_rev] using hlen1
  exact ⟨hlen_CB, hlen_CB.symm.trans hlen_AC⟩

/-! ### Proposition `correctcoords` (`Shadows.tex:934-942, 975-994`) -/

private theorem normalFormWord_map_add (i : ZMod 3) (ν μ : ℕ) :
    (normalFormWord 0 ν μ).map (· + i) = normalFormWord i ν μ := by
  rw [normalFormWord_def, normalFormWord_def, List.map_append, map_add_gammaWord,
    map_add_deltaWord, zero_add, zero_add]
  congr 2; ring

private theorem maxDecPrefixLen_deltaWord (a : ZMod 3) (m : ℕ) :
    maxDecPrefixLen (deltaWord a m) = m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [deltaWord_succ, deltaWord_succ, maxDecPrefixLen_cons_cons,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← deltaWord_succ, ih (a - 1)]

private theorem maxDecPrefixLen_normalFormWord_zero {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    maxDecPrefixLen (normalFormWord 0 ν μ) = if ν = 1 then μ + 1 else 1 := by
  rcases Nat.lt_trichotomy ν 1 with h0 | rfl | h2
  · omega
  · have h : normalFormWord 0 1 μ = deltaWord 0 (μ + 1) := by
      rw [normalFormWord_def, gammaWord_succ, gammaWord_zero, List.singleton_append,
        deltaWord_succ, show (0 : ZMod 3) + (1 : ℕ) + 1 = (0 : ZMod 3) - 1 by decide]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h, maxDecPrefixLen_deltaWord]
  · obtain ⟨ν', rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), normalFormWord_def, gammaWord_succ,
      gammaWord_succ, List.cons_append, List.cons_append, maxDecPrefixLen_cons_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) + 1 ≠ 0 - 1))]

private theorem wordStartsDec_normalFormWord_zero {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordStartsDec (normalFormWord 0 ν μ) = false := by
  obtain ⟨ν', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
  have hnf : normalFormWord 0 (ν' + 1) μ =
      0 :: (gammaWord (0 + 1) ν' ++ deltaWord (0 + (ν' + 1 : ℕ) + 1) μ) := by
    rw [normalFormWord_def, gammaWord_succ, List.cons_append]
  conv_lhs => rw [hnf, wordStartsDec_cons, ← hnf]
  rw [maxDecPrefixLen_normalFormWord_zero hν μ, length_normalFormWord]
  split_ifs with h
  · have h0 : ν' = 0 := by omega
    simp [h0, show 1 + μ = μ + 1 by omega]
  · simp [Nat.not_even_one]

/-- Region identification on normal-form words (`Shadows.tex:976-979, 993`). -/
theorem wordRegion_normalFormWord (i : ZMod 3) {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordRegion (normalFormWord i ν μ) = some i := by
  have h0 : wordRegion (normalFormWord 0 ν μ) = some 0 := by
    obtain ⟨ν', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
    have hnf : normalFormWord 0 (ν' + 1) μ =
        0 :: (gammaWord (0 + 1) ν' ++ deltaWord (0 + (ν' + 1 : ℕ) + 1) μ) := by
      rw [normalFormWord_def, gammaWord_succ, List.cons_append]
    have hsd := wordStartsDec_normalFormWord_zero hν μ
    conv_lhs at hsd => rw [hnf, wordStartsDec_cons, ← hnf]
    rw [decide_eq_false_iff_not] at hsd
    conv_lhs => rw [hnf, wordRegion_cons, ← hnf]
    simp only [hsd, ↓reduceIte]
  rw [← normalFormWord_map_add, wordRegion_map_add, h0]
  simp

private theorem maxIncPrefixLen_gammaWord_append_deltaWord (i : ZMod 3) {ν : ℕ} (hν : 0 < ν)
    (μ : ℕ) : maxIncPrefixLen (gammaWord i ν ++ deltaWord (i + ν + 1) μ) = ν := by
  induction ν generalizing i with
  | zero => exact absurd hν (Nat.lt_irrefl 0)
  | succ ν ih =>
    cases ν with
    | zero =>
      cases μ with
      | zero => simp
      | succ μ' =>
        rw [gammaWord_succ, gammaWord_zero, deltaWord_succ, List.singleton_append,
          maxIncPrefixLen_cons_cons, ite_eq_right_iff.mpr (fun h ↦ by
            have h' : (1 : ZMod 3) = 0 := by linear_combination h
            exact absurd h' (by decide))]
    | succ ν' =>
      rw [gammaWord_succ, gammaWord_succ, List.cons_append, List.cons_append,
        maxIncPrefixLen_cons_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ← List.cons_append, ← gammaWord_succ,
        show i + ((ν' + 2 : ℕ) : ZMod 3) + 1 = (i + 1) + ((ν' + 1 : ℕ) : ZMod 3) + 1 by
          push_cast; ring,
        ih (i + 1) (Nat.succ_pos ν')]

private theorem decIncBlocks_deltaWord (a : ZMod 3) (μ : ℕ) :
    decIncBlocks (deltaWord a μ) = if μ = 0 then [] else [μ] := by
  cases μ with
  | zero => simp
  | succ μ' =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero μ')),
      deltaWord_succ, decIncBlocks_cons, ← deltaWord_succ,
      maxDecPrefixLen_deltaWord, show (deltaWord a (μ' + 1)).drop (μ' + 1) = [] by
        rw [List.drop_eq_nil_iff, length_deltaWord],
      incDecBlocks_nil]

private theorem incDecBlocks_normalFormWord_zero {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    incDecBlocks (normalFormWord 0 ν μ) = if μ = 0 then [ν] else [ν, μ] := by
  obtain ⟨ν', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
  have hnf : normalFormWord 0 (ν' + 1) μ =
      0 :: (gammaWord (0 + 1) ν' ++ deltaWord (0 + (ν' + 1 : ℕ) + 1) μ) := by
    rw [normalFormWord_def, gammaWord_succ, List.cons_append]
  conv_lhs => rw [hnf, incDecBlocks_cons, ← hnf, normalFormWord_def]
  rw [maxIncPrefixLen_gammaWord_append_deltaWord 0 hν μ,
    List.drop_append_of_le_length (by rw [length_gammaWord]),
    List.drop_eq_nil_iff.mpr (by rw [length_gammaWord]),
    List.nil_append, decIncBlocks_deltaWord]
  split_ifs <;> rfl

private theorem wordXY_normalFormWord_zero {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordXY (normalFormWord 0 ν μ) =
      if μ = 0 ∧ Odd ν then ((ν : ℤ) + 1, -1) else ((ν : ℤ), (μ : ℤ)) := by
  have hsd := wordStartsDec_normalFormWord_zero hν μ
  have hib := incDecBlocks_normalFormWord_zero hν μ
  have hinc : wordIncCount (normalFormWord 0 ν μ) = ν := by
    rw [wordIncCount_def, hsd, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), hib]
    split_ifs <;> simp
  have hodd : wordEndsOddInc (normalFormWord 0 ν μ) = decide (μ = 0 ∧ Odd ν) := by
    rw [wordEndsOddInc_def, hsd, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), hib]
    split_ifs with hm
    · by_cases h : ν % 2 = 1 <;> simp [hm, h, Nat.odd_iff]
    · simp [hm]
  rw [wordXY_def, hinc, hodd, length_normalFormWord]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rcases h with ⟨rfl, _⟩; simp
  · simp

private theorem wordsToCoords_normalFormWord_eq_apply (i : ZMod 3) {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordsToCoords (normalFormWord i ν μ) =
      applyRegionFormula i (wordXY (normalFormWord 0 ν μ)).1 (wordXY (normalFormWord 0 ν μ)).2 := by
  have h0 : wordRegion (normalFormWord 0 ν μ) = some 0 := wordRegion_normalFormWord 0 hν μ
  rw [← normalFormWord_map_add, wordsToCoords_map_add]
  simp only [h0, zero_add]

private theorem even_applyRegionFormula_fst (j : ZMod 3) (x y : ℤ) :
    Even (applyRegionFormula j x y).1 := by
  rcases zmod3_cases_alg j with rfl | rfl | rfl <;>
    simp only [applyRegionFormula_zero, applyRegionFormula_one, applyRegionFormula_two] <;>
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;>
    simp only [hx, hy, ↓reduceIte, Int.even_iff] <;> omega

/-- Every output of `wordsToCoords` has an even first coordinate. -/
theorem even_wordsToCoords (ω : List (ZMod 3)) : Even (wordsToCoords ω).1 := by
  rw [wordsToCoords_def]
  cases wordRegion ω with
  | none => simp
  | some j => exact even_applyRegionFormula_fst j _ _

/-- `wordsToCoords` outputs an even first coordinate on every `normalFormWord i ν μ` (`ν > 0`). -/
theorem wordsToCoords_normalFormWord_even (i : ZMod 3) {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    Even (wordsToCoords (normalFormWord i ν μ)).1 := by
  rw [wordsToCoords_normalFormWord_eq_apply i hν μ]
  exact even_applyRegionFormula_fst _ _ _

private theorem int_even_natCast_iff {n : ℕ} : (n : ℤ) % 2 = 0 ↔ Even n := by
  rw [← Int.even_iff, Int.even_natCast]

private theorem epsParity_eq_ite (m : ℤ) : epsParity m = if m % 2 = 0 then 0 else 1 := by
  simp [epsParity_def, Int.even_iff]

/-- Explicit closed-form output of `wordsToCoords (normalFormWord 0 ν μ)` (`ν > 0`). -/
theorem wordsToCoords_normalFormWord_zero {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordsToCoords (normalFormWord 0 ν μ) =
      if Even ν then ((ν : ℤ), (μ : ℤ)) else coordInv (ν : ℤ) (μ : ℤ) := by
  rw [wordsToCoords_normalFormWord_eq_apply 0 hν μ, wordXY_normalFormWord_zero hν μ,
    applyRegionFormula_zero]
  by_cases hνe : Even ν
  · have hno : ¬Odd ν := Nat.not_odd_iff_even.mpr hνe
    simp only [hνe, hno, and_false, ↓reduceIte, int_even_natCast_iff.mpr hνe]
  · have hνo : Odd ν := Nat.not_even_iff_odd.mp hνe
    cases μ with
    | zero =>
      have hev : ((ν : ℤ) + 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hνo; omega
      simp [hνe, hνo, hev, coordInv_def]
    | succ μ' =>
      have hne : ((ν : ℤ)) % 2 ≠ 0 := mt int_even_natCast_iff.mp hνe
      simp [hνe, hne, coordInv_def, epsParity_eq_ite]

private theorem wordsToCoords_normalFormWord_one {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordsToCoords (normalFormWord 1 ν μ) =
      if Even ν then (-(ν : ℤ) - (μ : ℤ) + epsParity μ, (ν : ℤ) - epsParity μ)
      else (1 - (ν : ℤ), (ν : ℤ) + (μ : ℤ)) := by
  rw [wordsToCoords_normalFormWord_eq_apply 1 hν μ, wordXY_normalFormWord_zero hν μ,
    applyRegionFormula_one]
  by_cases hνe : Even ν
  · have hno : ¬Odd ν := Nat.not_odd_iff_even.mpr hνe
    simp [hνe, hno, int_even_natCast_iff.mpr hνe, epsParity_eq_ite]
  · have hνo : Odd ν := Nat.not_even_iff_odd.mp hνe
    cases μ with
    | zero =>
      have hev : ((ν : ℤ) + 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hνo; omega
      simp [hνe, hνo, hev, show -(ν : ℤ) + 1 = 1 - (ν : ℤ) by ring]
    | succ μ' =>
      have hne : ((ν : ℤ)) % 2 ≠ 0 := mt int_even_natCast_iff.mp hνe
      simp [hνe, hne]

private theorem wordsToCoords_normalFormWord_two {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    wordsToCoords (normalFormWord 2 ν μ) =
      if Even ν then ((μ : ℤ) + epsParity μ, -(ν : ℤ) - (μ : ℤ))
      else (-(μ : ℤ) - epsParity μ, -(ν : ℤ) + epsParity μ) := by
  rw [wordsToCoords_normalFormWord_eq_apply 2 hν μ, wordXY_normalFormWord_zero hν μ,
    applyRegionFormula_two]
  by_cases hνe : Even ν
  · have hno : ¬Odd ν := Nat.not_odd_iff_even.mpr hνe
    simp [hνe, hno, int_even_natCast_iff.mpr hνe, epsParity_eq_ite]
  · have hνo : Odd ν := Nat.not_even_iff_odd.mp hνe
    cases μ with
    | zero =>
      have hev : ((ν : ℤ) + 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hνo; omega
      simp [hνe, hνo, hev]
    | succ μ' =>
      have hne : ((ν : ℤ)) % 2 ≠ 0 := mt int_even_natCast_iff.mp hνe
      simp [hνe, hne, epsParity_eq_ite]

private noncomputable def rot120Loc (x : E) : E :=
  vecE (x.1.ofLp 1 + 1 / 3) (x.1.ofLp 2 + 1 / 3) (x.1.ofLp 0 - 2 / 3) (by
    have := E_sum_coords x; linarith)

private theorem rot120Loc_s (i : ZMod 3) (x : E) :
    rot120Loc ((toAffineWeyl (s i)).1 x) = (toAffineWeyl (s (i + 1))).1 (rot120Loc x) := by
  rcases zmod3_cases_alg i with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 1 = 1 by decide]; apply E_ext <;>
      simp [rot120Loc, toAffineWeyl_s0, toAffineWeyl_s1,
        affineRefl_rootAlphaBeta_coord, affineRefl_rootBeta_coord] <;> ring
  · rw [show (1 : ZMod 3) + 1 = 2 by decide]; apply E_ext <;>
      simp [rot120Loc, toAffineWeyl_s1, toAffineWeyl_s2,
        affineRefl_rootBeta_coord, affineRefl_rootAlpha_coord]
  · rw [show (2 : ZMod 3) + 1 = 0 by decide]; apply E_ext <;>
      simp [rot120Loc, toAffineWeyl_s2, toAffineWeyl_s0,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord] <;> ring

private theorem barycenter0_coords :
    barycenter0.1.ofLp 0 = 1 / 3 ∧ barycenter0.1.ofLp 1 = 0 ∧ barycenter0.1.ofLp 2 = -1 / 3 := by
  have hnf := (inner_barycenter_normalFormWord_zero 0 0).1 (by decide)
  simp only [normalFormWord_def, gammaWord_zero, deltaWord_zero, List.nil_append, cs.wordProd_nil,
    barycenter_one, Nat.cast_zero, zero_div, zero_add, show Even (0 : ℕ) by decide,
    ↓reduceIte] at hnf
  have := inner_rootBeta barycenter0; have := inner_rootAlphaBeta barycenter0
  have := E_sum_coords barycenter0; exact ⟨by linarith, by linarith, by linarith⟩

private theorem barycenter_shiftAut_one_loc (w : W) :
    barycenter (shiftAut 1 w) = rot120Loc (barycenter w) := by
  refine cs.simple_induction_left
    (p := fun x ↦ barycenter (shiftAut 1 x) = rot120Loc (barycenter x)) w ?_ ?_
  · simp only [map_one, barycenter_one]
    have hb0 := barycenter0_coords
    apply E_ext <;>
      simp only [rot120Loc, vecE_coord0, vecE_coord1, vecE_coord2, hb0.1, hb0.2.1, hb0.2.2] <;>
      norm_num
  · intro x i ih
    rw [← s_def, map_mul, shiftAut_simple, barycenter_mul, barycenter_mul, ih, rot120Loc_s]

private theorem inner_rot120Loc (x : E) :
    inner ℝ (rot120Loc x) rootAlphaBeta = -inner ℝ x rootAlpha + 1 ∧
    inner ℝ (rot120Loc x) rootBeta = -inner ℝ x rootAlphaBeta + 1 ∧
    inner ℝ (rot120Loc (rot120Loc x)) rootAlphaBeta = -inner ℝ x rootBeta + 1 ∧
    inner ℝ (rot120Loc (rot120Loc x)) rootBeta = inner ℝ x rootAlpha := by
  rw [inner_rootAlphaBeta, inner_rootBeta, inner_rootAlpha, inner_rootAlphaBeta, inner_rootBeta,
    inner_rootAlphaBeta, inner_rootBeta]
  simp only [rot120Loc, vecE_coord0, vecE_coord1, vecE_coord2]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem eq_of_inner_alphaBeta_beta {u v : W}
    (h1 : inner ℝ (barycenter u) rootAlphaBeta = inner ℝ (barycenter v) rootAlphaBeta)
    (h2 : inner ℝ (barycenter u) rootBeta = inner ℝ (barycenter v) rootBeta) : u = v := by
  rw [inner_rootAlphaBeta, inner_rootAlphaBeta] at h1
  rw [inner_rootBeta, inner_rootBeta] at h2
  have hs1 := E_sum_coords (barycenter u)
  have hs2 := E_sum_coords (barycenter v)
  exact barycenter_injective (E_ext (by linarith) (by linarith) (by linarith))

private theorem normalFormWord_shift1 (i : ZMod 3) (ν μ : ℕ) :
    cs.wordProd (normalFormWord (i + 1) ν μ) =
      shiftAut 1 (cs.wordProd (normalFormWord i ν μ)) := by
  rw [shiftAut_wordProd, normalFormWord_def, normalFormWord_def, List.map_append,
    map_add_gammaWord, map_add_deltaWord]
  congr 3; ring

private theorem normalFormWord_shift2 (ν μ : ℕ) :
    cs.wordProd (normalFormWord 2 ν μ) =
      shiftAut 1 (shiftAut 1 (cs.wordProd (normalFormWord 0 ν μ))) := by
  rw [show (2 : ZMod 3) = (0 + 1) + 1 by decide, normalFormWord_shift1, normalFormWord_shift1]

private theorem epsParity_sub_even {m k : ℤ} (hk : Even k) : epsParity (m - k) = epsParity m := by
  obtain ⟨t, rfl⟩ := hk
  rw [show m - (t + t) = m + 2 * (-t) by ring, epsParity_add_two_mul]

private theorem epsParity_add_even {m k : ℤ} (hk : Even k) : epsParity (m + k) = epsParity m := by
  obtain ⟨t, rfl⟩ := hk
  rw [show m + (t + t) = m + 2 * t by ring, epsParity_add_two_mul]

private theorem epsParity_neg (m : ℤ) : epsParity (-m) = epsParity m := by
  simp [epsParity_def]

/-- Proposition `correctcoords` (`Shadows.tex:934-942, 975-994`): `coordEven` of the coordinates
computed by `wordsToCoords` on `normalFormWord i ν μ` (`ν > 0`) equals its group product. -/
theorem coordEven_wordsToCoords_normalFormWord (i : ZMod 3) {ν : ℕ} (hν : 0 < ν) (μ : ℕ) :
    coordEven (wordsToCoords (normalFormWord i ν μ)).1
        (wordsToCoords (normalFormWord i ν μ)).2 =
      cs.wordProd (normalFormWord i ν μ) := by
  have hev_out := wordsToCoords_normalFormWord_even i hν μ
  suffices h :
      inner ℝ (barycenter (coordEven (wordsToCoords (normalFormWord i ν μ)).1
          (wordsToCoords (normalFormWord i ν μ)).2)) rootAlphaBeta =
        inner ℝ (barycenter (cs.wordProd (normalFormWord i ν μ))) rootAlphaBeta ∧
      inner ℝ (barycenter (coordEven (wordsToCoords (normalFormWord i ν μ)).1
          (wordsToCoords (normalFormWord i ν μ)).2)) rootBeta =
        inner ℝ (barycenter (cs.wordProd (normalFormWord i ν μ))) rootBeta from
    eq_of_inner_alphaBeta_beta h.1 h.2
  have hib := inner_barycenter_coordEven hev_out (wordsToCoords (normalFormWord i ν μ)).2
  have hnf0 := inner_barycenter_normalFormWord_zero ν μ
  have hal_eq : inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlpha =
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta -
        inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootBeta := by
    simp only [inner_rootAlpha, inner_rootAlphaBeta, inner_rootBeta]; ring
  rcases zmod3_cases_alg i with rfl | rfl | rfl
  · rw [wordsToCoords_normalFormWord_zero hν μ] at hib ⊢
    rcases Nat.even_or_odd ν with hνe | hνo
    · simp only [hνe, ↓reduceIte] at hib ⊢
      obtain ⟨h1, h2⟩ := hnf0.1 hνe
      simp only [epsParity_def, Int.even_natCast] at hib
      split_ifs at h1 h2 hib <;> push_cast at h1 h2 hib ⊢ <;>
        exact ⟨by linarith [hib.1], by linarith [hib.2.1]⟩
    · have hne : ¬Even ν := Nat.not_even_iff_odd.mpr hνo
      simp only [hne, ↓reduceIte, coordInv_fst, coordInv_snd] at hib ⊢
      obtain ⟨h1, h2⟩ := hnf0.2 hνo
      have hep : epsParity (-(μ : ℤ) - 1) = 1 - epsParity μ := by
        linarith [epsParity_add_neg_sub_one (μ : ℤ)]
      rw [hep] at hib
      simp only [epsParity_def, Int.even_natCast] at hib ⊢
      split_ifs at h1 h2 hib ⊢ <;> push_cast at h1 h2 hib ⊢ <;>
        exact ⟨by linarith [hib.1], by linarith [hib.2.1]⟩
  · rw [wordsToCoords_normalFormWord_one hν μ] at hib ⊢
    rw [show (1 : ZMod 3) = 0 + 1 by decide, normalFormWord_shift1 0,
      barycenter_shiftAut_one_loc]
    have hrot := inner_rot120Loc (barycenter (cs.wordProd (normalFormWord 0 ν μ)))
    rcases Nat.even_or_odd ν with hνe | hνo
    · simp only [hνe, ↓reduceIte] at hib ⊢
      obtain ⟨h1, h2⟩ := hnf0.1 hνe
      have hν_int : Even (ν : ℤ) := by rwa [Int.even_natCast]
      have hep : epsParity ((ν : ℤ) - epsParity (μ : ℤ)) = epsParity (μ : ℤ) := by
        rw [sub_eq_add_neg, add_comm, epsParity_add_even hν_int, epsParity_neg]
        rcases epsParity_zero_or_one (μ : ℤ) with hm | hm <;> simp [hm]
      rw [hep] at hib
      simp only [epsParity_def, Int.even_natCast] at hib ⊢
      split_ifs at h1 h2 hib ⊢ <;> push_cast at h1 h2 hib ⊢ <;>
        exact ⟨by linarith [hib.1, hrot.1, hal_eq], by linarith [hib.2.1, hrot.2.1]⟩
    · have hne : ¬Even ν := Nat.not_even_iff_odd.mpr hνo
      simp only [hne, ↓reduceIte] at hib ⊢
      obtain ⟨h1, h2⟩ := hnf0.2 hνo
      have hep : epsParity ((ν : ℤ) + (μ : ℤ)) = 1 - epsParity (μ : ℤ) := by
        obtain ⟨k, rfl⟩ := hνo
        rw [show ((2 * k + 1 : ℕ) : ℤ) + (μ : ℤ) = (μ : ℤ) + 1 + 2 * (k : ℤ) by
            push_cast; ring,
          epsParity_add_two_mul, show (μ : ℤ) + 1 = -(-((μ : ℤ)) - 1) by ring, epsParity_neg]
        linarith [epsParity_add_neg_sub_one (μ : ℤ)]
      rw [hep] at hib
      simp only [epsParity_def, Int.even_natCast] at hib
      split_ifs at h1 h2 hib <;> push_cast at h1 h2 hib ⊢ <;>
        exact ⟨by linarith [hib.1, hrot.1, hal_eq], by linarith [hib.2.1, hrot.2.1]⟩
  · rw [wordsToCoords_normalFormWord_two hν μ] at hib ⊢
    rw [normalFormWord_shift2, barycenter_shiftAut_one_loc, barycenter_shiftAut_one_loc]
    have hrot := inner_rot120Loc (barycenter (cs.wordProd (normalFormWord 0 ν μ)))
    rcases Nat.even_or_odd ν with hνe | hνo
    · simp only [hνe, ↓reduceIte] at hib ⊢
      obtain ⟨h1, h2⟩ := hnf0.1 hνe
      have hν_int : Even (ν : ℤ) := by rwa [Int.even_natCast]
      have hep : epsParity (-(ν : ℤ) - (μ : ℤ)) = epsParity (μ : ℤ) := by
        rw [show -(ν : ℤ) - (μ : ℤ) = -(μ : ℤ) - (ν : ℤ) by ring,
          epsParity_sub_even hν_int, epsParity_neg]
      rw [hep] at hib
      simp only [epsParity_def, Int.even_natCast] at hib ⊢
      split_ifs at h1 h2 hib ⊢ <;> push_cast at h1 h2 hib ⊢ <;>
        exact ⟨by linarith [hib.1, hrot.2.2.1], by linarith [hib.2.1, hrot.2.2.2, hal_eq]⟩
    · have hne : ¬Even ν := Nat.not_even_iff_odd.mpr hνo
      simp only [hne, ↓reduceIte] at hib ⊢
      obtain ⟨h1, h2⟩ := hnf0.2 hνo
      have hep : epsParity (-(ν : ℤ) + epsParity (μ : ℤ)) = 1 - epsParity (μ : ℤ) := by
        obtain ⟨k, rfl⟩ := hνo
        rw [show -((2 * k + 1 : ℕ) : ℤ) + epsParity (μ : ℤ) =
            (epsParity (μ : ℤ) - 1) + 2 * (-(k : ℤ)) by push_cast; ring,
          epsParity_add_two_mul]
        simp only [epsParity_def, Int.even_natCast]
        by_cases hm : Even μ <;> simp [hm]
      rw [hep] at hib
      simp only [epsParity_def, Int.even_natCast] at hib ⊢
      split_ifs at h1 h2 hib ⊢ <;> push_cast at h1 h2 hib ⊢ <;>
        exact ⟨by linarith [hib.1, hrot.2.2.1], by linarith [hib.2.1, hrot.2.2.2, hal_eq]⟩

/-! ### Lemma `cover` (`Shadows.tex:998-1032`), Main Theorem, and Theorem 1.1 -/

private theorem cover_case_res (i : ZMod 3) {ν : ℕ} (hν : 0 < ν) (μ : ℕ) {n m : ℤ}
    (hw : wordsToCoords (normalFormWord i ν μ) = (n, m)) :
    wordsToCoords (normalFormWord i ν μ) = (n, m) ∧
      cs.wordProd (normalFormWord i ν μ) = coordEven n m := by
  refine ⟨hw, ?_⟩
  have hc := coordEven_wordsToCoords_normalFormWord i hν μ
  rw [hw] at hc
  exact hc.symm

/-- Lemma `cover` (`Shadows.tex:998-1032`, repaired Cases 2, 5, 7): every nonzero even coordinate
pair `(n, m)` is the `wordsToCoords` image of a normal-form word `γᵢ(ν) δ_{i+ν+1}(μ)` (`ν > 0`),
which represents `coordEven n m`. -/
theorem wordsToCoords_normalFormWord_surjective {n m : ℤ} (hn : Even n)
    (hne : (n, m) ≠ (0, 0)) :
    ∃ (i : ZMod 3) (ν μ : ℕ), 0 < ν ∧
      wordsToCoords (normalFormWord i ν μ) = (n, m) ∧
      cs.wordProd (normalFormWord i ν μ) = coordEven n m := by
  have hep_cases := epsParity_zero_or_one m
  by_cases hn_pos : 0 < n
  · by_cases hm_nonneg : 0 ≤ m
    · refine ⟨0, n.toNat, m.toNat, by omega, cover_case_res 0 (by omega) m.toNat ?_⟩
      have hev : Even n.toNat := by
        rw [← Int.even_natCast, Int.toNat_of_nonneg hn_pos.le]; exact hn
      rw [wordsToCoords_normalFormWord_zero (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      apply Prod.ext <;> omega
    · by_cases hm_ge : -n ≤ m
      · set ν := (n + m - epsParity m + 1).toNat
        set μ := (-m - 1).toNat
        have hν : 0 < ν := by
          by_cases hm_eq : m = -n
          · have hm_ev : Even m := by rw [hm_eq]; exact hn.neg
            have hm_ep : epsParity m = 0 := by simp [epsParity_def, hm_ev]
            omega
          · rcases hep_cases with h | h <;> omega
        refine ⟨0, ν, μ, hν, cover_case_res 0 hν μ ?_⟩
        have hno : ¬Even ν := by
          intro h
          have h1 : Even (ν : ℤ) := by rwa [Int.even_natCast]
          have h2 : Even (n + m - epsParity m) := by
            rw [add_sub_assoc]; exact hn.add (even_sub_epsParity m)
          have h3 : Even (1 : ℤ) := by
            have heq : (1 : ℤ) = (ν : ℤ) - (n + m - epsParity m) := by dsimp [ν]; omega
            rw [heq]; exact h1.sub h2
          exact absurd h3 (by decide)
        rw [wordsToCoords_normalFormWord_zero hν, ite_eq_right_iff.mpr (fun h ↦ absurd h hno),
          coordInv_def]
        have hep : epsParity (μ : ℤ) = 1 - epsParity m := by
          have hμ : (μ : ℤ) = -m - 1 := by dsimp [μ]; omega
          rw [hμ]; linarith [epsParity_add_neg_sub_one m]
        rw [hep]
        apply Prod.ext <;> dsimp only [ν, μ] <;> omega
      · set ν := (-m - n + epsParity m).toNat
        set μ := (n - epsParity m).toNat
        have hν : 0 < ν := by rcases hep_cases with h | h <;> omega
        refine ⟨2, ν, μ, hν, cover_case_res 2 hν μ ?_⟩
        have hev : Even ν := by
          rw [← Int.even_natCast, show (ν : ℤ) = -(m - epsParity m) - n by dsimp [ν]; omega]
          exact (even_sub_epsParity m).neg.sub hn
        rw [wordsToCoords_normalFormWord_two hν, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
        have hep : epsParity (μ : ℤ) = epsParity m := by
          rw [show (μ : ℤ) = -epsParity m + n by dsimp [μ]; omega, epsParity_add_even hn,
            epsParity_neg]
          rcases hep_cases with h | h <;> simp [h]
        rw [hep]
        apply Prod.ext <;> dsimp only [ν, μ] <;> rcases hep_cases with h | h <;> omega
  · by_cases hm_pos : 0 < m
    · by_cases hm_le : m ≤ -n
      · set ν := (m + epsParity m).toNat
        set μ := (-n - m).toNat
        have hν : 0 < ν := by rcases hep_cases with h | h <;> omega
        refine ⟨1, ν, μ, hν, cover_case_res 1 hν μ ?_⟩
        have hev : Even ν := by
          rw [← Int.even_natCast, show (ν : ℤ) = m + epsParity m by dsimp [ν]; omega]
          exact even_add_epsParity m
        rw [wordsToCoords_normalFormWord_one hν, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
        have hep : epsParity (μ : ℤ) = epsParity m := by
          rw [show (μ : ℤ) = -m - n by dsimp [μ]; omega, epsParity_sub_even hn, epsParity_neg]
        rw [hep]
        apply Prod.ext <;> dsimp only [ν, μ] <;> rcases hep_cases with h | h <;> omega
      · set ν := (1 - n).toNat
        set μ := (m + n - 1).toNat
        have hν : 0 < ν := by omega
        refine ⟨1, ν, μ, hν, cover_case_res 1 hν μ ?_⟩
        have hno : ¬Even ν := by
          intro h
          have h1 : Even (ν : ℤ) := by rwa [Int.even_natCast]
          have h3 : Even (1 : ℤ) := by
            have heq : (1 : ℤ) = (ν : ℤ) + n := by dsimp [ν]; omega
            rw [heq]; exact h1.add hn
          exact absurd h3 (by decide)
        rw [wordsToCoords_normalFormWord_one hν, ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
        apply Prod.ext <;> dsimp only [ν, μ] <;> omega
    · by_cases hn0 : n = 0
      · have hm_neg : m < 0 := by
          by_contra h
          exact hne (Prod.ext hn0 (by omega))
        set ν := (-m).toNat
        have hν : 0 < ν := by omega
        refine ⟨2, ν, 0, hν, cover_case_res 2 hν 0 ?_⟩
        rw [wordsToCoords_normalFormWord_two hν]
        split_ifs <;> refine Prod.ext ?_ ?_ <;>
          simp only [Nat.cast_zero, epsParity_zero] <;> (try dsimp only [ν]) <;> omega
      · set ν := (-m + 1 - epsParity m).toNat
        set μ := (-n - 1 + epsParity m).toNat
        have hν : 0 < ν := by
          by_cases hm0 : m = 0
          · dsimp only [ν]; rw [hm0, epsParity_zero]; omega
          · rcases hep_cases with h | h <;> omega
        have hμ_ge : 0 ≤ -n - 1 + epsParity m := by
          obtain ⟨k, rfl⟩ := hn
          rcases hep_cases with h | h <;> omega
        refine ⟨2, ν, μ, hν, cover_case_res 2 hν μ ?_⟩
        have hno : ¬Even ν := by
          intro h
          have h1 : Even (ν : ℤ) := by rwa [Int.even_natCast]
          have h3 : Even (1 : ℤ) := by
            have heq : (1 : ℤ) = (ν : ℤ) + (m + epsParity m) := by dsimp [ν]; omega
            rw [heq]; exact h1.add (even_add_epsParity m)
          exact absurd h3 (by decide)
        rw [wordsToCoords_normalFormWord_two hν, ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
        have hep : epsParity (μ : ℤ) = 1 - epsParity m := by
          rw [show (μ : ℤ) = (epsParity m - 1) - n by dsimp [μ]; omega, epsParity_sub_even hn]
          rcases hep_cases with h | h <;> simp [h]
        rw [hep]
        apply Prod.ext <;> dsimp only [ν, μ] <;> rcases hep_cases with h | h <;> omega

/-- Main Theorem (`Shadows.tex:1036-1038`): for any reduced word `ω`, `coordEven` of
`wordsToCoords ω` recovers `cs.wordProd ω`. -/
theorem coordEven_wordsToCoords {ω : List (ZMod 3)} (hω : cs.IsReduced ω) :
    coordEven (wordsToCoords ω).1 (wordsToCoords ω).2 = cs.wordProd ω := by
  by_cases h1 : cs.wordProd ω = 1
  · have hlen : ω.length = 0 := by rw [← hω.eq, h1, cs.length_one]
    obtain rfl : ω = [] := List.eq_nil_of_length_eq_zero hlen
    simp [cs.wordProd_nil]
  · obtain ⟨n, m, hn, hc⟩ := exists_coordEven (cs.wordProd ω)
    have hnm : (n, m) ≠ (0, 0) := by
      rintro ⟨rfl, rfl⟩
      exact h1 (by simpa using hc.symm)
    obtain ⟨i, ν, μ, hν, hcoords, hprod⟩ := wordsToCoords_normalFormWord_surjective hn hnm
    have heq : cs.wordProd ω = cs.wordProd (normalFormWord i ν μ) := by rw [← hc, hprod]
    have hbraid : CoxeterSystem.BraidEquivalent coxeterMatrixATilde2 ω (normalFormWord i ν μ) :=
      TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hω (isReduced_normalFormWord i ν μ) heq
    rw [wordsToCoords_eq_of_braidEquivalent hω hbraid, hcoords, hc]

/-- Theorem 1.1 (`Shadows.tex:82-84`): for any `w ∈ Ã₂` with even coordinates `(n, m)` and any
reduced word `ω` representing `w`, `wordsToCoords ω = (n, m)`. -/
theorem wordsToCoords_eq_of_isReduced {w : W} {ω : List (ZMod 3)} (hω : cs.IsReduced ω)
    (hprod : cs.wordProd ω = w) {n m : ℤ} (hn : Even n) (hc : coordEven n m = w) :
    wordsToCoords ω = (n, m) :=
  coordEven_injOn (even_wordsToCoords ω) hn (by rw [coordEven_wordsToCoords hω, hprod, hc])

/-- Linear-time version of Theorem 1.1: `wordsToCoordsLinear` recovers the unique even
coordinates `(n, m)` of `w` from any reduced word `ω` representing `w`. -/
theorem wordsToCoordsLinear_eq_of_isReduced {w : W} {ω : List (ZMod 3)} (hω : cs.IsReduced ω)
    (hprod : cs.wordProd ω = w) {n m : ℤ} (hn : Even n) (hc : coordEven n m = w) :
    wordsToCoordsLinear ω = (n, m) := by
  rw [wordsToCoordsLinear_eq, wordsToCoords_eq_of_isReduced hω hprod hn hc]

end Papers.arxiv_2607_21054
