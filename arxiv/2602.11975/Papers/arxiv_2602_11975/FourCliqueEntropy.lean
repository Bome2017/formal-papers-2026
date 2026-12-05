module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.LaserMethod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4-Mode Coppersmith–Winograd Outer Support and Entropy Bounds (`R_{(1)}`, `R_{(2)}`)

This module formalizes the outer support `Φ_k` and tightness of `CW_q^k`, the 4-mode marginal
and maximum-entropy distributions `cw4MargDist` and `cw4MaxEntDist`, and Lemmas C.5 and C.6
(`lem_FR1_equals_marginal`, `lem_FR2_ge_marginal`), together with `R3_not_maximal_rank_one`,
which witnesses that `(0, 1, 1, 0)` extends the paper's `R_{(3)}` (`main.tex:2418`) at rank `1`.
The full `R_{(3)}^{full}` bound and Corollary C.8 (`cor_mu_equals_marginal`) are proved in
`Papers.arxiv_2602_11975.FourCliqueEntropyR3`.
-/

namespace Papers.arxiv_2602_11975

open scoped Matrix

public section

/-! ### Section 1: Outer support and tightness of `CW_q^k` -/

/-- The outer support `Φ_k = {(i_1, …, i_k) ∈ {0, 1, 2}^k : i_1 + ⋯ + i_k = 2}` of the big CW
`k`-tensor `CW_q^k`. -/
@[expose] def cwOuterSupport (k : ℕ) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter fun x : Fin k → Fin 3 => ∑ j : Fin k, (x j).1 = 2

theorem mem_cwOuterSupport {k : ℕ} {x : Fin k → Fin 3} :
    x ∈ cwOuterSupport k ↔ ∑ j : Fin k, (x j).1 = 2 := by
  simp [cwOuterSupport]

/-- Tightness maps `α_j : Fin 3 → ℤ` for `cwOuterSupport k`: `α_0(b) = b - 2` and `α_j(b) = b`
for `j > 0`. -/
@[expose] def cwTightMap (k : ℕ) (j : Fin k) (b : Fin 3) : ℤ :=
  if j.1 = 0 then (b.1 : ℤ) - 2 else (b.1 : ℤ)

theorem cwTightMap_apply (k : ℕ) (j : Fin k) (b : Fin 3) :
    cwTightMap k j b = if j.1 = 0 then (b.1 : ℤ) - 2 else (b.1 : ℤ) := rfl

theorem cwOuterSupport_isTight {k : ℕ} (hk : 1 ≤ k) :
    IsTightOn (cwOuterSupport k) (cwTightMap k) := by
  refine ⟨fun j a b hab => ?_, fun x hx => ?_⟩
  · dsimp only [cwTightMap] at hab
    split_ifs at hab <;> exact Fin.ext (by omega)
  · have hsum : ∑ j : Fin k, (x j).1 = 2 := (Finset.mem_filter.mp hx).2
    have hsplit : ∑ j : Fin k, cwTightMap k j (x j) =
        (∑ j : Fin k, ((x j).1 : ℤ)) - 2 := by
      have h0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0,
        ← Finset.add_sum_erase _ (fun j : Fin k => ((x j).1 : ℤ)) h0]
      have hrest : ∑ j ∈ Finset.univ.erase ⟨0, hk⟩, cwTightMap k j (x j) =
          ∑ j ∈ Finset.univ.erase ⟨0, hk⟩, ((x j).1 : ℤ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.1 ≠ 0 := fun h0' => Finset.ne_of_mem_erase hj (Fin.ext h0')
        simp [cwTightMap, hne]
      rw [hrest]
      simp only [cwTightMap, ↓reduceIte]
      ring
    rw [hsplit]
    have hcast : (∑ j : Fin k, ((x j).1 : ℤ)) = 2 := by exact_mod_cast hsum
    omega

/-! ### Section 2: 4-mode distributions `cw4MargDist`, `cw4MaxEntDist`, and maximum entropy -/

/-- Identical coordinate marginal `P_1 = (1/2 + γ, 1/2 - 2γ, γ)` on `Fin 3`. -/
@[expose] noncomputable def cw4MargDist (γ : ℝ) : Fin 3 → ℝ :=
  ![1 / 2 + γ, 1 / 2 - 2 * γ, γ]

theorem cw4MargDist_eq (γ : ℝ) : cw4MargDist γ = ![1 / 2 + γ, 1 / 2 - 2 * γ, γ] := rfl

/-- The symmetric maximum-entropy distribution `P^*` on `Φ_4`: probability `γ` on each of the 4
`2`-type tuples and `(1/2 - 2γ) / 3` on each of the 6 `1+1`-type tuples. -/
@[expose] noncomputable def cw4MaxEntDist (γ : ℝ) (x : cwOuterSupport 4) : ℝ :=
  if ∃ u : Fin 4, x.1 u = 2 then γ else (1 / 2 - 2 * γ) / 3

theorem cw4MaxEntDist_apply (γ : ℝ) (x : cwOuterSupport 4) :
    cw4MaxEntDist γ x = if ∃ u : Fin 4, x.1 u = 2 then γ else (1 / 2 - 2 * γ) / 3 := rfl

/-- Helper: classify the 10 elements of `cwOuterSupport 4`. -/
lemma cw4_point_cases (x : cwOuterSupport 4) :
    (∃ u : Fin 4, x.1 u = 2 ∧ ∀ w ≠ u, x.1 w = 0) ∨
    (∃ u v : Fin 4, u < v ∧ x.1 u = 1 ∧ x.1 v = 1 ∧ ∀ w, w ≠ u → w ≠ v → x.1 w = 0) := by
  have hsum : (x.1 0).1 + (x.1 1).1 + (x.1 2).1 + (x.1 3).1 = 2 := by
    have h := (Finset.mem_filter.mp x.2).2
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h0 := (x.1 0).2; have h1 := (x.1 1).2; have h2 := (x.1 2).2; have h3 := (x.1 3).2
  by_cases ha : x.1 0 = 2
  · left; refine ⟨0, ha, fun w hw => ?_⟩
    have ha' : (x.1 0).1 = 2 := congrArg Fin.val ha
    match w with
    | 0 => exact absurd rfl hw
    | 1 => exact Fin.ext (by omega)
    | 2 => exact Fin.ext (by omega)
    | 3 => exact Fin.ext (by omega)
  · by_cases hb : x.1 1 = 2
    · left; refine ⟨1, hb, fun w hw => ?_⟩
      have hb' : (x.1 1).1 = 2 := congrArg Fin.val hb
      match w with
      | 0 => exact Fin.ext (by omega)
      | 1 => exact absurd rfl hw
      | 2 => exact Fin.ext (by omega)
      | 3 => exact Fin.ext (by omega)
    · by_cases hc : x.1 2 = 2
      · left; refine ⟨2, hc, fun w hw => ?_⟩
        have hc' : (x.1 2).1 = 2 := congrArg Fin.val hc
        match w with
        | 0 => exact Fin.ext (by omega)
        | 1 => exact Fin.ext (by omega)
        | 2 => exact absurd rfl hw
        | 3 => exact Fin.ext (by omega)
      · by_cases hd : x.1 3 = 2
        · left; refine ⟨3, hd, fun w hw => ?_⟩
          have hd' : (x.1 3).1 = 2 := congrArg Fin.val hd
          match w with
          | 0 => exact Fin.ext (by omega)
          | 1 => exact Fin.ext (by omega)
          | 2 => exact Fin.ext (by omega)
          | 3 => exact absurd rfl hw
        · right
          have h0' : (x.1 0).1 ≤ 1 := by
            have : (x.1 0).1 ≠ 2 := fun h => ha (Fin.ext h); omega
          have h1' : (x.1 1).1 ≤ 1 := by
            have : (x.1 1).1 ≠ 2 := fun h => hb (Fin.ext h); omega
          have h2' : (x.1 2).1 ≤ 1 := by
            have : (x.1 2).1 ≠ 2 := fun h => hc (Fin.ext h); omega
          have h3' : (x.1 3).1 ≤ 1 := by
            have : (x.1 3).1 ≠ 2 := fun h => hd (Fin.ext h); omega
          by_cases e01 : (x.1 0).1 = 1 ∧ (x.1 1).1 = 1
          · refine ⟨0, 1, by decide, Fin.ext e01.1, Fin.ext e01.2, fun w hw0 hw1 => ?_⟩
            match w with
            | 0 => exact absurd rfl hw0
            | 1 => exact absurd rfl hw1
            | 2 => exact Fin.ext (by omega)
            | 3 => exact Fin.ext (by omega)
          · by_cases e02 : (x.1 0).1 = 1 ∧ (x.1 2).1 = 1
            · refine ⟨0, 2, by decide, Fin.ext e02.1, Fin.ext e02.2, fun w hw0 hw2 => ?_⟩
              match w with
              | 0 => exact absurd rfl hw0
              | 1 => exact Fin.ext (by omega)
              | 2 => exact absurd rfl hw2
              | 3 => exact Fin.ext (by omega)
            · by_cases e03 : (x.1 0).1 = 1 ∧ (x.1 3).1 = 1
              · refine ⟨0, 3, by decide, Fin.ext e03.1, Fin.ext e03.2, fun w hw0 hw3 => ?_⟩
                match w with
                | 0 => exact absurd rfl hw0
                | 1 => exact Fin.ext (by omega)
                | 2 => exact Fin.ext (by omega)
                | 3 => exact absurd rfl hw3
              · by_cases e12 : (x.1 1).1 = 1 ∧ (x.1 2).1 = 1
                · refine ⟨1, 2, by decide, Fin.ext e12.1, Fin.ext e12.2, fun w hw1 hw2 => ?_⟩
                  match w with
                  | 0 => exact Fin.ext (by omega)
                  | 1 => exact absurd rfl hw1
                  | 2 => exact absurd rfl hw2
                  | 3 => exact Fin.ext (by omega)
                · by_cases e13 : (x.1 1).1 = 1 ∧ (x.1 3).1 = 1
                  · refine ⟨1, 3, by decide, Fin.ext e13.1, Fin.ext e13.2, fun w hw1 hw3 => ?_⟩
                    match w with
                    | 0 => exact Fin.ext (by omega)
                    | 1 => exact absurd rfl hw1
                    | 2 => exact Fin.ext (by omega)
                    | 3 => exact absurd rfl hw3
                  · refine ⟨2, 3, by decide, Fin.ext (by omega), Fin.ext (by omega),
                      fun w hw2 hw3 => ?_⟩
                    match w with
                    | 0 => exact Fin.ext (by omega)
                    | 1 => exact Fin.ext (by omega)
                    | 2 => exact absurd rfl hw2
                    | 3 => exact absurd rfl hw3

/-- Explicit constructor for elements of `cwOuterSupport 4`. -/
@[expose] def cw4Pt (a b c d : Fin 3) (h : a.1 + b.1 + c.1 + d.1 = 2) : cwOuterSupport 4 :=
  ⟨![a, b, c, d], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [Fin.sum_univ_four, add_assoc] using h⟩⟩

/-- Support point `(2, 0, 0, 0)` of `cwOuterSupport 4`. -/
@[expose] def p2000 : cwOuterSupport 4 := cw4Pt 2 0 0 0 rfl
/-- Support point `(0, 2, 0, 0)` of `cwOuterSupport 4`. -/
@[expose] def p0200 : cwOuterSupport 4 := cw4Pt 0 2 0 0 rfl
/-- Support point `(0, 0, 2, 0)` of `cwOuterSupport 4`. -/
@[expose] def p0020 : cwOuterSupport 4 := cw4Pt 0 0 2 0 rfl
/-- Support point `(0, 0, 0, 2)` of `cwOuterSupport 4`. -/
@[expose] def p0002 : cwOuterSupport 4 := cw4Pt 0 0 0 2 rfl
/-- Support point `(1, 1, 0, 0)` of `cwOuterSupport 4`. -/
@[expose] def p1100 : cwOuterSupport 4 := cw4Pt 1 1 0 0 rfl
/-- Support point `(1, 0, 1, 0)` of `cwOuterSupport 4`. -/
@[expose] def p1010 : cwOuterSupport 4 := cw4Pt 1 0 1 0 rfl
/-- Support point `(1, 0, 0, 1)` of `cwOuterSupport 4`. -/
@[expose] def p1001 : cwOuterSupport 4 := cw4Pt 1 0 0 1 rfl
/-- Support point `(0, 1, 1, 0)` of `cwOuterSupport 4`. -/
@[expose] def p0110 : cwOuterSupport 4 := cw4Pt 0 1 1 0 rfl
/-- Support point `(0, 1, 0, 1)` of `cwOuterSupport 4`. -/
@[expose] def p0101 : cwOuterSupport 4 := cw4Pt 0 1 0 1 rfl
/-- Support point `(0, 0, 1, 1)` of `cwOuterSupport 4`. -/
@[expose] def p0011 : cwOuterSupport 4 := cw4Pt 0 0 1 1 rfl

@[simp] theorem cw4Pt_val (a b c d : Fin 3) (h : a.1 + b.1 + c.1 + d.1 = 2) :
    (cw4Pt a b c d h).1 = ![a, b, c, d] := rfl
@[simp] theorem p2000_val : p2000.1 = ![2, 0, 0, 0] := rfl
@[simp] theorem p0200_val : p0200.1 = ![0, 2, 0, 0] := rfl
@[simp] theorem p0020_val : p0020.1 = ![0, 0, 2, 0] := rfl
@[simp] theorem p0002_val : p0002.1 = ![0, 0, 0, 2] := rfl
@[simp] theorem p1100_val : p1100.1 = ![1, 1, 0, 0] := rfl
@[simp] theorem p1010_val : p1010.1 = ![1, 0, 1, 0] := rfl
@[simp] theorem p1001_val : p1001.1 = ![1, 0, 0, 1] := rfl
@[simp] theorem p0110_val : p0110.1 = ![0, 1, 1, 0] := rfl
@[simp] theorem p0101_val : p0101.1 = ![0, 1, 0, 1] := rfl
@[simp] theorem p0011_val : p0011.1 = ![0, 0, 1, 1] := rfl

lemma sum_cwOuterSupport4 {M : Type*} [AddCommMonoid M] (f : cwOuterSupport 4 → M) :
    ∑ x : cwOuterSupport 4, f x =
      f p2000 + f p0200 + f p0020 + f p0002 +
      f p1100 + f p1010 + f p1001 + f p0110 + f p0101 + f p0011 := by
  have huniv : (Finset.univ : Finset (cwOuterSupport 4)) =
      {p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110, p0101, p0011} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases cw4_point_cases x with ⟨u, hu, h0⟩ | ⟨u, v, huv, hu, hv, h0⟩
    · match u with
      | 0 => left; exact Subtype.ext (funext fun i => match i with
          | 0 => hu | 1 => h0 1 (by decide) | 2 => h0 2 (by decide) | 3 => h0 3 (by decide))
      | 1 => right; left; exact Subtype.ext (funext fun i => match i with
          | 0 => h0 0 (by decide) | 1 => hu | 2 => h0 2 (by decide) | 3 => h0 3 (by decide))
      | 2 => right; right; left; exact Subtype.ext (funext fun i => match i with
          | 0 => h0 0 (by decide) | 1 => h0 1 (by decide) | 2 => hu | 3 => h0 3 (by decide))
      | 3 => right; right; right; left; exact Subtype.ext (funext fun i => match i with
          | 0 => h0 0 (by decide) | 1 => h0 1 (by decide) | 2 => h0 2 (by decide) | 3 => hu)
    · match u, v with
      | 0, 1 => right; right; right; right; left; exact Subtype.ext (funext fun i => match i with
          | 0 => hu | 1 => hv | 2 => h0 2 (by decide) (by decide)
          | 3 => h0 3 (by decide) (by decide))
      | 0, 2 => right; right; right; right; right; left
                exact Subtype.ext (funext fun i => match i with
          | 0 => hu | 1 => h0 1 (by decide) (by decide) | 2 => hv
          | 3 => h0 3 (by decide) (by decide))
      | 0, 3 => right; right; right; right; right; right; left
                exact Subtype.ext (funext fun i => match i with
          | 0 => hu | 1 => h0 1 (by decide) (by decide) | 2 => h0 2 (by decide) (by decide)
          | 3 => hv)
      | 1, 2 => right; right; right; right; right; right; right; left
                exact Subtype.ext (funext fun i => match i with
          | 0 => h0 0 (by decide) (by decide) | 1 => hu | 2 => hv
          | 3 => h0 3 (by decide) (by decide))
      | 1, 3 => right; right; right; right; right; right; right; right; left
                exact Subtype.ext (funext fun i => match i with
          | 0 => h0 0 (by decide) (by decide) | 1 => hu | 2 => h0 2 (by decide) (by decide)
          | 3 => hv)
      | 2, 3 => right; right; right; right; right; right; right; right; right
                exact Subtype.ext (funext fun i => match i with
          | 0 => h0 0 (by decide) (by decide) | 1 => h0 1 (by decide) (by decide) | 2 => hu
          | 3 => hv)
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
          exact absurd huv (by decide)
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

lemma cw4MaxEntDist_eval (γ : ℝ) :
    cw4MaxEntDist γ p2000 = γ ∧ cw4MaxEntDist γ p0200 = γ ∧
    cw4MaxEntDist γ p0020 = γ ∧ cw4MaxEntDist γ p0002 = γ ∧
    cw4MaxEntDist γ p1100 = (1 / 2 - 2 * γ) / 3 ∧
    cw4MaxEntDist γ p1010 = (1 / 2 - 2 * γ) / 3 ∧
    cw4MaxEntDist γ p1001 = (1 / 2 - 2 * γ) / 3 ∧
    cw4MaxEntDist γ p0110 = (1 / 2 - 2 * γ) / 3 ∧
    cw4MaxEntDist γ p0101 = (1 / 2 - 2 * γ) / 3 ∧
    cw4MaxEntDist γ p0011 = (1 / 2 - 2 * γ) / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ite_eq_left_iff.mpr fun h => absurd ⟨0, rfl⟩ h
  · exact ite_eq_left_iff.mpr fun h => absurd ⟨1, rfl⟩ h
  · exact ite_eq_left_iff.mpr fun h => absurd ⟨2, rfl⟩ h
  · exact ite_eq_left_iff.mpr fun h => absurd ⟨3, rfl⟩ h
  all_goals
    exact ite_eq_right_iff.mpr fun ⟨u, hu⟩ => by
      match u with
      | 0 | 1 | 2 | 3 => exact absurd hu (by decide)

theorem cw4MaxEntDist_isProbDist {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) :
    IsProbDist (cw4MaxEntDist γ) := by
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only [cw4MaxEntDist]; split_ifs <;> linarith
  · rw [sum_cwOuterSupport4]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := cw4MaxEntDist_eval γ
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    ring

theorem shannonEntropy_cw4MaxEntDist (γ : ℝ) :
    shannonEntropy (cw4MaxEntDist γ) =
      -(4 * γ * Real.logb 2 γ) - 2 * (1 / 2 - 2 * γ) * Real.logb 2 ((1 / 2 - 2 * γ) / 3) := by
  rw [shannonEntropy_eq_sum, sum_cwOuterSupport4]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := cw4MaxEntDist_eval γ
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

theorem shannonEntropy_cw4MargDist (γ : ℝ) :
    shannonEntropy (cw4MargDist γ) =
      -((1 / 2 + γ) * Real.logb 2 (1 / 2 + γ)) -
        ((1 / 2 - 2 * γ) * Real.logb 2 (1 / 2 - 2 * γ)) -
        (γ * Real.logb 2 γ) := by
  rw [shannonEntropy_eq_sum, Fin.sum_univ_three]
  simp only [cw4MargDist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Characterization of any distribution `P` on `Φ_4` with coordinate marginals `(α, β, γ)`:
its values on the four `2`-type points are all `γ`, and its values on opposite `1+1`-type pairs
are equal (`P(1100)=P(0011)`, `P(1010)=P(0101)`, `P(1001)=P(0110)`) summing to `β = 1/2 - 2γ`. -/
lemma cw4_dist_coords {γ : ℝ} {P : cwOuterSupport 4 → ℝ}
    (hmarg : ∀ j : Fin 4, ∀ b : Fin 3,
      (∑ x : cwOuterSupport 4 with x.1 j = b, P x) = cw4MargDist γ b) :
    P p2000 = γ ∧ P p0200 = γ ∧ P p0020 = γ ∧ P p0002 = γ ∧
    P p1100 = P p0011 ∧ P p1010 = P p0101 ∧ P p1001 = P p0110 ∧
    P p1100 + P p1010 + P p1001 = 1 / 2 - 2 * γ := by
  have heval : ∀ (j : Fin 4) (b : Fin 3),
      (∑ x : cwOuterSupport 4 with x.1 j = b, P x) =
        (if p2000.1 j = b then P p2000 else 0) + (if p0200.1 j = b then P p0200 else 0) +
        (if p0020.1 j = b then P p0020 else 0) + (if p0002.1 j = b then P p0002 else 0) +
        (if p1100.1 j = b then P p1100 else 0) + (if p1010.1 j = b then P p1010 else 0) +
        (if p1001.1 j = b then P p1001 else 0) + (if p0110.1 j = b then P p0110 else 0) +
        (if p0101.1 j = b then P p0101 else 0) + (if p0011.1 j = b then P p0011 else 0) :=
    fun j b => by
      rw [Finset.sum_filter, sum_cwOuterSupport4]
  have hm02 := (heval 0 2).symm.trans (hmarg 0 2)
  have hm12 := (heval 1 2).symm.trans (hmarg 1 2)
  have hm22 := (heval 2 2).symm.trans (hmarg 2 2)
  have hm32 := (heval 3 2).symm.trans (hmarg 3 2)
  have hm01 := (heval 0 1).symm.trans (hmarg 0 1)
  have hm11 := (heval 1 1).symm.trans (hmarg 1 1)
  have hm21 := (heval 2 1).symm.trans (hmarg 2 1)
  have hm31 := (heval 3 1).symm.trans (hmarg 3 1)
  have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p then (0 : ℝ) else 0) = 0 := fun _ _ _ _ => by split_ifs <;> rfl
  simp only [cw4MargDist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hm02 hm12 hm22 hm32 hm01 hm11 hm21 hm31
  have h02 : P p2000 = γ := by simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110,
    p0101, p0011, cw4Pt] using hm02
  have h12 : P p0200 = γ := by simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110,
    p0101, p0011, cw4Pt] using hm12
  have h22 : P p0020 = γ := by simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110,
    p0101, p0011, cw4Pt] using hm22
  have h32 : P p0002 = γ := by simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110,
    p0101, p0011, cw4Pt] using hm32
  have h01 : P p1100 + P p1010 + P p1001 = 1 / 2 - 2 * γ := by
    simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110, p0101, p0011, cw4Pt] using hm01
  have h11 : P p1100 + P p0110 + P p0101 = 1 / 2 - 2 * γ := by
    simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110, p0101, p0011, cw4Pt] using hm11
  have h21 : P p1010 + P p0110 + P p0011 = 1 / 2 - 2 * γ := by
    simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110, p0101, p0011, cw4Pt] using hm21
  have h31 : P p1001 + P p0101 + P p0011 = 1 / 2 - 2 * γ := by
    simpa [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110, p0101, p0011, cw4Pt] using hm31
  exact ⟨h02, h12, h22, h32, by linarith, by linarith, by linarith, h01⟩

/-- `cw4MaxEntDist γ` maximizes Shannon entropy over all distributions on `Φ_4` with coordinate
marginals `cw4MargDist γ`. -/
theorem shannonEntropy_le_cw4MaxEnt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    {P : cwOuterSupport 4 → ℝ} (hP : IsProbDist P)
    (hmarg : ∀ j : Fin 4, ∀ b : Fin 3,
      (∑ x : cwOuterSupport 4 with x.1 j = b, P x) = cw4MargDist γ b) :
    shannonEntropy P ≤ shannonEntropy (cw4MaxEntDist γ) := by
  obtain ⟨hp1, hp2, hp3, hp4, h12, h13, h14, hsum⟩ := cw4_dist_coords hmarg
  have hQprob := cw4MaxEntDist_isProbDist hγ0 hγ1
  have hsupp : ∀ x : cwOuterSupport 4, P x ≠ 0 → 0 < cw4MaxEntDist γ x := fun x hx => by
    have hPpos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
    rcases cw4_point_cases x with ⟨u, hu, h0⟩ | ⟨u, v, huv, hu, hv, h0⟩
    · have hval : cw4MaxEntDist γ x = γ :=
        ite_eq_left_iff.mpr fun h => absurd ⟨u, hu⟩ h
      rw [hval]
      have hPx : P x = γ := by
        match u with
        | 0 =>
            have hxeq : x = p2000 := Subtype.ext (funext fun i => match i with
              | 0 => hu | 1 => h0 1 (by decide) | 2 => h0 2 (by decide) | 3 => h0 3 (by decide))
            rw [hxeq, hp1]
        | 1 =>
            have hxeq : x = p0200 := Subtype.ext (funext fun i => match i with
              | 0 => h0 0 (by decide) | 1 => hu | 2 => h0 2 (by decide) | 3 => h0 3 (by decide))
            rw [hxeq, hp2]
        | 2 =>
            have hxeq : x = p0020 := Subtype.ext (funext fun i => match i with
              | 0 => h0 0 (by decide) | 1 => h0 1 (by decide) | 2 => hu | 3 => h0 3 (by decide))
            rw [hxeq, hp3]
        | 3 =>
            have hxeq : x = p0002 := Subtype.ext (funext fun i => match i with
              | 0 => h0 0 (by decide) | 1 => h0 1 (by decide) | 2 => h0 2 (by decide) | 3 => hu)
            rw [hxeq, hp4]
      linarith
    · have hno2 : ¬ ∃ w : Fin 4, x.1 w = 2 := by
        rintro ⟨w, hw⟩
        by_cases hwu : w = u
        · subst hwu; rw [hu] at hw; exact absurd hw (by decide)
        · by_cases hwv : w = v
          · subst hwv; rw [hv] at hw; exact absurd hw (by decide)
          · rw [h0 w hwu hwv] at hw; exact absurd hw (by decide)
      have hval : cw4MaxEntDist γ x = (1 / 2 - 2 * γ) / 3 :=
        ite_eq_right_iff.mpr fun h => absurd h hno2
      rw [hval]
      have hle_b : P x ≤ 1 / 2 - 2 * γ := by
        have h1 : P x ≤ ∑ y : cwOuterSupport 4 with y.1 u = 1, P y :=
          Finset.single_le_sum (fun y _ => hP.1 y) (by simp [hu])
        have h2 := hmarg u 1
        simp only [cw4MargDist, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
        linarith
      linarith
  have hg := gibbs_ineq hP hQprob.1 (le_of_eq hQprob.2) hsupp
  have hrhs : ∑ x : cwOuterSupport 4, -(P x * Real.logb 2 (cw4MaxEntDist γ x)) =
      shannonEntropy (cw4MaxEntDist γ) := by
    rw [sum_cwOuterSupport4, shannonEntropy_cw4MaxEntDist]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := cw4MaxEntDist_eval γ
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hp1, hp2, hp3, hp4, ← h12, ← h13, ← h14]
    have hlin : P p1100 + P p1010 + P p1001 + P p1001 + P p1010 + P p1100 =
        2 * (1 / 2 - 2 * γ) := by
      linarith
    calc -(γ * Real.logb 2 γ) + -(γ * Real.logb 2 γ) + -(γ * Real.logb 2 γ) +
            -(γ * Real.logb 2 γ) + -(P p1100 * Real.logb 2 ((1 / 2 - 2 * γ) / 3)) +
            -(P p1010 * Real.logb 2 ((1 / 2 - 2 * γ) / 3)) +
            -(P p1001 * Real.logb 2 ((1 / 2 - 2 * γ) / 3)) +
            -(P p1001 * Real.logb 2 ((1 / 2 - 2 * γ) / 3)) +
            -(P p1010 * Real.logb 2 ((1 / 2 - 2 * γ) / 3)) +
            -(P p1100 * Real.logb 2 ((1 / 2 - 2 * γ) / 3))
        = -(4 * γ * Real.logb 2 γ) -
            (P p1100 + P p1010 + P p1001 + P p1001 + P p1010 + P p1100) *
              Real.logb 2 ((1 / 2 - 2 * γ) / 3) := by ring
      _ = -(4 * γ * Real.logb 2 γ) -
            2 * (1 / 2 - 2 * γ) * Real.logb 2 ((1 / 2 - 2 * γ) / 3) := by rw [hlin]
  linarith

/-! ### Section 3: Lemmas C.5 (`R_{(1)}`), C.6 (`R_{(2)}`), and `R3_not_maximal_rank_one` -/

/-- **Lemma C.5** (`lem:FR1-equals-marginal`): for any distribution `Q` on
`R_1 = {(x, y) | x_0 = y_0}` with marginals `cw4MargDist γ`, `H(Q) ≤ 2 H(P^*) - H(P_1)`,
and equality is attained. -/
theorem lem_FR1_equals_marginal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) :
    (∀ Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ, IsProbDist Q →
      (∀ x y, Q (x, y) ≠ 0 → x.1 0 = y.1 0) →
      (∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q p) = cw4MargDist γ b) →
      (∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.2.1 j = b, Q p) = cw4MargDist γ b) →
      shannonEntropy Q ≤ 2 * shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) ∧
    (∃ Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ, IsProbDist Q ∧
      (∀ x y, Q (x, y) ≠ 0 → x.1 0 = y.1 0) ∧
      (∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q p) = cw4MargDist γ b) ∧
      (∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.2.1 j = b, Q p) = cw4MargDist γ b) ∧
      shannonEntropy Q =
        2 * shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) := by
  constructor
  · intro Q hQ hR1 hm1 hm2
    have hsub := shannonEntropy_cond_subadd hQ (fun x : cwOuterSupport 4 => x.1 0)
      (fun y : cwOuterSupport 4 => y.1 0) hR1
    let Q₁ : cwOuterSupport 4 → ℝ := fun x => ∑ y, Q (x, y)
    let Q₂ : cwOuterSupport 4 → ℝ := fun y => ∑ x, Q (x, y)
    have hQ₁_prob : IsProbDist Q₁ := ⟨fun x => Finset.sum_nonneg fun y _ => hQ.1 (x, y), by
      dsimp only [Q₁]; rw [← Fintype.sum_prod_type]; exact hQ.2⟩
    have hQ₂_prob : IsProbDist Q₂ := ⟨fun y => Finset.sum_nonneg fun x _ => hQ.1 (x, y), by
      dsimp only [Q₂]; rw [← Fintype.sum_prod_type_right]; exact hQ.2⟩
    have hQ₁_marg : ∀ j b, (∑ x with x.1 j = b, Q₁ x) = cw4MargDist γ b := fun j b => by
      dsimp only [Q₁]
      rw [← hm1 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hQ₂_marg : ∀ j b, (∑ y with y.1 j = b, Q₂ y) = cw4MargDist γ b := fun j b => by
      dsimp only [Q₂]
      rw [← hm2 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    have h1 := shannonEntropy_le_cw4MaxEnt hγ0 hγ1 hQ₁_prob hQ₁_marg
    have h2 := shannonEntropy_le_cw4MaxEnt hγ0 hγ1 hQ₂_prob hQ₂_marg
    have hZ : (fun z : Fin 3 => ∑ x with x.1 0 = z, Q₁ x) = cw4MargDist γ :=
      funext fun b => hQ₁_marg 0 b
    rw [hZ] at hsub
    linarith
  · let P := cw4MaxEntDist γ
    let m := cw4MargDist γ
    have hPmarg : ∀ j : Fin 4, ∀ b : Fin 3,
        (∑ x : cwOuterSupport 4 with x.1 j = b, P x) = m b := by
      intro j b
      rw [Finset.sum_filter, sum_cwOuterSupport4]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := cw4MaxEntDist_eval γ
      dsimp only [P, m]
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      fin_cases j <;> fin_cases b <;>
        simp [p2000, p0200, p0020, p0002, p1100, p1010, p1001, p0110, p0101, p0011, cw4Pt,
          cw4MargDist] <;> ring
    have hPprob := cw4MaxEntDist_isProbDist hγ0 hγ1
    let Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ := fun p =>
      if p.1.1 0 = p.2.1 0 ∧ m (p.1.1 0) ≠ 0 then P p.1 * P p.2 / m (p.1.1 0) else 0
    have hm_nn : ∀ b : Fin 3, 0 ≤ m b := fun b => by
      fin_cases b <;> simp [m, cw4MargDist] <;> linarith
    have hQ1 : ∀ x : cwOuterSupport 4, (∑ y : cwOuterSupport 4, Q (x, y)) = P x := fun x => by
      by_cases hm0 : m (x.1 0) = 0
      · have hPx0 : P x = 0 := by
          have hle : P x ≤ ∑ y with y.1 0 = x.1 0, P y :=
            Finset.single_le_sum (fun y _ => hPprob.1 y) (by simp)
          rw [hPmarg 0 (x.1 0), hm0] at hle
          linarith [hPprob.1 x]
        have hzero : ∀ y : cwOuterSupport 4, Q (x, y) = 0 := fun y => by simp [Q, hm0]
        rw [Finset.sum_eq_zero fun y _ => hzero y, hPx0]
      · have hfilt : ∑ y : cwOuterSupport 4, Q (x, y) =
            ∑ y with y.1 0 = x.1 0, P x * P y / m (x.1 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x.1 0 = y.1 0
          · simp [Q, ← hxy, hm0]
          · simp [Q, hxy, Ne.symm hxy]
        rw [hfilt, ← Finset.sum_div, ← Finset.mul_sum, hPmarg 0 (x.1 0),
          mul_div_cancel_right₀ _ hm0]
    have hQ2 : ∀ y : cwOuterSupport 4, (∑ x : cwOuterSupport 4, Q (x, y)) = P y := fun y => by
      have hsym : ∀ x : cwOuterSupport 4, Q (x, y) = Q (y, x) := fun x => by
        dsimp only [Q]
        by_cases hxy : x.1 0 = y.1 0
        · simp [hxy, mul_comm]
        · simp [hxy, Ne.symm hxy]
      simp_rw [hsym]
      exact hQ1 y
    have hQprob : IsProbDist Q := ⟨fun p => by
        dsimp only [Q]; split_ifs
        · exact div_nonneg (mul_nonneg (hPprob.1 _) (hPprob.1 _)) (hm_nn _)
        · exact le_rfl,
      by rw [Fintype.sum_prod_type]; simp_rw [hQ1]; exact hPprob.2⟩
    refine ⟨Q, hQprob, fun x y hne => by
        dsimp only [Q] at hne; by_contra hne0; exact hne (by simp [hne0]),
      fun j b => by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        have : ∀ x : cwOuterSupport 4,
            (∑ y, if x.1 j = b then Q (x, y) else 0) = if x.1 j = b then P x else 0 := fun x => by
          split_ifs
          · exact hQ1 x
          · simp
        simp_rw [this, ← Finset.sum_filter]; exact hPmarg j b,
      fun j b => by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right]
        have : ∀ y : cwOuterSupport 4,
            (∑ x, if y.1 j = b then Q (x, y) else 0) = if y.1 j = b then P y else 0 := fun y => by
          split_ifs
          · exact hQ2 y
          · simp
        simp_rw [this, ← Finset.sum_filter]; exact hPmarg j b, ?_⟩
    rw [shannonEntropy_eq_sum]
    have hterm : ∀ p : cwOuterSupport 4 × cwOuterSupport 4,
        -(Q p * Real.logb 2 (Q p)) =
          -(Q p * Real.logb 2 (P p.1)) + -(Q p * Real.logb 2 (P p.2)) -
            -(Q p * Real.logb 2 (m (p.1.1 0))) := fun ⟨x, y⟩ => by
      by_cases h0 : Q (x, y) = 0
      · simp [h0]
      · have hcond : x.1 0 = y.1 0 ∧ m (x.1 0) ≠ 0 := by
          dsimp only [Q] at h0; by_contra hc; exact h0 (by simp [hc])
        have hQval : Q (x, y) = P x * P y / m (x.1 0) := by
          dsimp only [Q]; exact ite_eq_left_iff.mpr fun h => absurd hcond h
        have hPx : P x ≠ 0 := fun h => h0 (by rw [hQval, h, zero_mul, zero_div])
        have hPy : P y ≠ 0 := fun h => h0 (by rw [hQval, h, mul_zero, zero_div])
        rw [hQval, Real.logb_div (mul_ne_zero hPx hPy) hcond.2, Real.logb_mul hPx hPy]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ p : cwOuterSupport 4 × cwOuterSupport 4, -(Q p * Real.logb 2 (P p.1)) =
        shannonEntropy P := by
      rw [Fintype.sum_prod_type, shannonEntropy_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only; rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hQ1 x]
    have h2 : ∑ p : cwOuterSupport 4 × cwOuterSupport 4, -(Q p * Real.logb 2 (P p.2)) =
        shannonEntropy P := by
      rw [Fintype.sum_prod_type_right, shannonEntropy_eq_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only; rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hQ2 y]
    have h3 : ∑ p : cwOuterSupport 4 × cwOuterSupport 4, -(Q p * Real.logb 2 (m (p.1.1 0))) =
        shannonEntropy m := by
      rw [Fintype.sum_prod_type, shannonEntropy_eq_sum]
      calc ∑ x : cwOuterSupport 4, ∑ y : cwOuterSupport 4, -(Q (x, y) * Real.logb 2 (m (x.1 0)))
          = ∑ x : cwOuterSupport 4, -(P x * Real.logb 2 (m (x.1 0))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hQ1 x]
        _ = ∑ b : Fin 3, ∑ x : cwOuterSupport 4 with x.1 0 = b, -(P x * Real.logb 2 (m (x.1 0))) :=
            (Finset.sum_fiberwise_of_maps_to (g := fun x : cwOuterSupport 4 => x.1 0)
              (fun x _ => Finset.mem_univ _) (fun x => -(P x * Real.logb 2 (m (x.1 0))))).symm
        _ = ∑ b : Fin 3, -(m b * Real.logb 2 (m b)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have : ∑ x : cwOuterSupport 4 with x.1 0 = b, -(P x * Real.logb 2 (m (x.1 0))) =
                ∑ x : cwOuterSupport 4 with x.1 0 = b, -(P x * Real.logb 2 (m b)) :=
              Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
            rw [this, Finset.sum_neg_distrib, ← Finset.sum_mul, hPmarg 0 b]
    rw [h1, h2, h3]
    ring

/-- **Lemma C.6** (`lem:FR2-ge-marginal`): for `R_{(2)}` (only nontrivial pair
`(0,1,1,0) ~ (0,0,0,2)`), every feasible `Q` satisfies
`3 H(P^*) - 2 H(Q) ≥ H(P_1)` for all `γ ∈ [0, 1/4]`. -/
theorem lem_FR2_ge_marginal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    {Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ} (hQ : IsProbDist Q)
    (hR2 : ∀ x y, Q (x, y) ≠ 0 → x = y ∨ (x = p0110 ∧ y = p0002) ∨ (x = p0002 ∧ y = p0110))
    (hm1 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q p) = cw4MargDist γ b) :
    shannonEntropy (cw4MargDist γ) ≤
      3 * shannonEntropy (cw4MaxEntDist γ) - 2 * shannonEntropy Q := by
  let S : cwOuterSupport 4 → Finset (cwOuterSupport 4) := fun x =>
    if x = p0110 ∨ x = p0002 then {p0110, p0002} else {x}
  have hSsupp : ∀ x y, Q (x, y) ≠ 0 → y ∈ S x := fun x y hne => by
    rcases hR2 x y hne with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [S]; split_ifs with h
      · rcases h with rfl | rfl <;> simp
      · simp
    · simp [S]
    · simp [S]
  have hSne : ∀ x, (S x).Nonempty := fun x => by dsimp only [S]; split_ifs <;> simp
  have hfib := shannonEntropy_prod_le_add_max_fiber hQ S hSsupp hSne
  let Q₁ : cwOuterSupport 4 → ℝ := fun x => ∑ y, Q (x, y)
  have hQ₁_prob : IsProbDist Q₁ := ⟨fun x => Finset.sum_nonneg fun y _ => hQ.1 (x, y), by
    dsimp only [Q₁]; rw [← Fintype.sum_prod_type]; exact hQ.2⟩
  have hQ₁_marg : ∀ j b, (∑ x with x.1 j = b, Q₁ x) = cw4MargDist γ b := fun j b => by
    dsimp only [Q₁]
    rw [← hm1 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hHQ1 : shannonEntropy Q₁ ≤ shannonEntropy (cw4MaxEntDist γ) :=
    shannonEntropy_le_cw4MaxEnt hγ0 hγ1 hQ₁_prob hQ₁_marg
  have hcard_log : ∑ x : cwOuterSupport 4, Q₁ x * Real.logb 2 ((S x).card : ℝ) =
      Q₁ p0110 + Q₁ p0002 := by
    rw [sum_cwOuterSupport4]
    have hne_pair : p0110 ≠ p0002 := by decide
    have h2 : (({p0110, p0002} : Finset (cwOuterSupport 4)).card : ℝ) = 2 := by
      rw [Finset.card_pair hne_pair]; norm_num
    have hcases : (p2000 ≠ p0110 ∧ p2000 ≠ p0002) ∧ (p0200 ≠ p0110 ∧ p0200 ≠ p0002) ∧
        (p0020 ≠ p0110 ∧ p0020 ≠ p0002) ∧ (p1100 ≠ p0110 ∧ p1100 ≠ p0002) ∧
        (p1010 ≠ p0110 ∧ p1010 ≠ p0002) ∧ (p1001 ≠ p0110 ∧ p1001 ≠ p0002) ∧
        (p0101 ≠ p0110 ∧ p0101 ≠ p0002) ∧ (p0011 ≠ p0110 ∧ p0011 ≠ p0002) := by decide
    simp only [S, hcases, or_self, ↓reduceIte, true_or, or_true, Finset.card_singleton,
      Nat.cast_one, Real.logb_one, mul_zero, h2,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    ring
  obtain ⟨_, _, _, h0002, _, _, h1001, hsum⟩ := cw4_dist_coords hQ₁_marg
  have hprob_bd : Q₁ p0110 + Q₁ p0002 ≤ 1 / 2 - γ := by
    have hnn1 : 0 ≤ Q₁ p1100 := hQ₁_prob.1 p1100
    have hnn2 : 0 ≤ Q₁ p1010 := hQ₁_prob.1 p1010
    linarith
  have hHQ_ub : shannonEntropy Q ≤ shannonEntropy (cw4MaxEntDist γ) + (1 / 2 - γ) := by
    linarith [hfib, hHQ1, hcard_log, hprob_bd]
  have hlog3_gt1 : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hdiff_ge : (1 - γ) * Real.logb 2 3 ≤
      shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ) := by
    rw [shannonEntropy_cw4MaxEntDist, shannonEntropy_cw4MargDist]
    have hα_pos : 0 < 1 / 2 + γ := by linarith
    have ht1 : 0 ≤ -(3 * γ * Real.logb 2 (3 * γ / (1 / 2 + γ))) := by
      have hp0 : 0 ≤ 3 * γ / (1 / 2 + γ) := div_nonneg (by linarith) hα_pos.le
      have hp1 : 3 * γ / (1 / 2 + γ) ≤ 1 := (div_le_one hα_pos).mpr (by linarith)
      have := neg_mul_logb_nonneg hp0 hp1
      have hmul := mul_nonneg hα_pos.le this
      have hEq : (1 / 2 + γ) * -(3 * γ / (1 / 2 + γ) * Real.logb 2 (3 * γ / (1 / 2 + γ))) =
          -(3 * γ * Real.logb 2 (3 * γ / (1 / 2 + γ))) := by
        field_simp [hα_pos.ne']
      linarith
    have ht2 : 0 ≤ -((1 / 2 - 2 * γ) * Real.logb 2 ((1 / 2 - 2 * γ) / (1 / 2 + γ))) := by
      have hp0 : 0 ≤ (1 / 2 - 2 * γ) / (1 / 2 + γ) := div_nonneg (by linarith) hα_pos.le
      have hp1 : (1 / 2 - 2 * γ) / (1 / 2 + γ) ≤ 1 := (div_le_one hα_pos).mpr (by linarith)
      have := neg_mul_logb_nonneg hp0 hp1
      have hmul := mul_nonneg hα_pos.le this
      have hEq : (1 / 2 + γ) * -((1 / 2 - 2 * γ) / (1 / 2 + γ) *
            Real.logb 2 ((1 / 2 - 2 * γ) / (1 / 2 + γ))) =
          -((1 / 2 - 2 * γ) * Real.logb 2 ((1 / 2 - 2 * γ) / (1 / 2 + γ))) := by
        field_simp [hα_pos.ne']
      linarith
    have hid1 : -(3 * γ * Real.logb 2 (3 * γ / (1 / 2 + γ))) =
        -(3 * γ * Real.logb 2 γ) - 3 * γ * Real.logb 2 3 + 3 * γ * Real.logb 2 (1 / 2 + γ) := by
      by_cases hg0 : γ = 0
      · simp [hg0]
      · rw [Real.logb_div (mul_ne_zero (by norm_num) hg0) hα_pos.ne',
          Real.logb_mul (by norm_num) hg0]
        ring
    have hid2 : -((1 / 2 - 2 * γ) * Real.logb 2 ((1 / 2 - 2 * γ) / (1 / 2 + γ))) =
        -((1 / 2 - 2 * γ) * Real.logb 2 (1 / 2 - 2 * γ)) +
          (1 / 2 - 2 * γ) * Real.logb 2 (1 / 2 + γ) := by
      by_cases hb0 : 1 / 2 - 2 * γ = 0
      · rw [hb0]; simp
      · rw [Real.logb_div hb0 hα_pos.ne']; ring
    have hid3 : -2 * (1 / 2 - 2 * γ) * Real.logb 2 ((1 / 2 - 2 * γ) / 3) =
        -2 * (1 / 2 - 2 * γ) * Real.logb 2 (1 / 2 - 2 * γ) +
          2 * (1 / 2 - 2 * γ) * Real.logb 2 3 := by
      by_cases hb0 : 1 / 2 - 2 * γ = 0
      · rw [hb0]; simp
      · rw [Real.logb_div hb0 (by norm_num)]; ring
    linarith
  have hlin_gap : 1 - 2 * γ ≤ (1 - γ) * Real.logb 2 3 := by nlinarith
  linarith

/-- Witness showing that the paper's `R_{(3)}` (`main.tex:2418`) is strictly contained in the full
rank-1 equivalence relation `R_{(3)}^{full}` because
`(0, 2, 0, 0) - (0, 1, 1, 0) = (0, 1, -1, 0)`. -/
theorem R3_not_maximal_rank_one :
    ∀ j : Fin 4,
      cwTightMap 4 j (p0200.1 j) - cwTightMap 4 j (p0110.1 j) =
        cwTightMap 4 j (p1100.1 j) - cwTightMap 4 j (p1010.1 j) := by
  intro j
  fin_cases j <;> decide

end

end Papers.arxiv_2602_11975
