module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hezekiah Seun Adewinbi, Oluwatosin Temitope
   Mewomo, "Fixed Point Theorems for Hardy--Rogers Type Multivalued Mappings in b-Metric
   Spaces", arXiv:2608.13286 (v2), https://arxiv.org/abs/2608.13286v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13286.StrictAndIterate

import Mathlib.Tactic

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2608.13286v2`

This module provides compiling, genuine-carrier counterexamples for the two formalization
notes documented in `Papers/arxiv_2608_13286/README.md` (`## Formalization Notes`) for
`Adewinbi-Mewomo-04072026.tex` (`arXiv:2608.13286v2`), together
with explicit non-vacuity witnesses satisfying all standing hypotheses of the repaired theorems in
`StrictAndIterate.lean`, stated on the canonical carriers `Function.multivaluedFixedPoints`,
`Function.IsStrictMultivaluedFixedPt`, `Function.strictMultivaluedFixedPoints`, and
`Function.setValuedIter` from `PaperLib.Topology.FixedPoint.MultivaluedWellPosed` and
`PaperLib.Topology.FixedPoint.MultivaluedPicard`:

1. **Symmetric constant-coefficient existence (`corollary4_10_symmetric_hardyRogers_counterexample`,
   `corollary4_10_nonvacuity_witness`)**:
   - In Corollary 4.10 (`\label{A11}`, lines 906--913), the first sentence claims unconditionally
     that $T$ admits a fixed point under $a_1 + 2a_2 + 2s a_3 < 1$, placing the side condition
     "either $T$ is $h$-upper semicontinuous or $s a_2 + s a_3 < 1$" only in the second sentence
     for $\mathrm{SFix}(T)$. On the complete $3$-$b$-metric space
     `(SymmCounterPoint, symmCounterDist)` ($X = \{0, z^*\} \cup \{\frac{1}{2} \cdot 4^{-n} :
     n \in \mathbb{N}\}$), the map $T(x_n) = \{x_{n+1}\}$, $T(0) = \{z^*\}$, $T(z^*) = \{x_0\}$
     satisfies all hypotheses of the first sentence with $a_1 = 0, a_2 = 2/5, a_3 = 0$
     ($a_1 + 2a_2 + 2s a_3 = 4/5 < 1$), yet fails the side condition and has
     $\mathrm{Fix}(T) = \emptyset$ (`Function.multivaluedFixedPoints`).
   - `corollary4_10_nonvacuity_witness` verifies all hypotheses and conclusions of Corollary 4.10
     and the repaired theorem `exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers` for
     $T(x) = \{x / 3\}$ on $(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$, yielding
     $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$ (`Function.IsStrictMultivaluedFixedPt`,
     `Function.strictMultivaluedFixedPoints`, `Function.multivaluedFixedPoints`).
2. **Strict fixed-point equality for iterates (`corollary5_5_iterate_sfix_ne_fix_counterexample`,
   `corollary5_5_nonvacuity_witness`)**:
   - In Corollary 5.5 (`\label{cor*}`, lines 998--1013), the first conclusion asserts
     $\mathrm{SFix}(T) = \mathrm{Fix}(T)$ without assuming $a + e + f < 1$, placing $a + e + f < 1$
     only in the "Moreover" sentence. On `Fin 3` with canonical `BMetric.discreteDist` ($s = 1$)
     and $p = 1$, the map $T(0) = \{0\}$, $T(1) = T(2) = \{1, 2\}$ satisfies all hypotheses of the
     first sentence (including $\mathrm{SFix}(T) \neq \emptyset$, $a = 1/4, b = c = e = 0,
     f = 4/5$, $a + b + c + 2s\min\{e, f\} < 1$, $\gamma < 1$, the Hardy--Rogers inequality for
     $T^1$ via `Function.setValuedIter`, and all three side conditions (a), (b), (c)), yet
     $\mathrm{SFix}(T) \neq \mathrm{Fix}(T)$ (`Function.strictMultivaluedFixedPoints`,
     `Function.multivaluedFixedPoints`).
   - `corollary5_5_nonvacuity_witness` verifies all hypotheses of Corollary 5.5 including
     $a + e + f < 1$ and the strict fixed-point collapse $\mathrm{SFix}(T) = \mathrm{Fix}(T) =
     \{0\}$ on $(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ for $T(x) = \{-x/4, x/4\}$ and $p = 2$.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13286

section SymmetricHardyRogersCounterexample

/-- Carrier $X = \{0, z^*\} \cup \{\frac{1}{2} \cdot 4^{-n} : n \in \mathbb{N}\}$: `none`
represents $0$, `some none` represents $z^*$, and `some (some n)` represents
$x_n = \frac{1}{2} \cdot 4^{-n}$. -/
abbrev SymmCounterPoint := Option (Option ℕ)

/-- Canonical real coordinate on `SymmCounterPoint` (`0` for `none` and `some none`, and
$\frac{1}{2} \cdot 4^{-n}$ for `some (some n)`). -/
noncomputable def symmCounterVal : SymmCounterPoint → ℝ
  | none => 0
  | some none => 0
  | some (some n) => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n

/-- $3$-$b$-metric on `SymmCounterPoint` with $d(0, z^*) = 3$, $d(z^*, x_0) = 2$,
$d(z^*, x_{n+1}) = 1$, and $d(p, q) = |\mathrm{val}(p) - \mathrm{val}(q)|$ for
$p, q \in \{0\} \cup \{x_n\}$. -/
noncomputable def symmCounterDist : SymmCounterPoint → SymmCounterPoint → ℝ
  | none, none => 0
  | some none, some none => 0
  | none, some none => 3
  | some none, none => 3
  | some none, some (some 0) => 2
  | some (some 0), some none => 2
  | some none, some (some (_ + 1)) => 1
  | some (some (_ + 1)), some none => 1
  | p, q => |symmCounterVal p - symmCounterVal q|

private lemma symmCounterDist_self (p : SymmCounterPoint) : symmCounterDist p p = 0 := by
  rcases p with _ | (_ | (_ | n)) <;> simp [symmCounterDist]

private lemma symmCounterDist_symm (p q : SymmCounterPoint) :
    symmCounterDist p q = symmCounterDist q p := by
  rcases p with _ | (_ | (_ | m)) <;> rcases q with _ | (_ | (_ | n)) <;>
    simp [symmCounterDist, abs_sub_comm]

private lemma symmCounterDist_nonneg (p q : SymmCounterPoint) : 0 ≤ symmCounterDist p q := by
  rcases p with _ | (_ | (_ | m)) <;> rcases q with _ | (_ | (_ | n)) <;>
    simp [symmCounterDist]

private lemma symmCounterDist_eq_abs {p q : SymmCounterPoint}
    (hp : p ≠ some none) (hq : q ≠ some none) :
    symmCounterDist p q = |symmCounterVal p - symmCounterVal q| := by
  rcases p with _ | (_ | m) <;> rcases q with _ | (_ | n) <;>
    first | exact absurd rfl hp | exact absurd rfl hq | simp [symmCounterDist, symmCounterVal]

private lemma symmCounterDist_eq_zero_iff (p q : SymmCounterPoint) :
    symmCounterDist p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact symmCounterDist_self _⟩
  rcases p with _ | (_ | m) <;> rcases q with _ | (_ | n)
  · rfl
  · simp [symmCounterDist] at h0
  · simp [symmCounterDist, symmCounterVal] at h0
  · simp [symmCounterDist] at h0
  · rfl
  · rcases n with _ | k <;> simp [symmCounterDist] at h0
  · simp [symmCounterDist, symmCounterVal] at h0
  · rcases m with _ | k <;> simp [symmCounterDist] at h0
  · simp only [symmCounterDist, symmCounterVal, abs_eq_zero, sub_eq_zero] at h0
    have hpow : (1 / 4 : ℝ) ^ m = (1 / 4 : ℝ) ^ n := by linarith
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd hpow (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt).ne'
    · rfl
    · exact absurd hpow (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt).ne

private lemma symmCounterDist_le_three (p q : SymmCounterPoint) : symmCounterDist p q ≤ 3 := by
  have hpow : ∀ n : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 / 2 := fun n ↦ by
    have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rcases p with _ | (_ | m) <;> rcases q with _ | (_ | n)
  · simp [symmCounterDist]
  · simp [symmCounterDist]
  · simp only [symmCounterDist, symmCounterVal, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]; linarith [hpow n]
  · simp [symmCounterDist]
  · simp [symmCounterDist]
  · rcases n with _ | k <;> simp [symmCounterDist]; norm_num
  · simp only [symmCounterDist, symmCounterVal, sub_zero]
    rw [abs_of_nonneg (by positivity)]; linarith [hpow m]
  · rcases m with _ | k <;> simp [symmCounterDist]; norm_num
  · simp only [symmCounterDist, symmCounterVal]
    have hm : 0 ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m := by positivity
    have hn : 0 ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by positivity
    rw [abs_le]; constructor <;> linarith [hpow m, hpow n]

private lemma symmCounterDist_zstar_ge_one {p : SymmCounterPoint} (hp : p ≠ some none) :
    1 ≤ symmCounterDist (some none) p := by
  rcases p with _ | (_ | (_ | n)) <;> first | exact absurd rfl hp | simp [symmCounterDist]

/-- `(SymmCounterPoint, symmCounterDist)` is a complete $3$-$b$-metric space. -/
theorem symmCounterDist_isBMetric_and_isComplete :
    BMetric.IsBMetric 3 symmCounterDist ∧ BMetric.IsComplete symmCounterDist := by
  have hd : BMetric.IsBMetric 3 symmCounterDist := by
    refine ⟨by norm_num, symmCounterDist_nonneg, symmCounterDist_eq_zero_iff,
      symmCounterDist_symm, ?_⟩
    intro p q r
    by_cases hpz : p = some none
    · subst hpz
      by_cases hqz : q = some none
      · subst hqz; rw [symmCounterDist_self]
        linarith [symmCounterDist_nonneg (some none) r, symmCounterDist_nonneg r (some none)]
      · by_cases hrz : r = some none
        · subst hrz; rw [symmCounterDist_self, zero_add]
          linarith [symmCounterDist_nonneg (some none) q]
        · linarith [symmCounterDist_le_three (some none) q, symmCounterDist_zstar_ge_one hrz,
            symmCounterDist_nonneg r q]
    · by_cases hrz : r = some none
      · subst hrz
        by_cases hqz : q = some none
        · subst hqz; rw [symmCounterDist_self, add_zero]
          linarith [symmCounterDist_nonneg p (some none)]
        · have h1 : 1 ≤ symmCounterDist p (some none) := by
            rw [symmCounterDist_symm]; exact symmCounterDist_zstar_ge_one hpz
          linarith [symmCounterDist_le_three p q, symmCounterDist_nonneg (some none) q]
      · by_cases hqz : q = some none
        · subst hqz
          have h2 := symmCounterDist_zstar_ge_one hrz
          rw [symmCounterDist_symm] at h2
          linarith [symmCounterDist_le_three p (some none), symmCounterDist_nonneg p r]
        · rw [symmCounterDist_eq_abs hpz hqz, symmCounterDist_eq_abs hrz hqz,
            symmCounterDist_eq_abs hpz hrz]
          have htri := abs_sub_le (symmCounterVal p) (symmCounterVal r) (symmCounterVal q)
          linarith [abs_nonneg (symmCounterVal p - symmCounterVal q)]
  refine ⟨hd, fun u hu ↦ ?_⟩
  by_cases hinf : ∃ N, ∀ n ≥ N, u n ≠ some none
  · rcases hinf with ⟨N, hN⟩
    have hcauchy_real : CauchySeq (fun n ↦ symmCounterVal (u (n + N))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hu ε hε with ⟨M, hM⟩
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq, ← symmCounterDist_eq_abs (hN (m + N) (by omega)) (hN (n + N) (by omega))]
      exact hM (m + N) (by omega) (n + N) (by omega)
    rcases cauchySeq_tendsto_of_complete hcauchy_real with ⟨L, hL⟩
    by_cases hL0 : L = 0
    · subst hL0
      refine ⟨none, ?_⟩
      rw [BMetric.convergesTo_iff, ← tendsto_add_atTop_iff_nat N]
      have hrew : (fun n ↦ symmCounterDist (u (n + N)) none) =
          fun n ↦ |symmCounterVal (u (n + N)) - 0| := by
        ext n
        have hnone : (none : SymmCounterPoint) ≠ some none := by simp
        simpa [symmCounterVal] using symmCounterDist_eq_abs (hN (n + N) (by omega)) hnone
      rw [hrew]
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hL
    · have hL_pos : 0 < L := by
        refine lt_of_le_of_ne ?_ (Ne.symm hL0)
        exact ge_of_tendsto' hL fun n ↦ by
          rcases u (n + N) with _ | (_ | a) <;> simp [symmCounterVal]
      rcases Metric.tendsto_atTop.mp hL (L / 2) (by linarith) with ⟨K, hK⟩
      have hne_none : ∀ k ≥ K, u (k + N) ≠ none := by
        intro k hk hnone
        have h1 := hK k hk
        rw [hnone, Real.dist_eq] at h1
        simp only [symmCounterVal, zero_sub, abs_neg] at h1
        rw [abs_of_pos hL_pos] at h1
        linarith
      have hmin_gap : ∀ k m : ℕ, m ≠ k →
          (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k ≤
            |(1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k| := by
        have hlt_gap : ∀ a b : ℕ, a < b →
            (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ a ≤
              (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ a - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ b := fun a b hab ↦ by
          have hp : (1 / 4 : ℝ) ^ b ≤ (1 / 4 : ℝ) ^ (a + 1) :=
            pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hab
          rw [pow_succ'] at hp; linarith
        intro k m hm
        rcases lt_trichotomy m k with hlt | rfl | hgt
        · have hk_le : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ m :=
            pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hlt.le
          rw [abs_of_nonneg (by linarith)]
          exact (mul_le_mul_of_nonneg_left hk_le (by norm_num)).trans (hlt_gap m k hlt)
        · exact absurd rfl hm
        · have hm_le : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ k :=
            pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hgt.le
          rw [abs_of_nonpos (by linarith), neg_sub]
          exact hlt_gap k m hgt
      rcases Metric.cauchySeq_iff.mp hcauchy_real ((3 / 8 : ℝ) * L) (by positivity) with
        ⟨M, hM⟩
      let R := max K M
      have huR_ne1 : u (R + N) ≠ some none := hN (R + N) (by omega)
      have huR_ne2 : u (R + N) ≠ none := hne_none R (le_max_left K M)
      let k₁ := match u (R + N) with | some (some a) => a | _ => 0
      have huR : u (R + N) = some (some k₁) := by
        rcases h_a : u (R + N) with _ | (_ | a) <;>
          first | exact absurd h_a huR_ne1 | exact absurd h_a huR_ne2 | (dsimp only [k₁]; rw [h_a])
      have hk₁_lower : (3 / 8 : ℝ) * L ≤ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k₁ := by
        have h1 := hK R (le_max_left K M)
        rw [huR, Real.dist_eq, abs_sub_lt_iff] at h1; simp only [symmCounterVal] at h1; linarith
      have hev : ∀ᶠ n in atTop, symmCounterDist (u n) (some (some k₁)) = 0 := by
        rw [eventually_atTop]
        refine ⟨R + N, fun n hn ↦ ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, n = j + N := ⟨n - N, by omega⟩
        have h1 : u (j + N) ≠ some none := hN (j + N) (by omega)
        have h2 : u (j + N) ≠ none := hne_none j ((le_max_left K M).trans (by omega))
        rcases h_a : u (j + N) with _ | (_ | m)
        · exact absurd h_a h2
        · exact absurd h_a h1
        · have hdist_lt := hM j ((le_max_right K M).trans (by omega)) R (le_max_right K M)
          rw [h_a, huR, Real.dist_eq] at hdist_lt; simp only [symmCounterVal] at hdist_lt
          have hmk : m = k₁ := by by_contra hne; linarith [hmin_gap k₁ m hne, hk₁_lower]
          subst hmk; exact symmCounterDist_self _
      refine ⟨some (some k₁), ?_⟩
      rw [BMetric.convergesTo_iff]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · push Not at hinf
    refine ⟨some none, ?_⟩
    rw [BMetric.convergesTo_iff]
    rcases hu (1 / 2) (by norm_num) with ⟨N, hN⟩
    rcases hinf N with ⟨M, hMN, hMz⟩
    have hev : ∀ᶠ n in atTop, symmCounterDist (u n) (some none) = 0 := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have heq : u n = some none := by
        by_contra hne
        have h1 : 1 ≤ symmCounterDist (u n) (u M) := by
          rw [hMz, symmCounterDist_symm]
          exact symmCounterDist_zstar_ge_one hne
        linarith [hN n hn M hMN]
      rw [heq, symmCounterDist_self]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Counterexample showing the necessity of $h$-upper semicontinuity or $s a_2 + s a_3 < 1$ for
fixed-point existence in the symmetric constant-coefficient Hardy--Rogers theorem when $s \ge 3$:
on the complete $3$-$b$-metric space `(SymmCounterPoint, symmCounterDist)`, the singleton-valued
map $T(x_n) = \{x_{n+1}\}$, $T(0) = \{z^*\}$, $T(z^*) = \{x_0\}$ satisfies
$a_1, a_2, a_3 \in [0, 1)$ with $a_1 = 0, a_2 = 2/5, a_3 = 0$ ($a_1 + 2a_2 + 2 s a_3 = 4/5 < 1$),
maps into $\mathcal{C}(X)$, and satisfies the symmetric Hardy--Rogers inequality, yet fails the
side condition and has $\mathrm{Fix}(T) = \emptyset$ (`Function.multivaluedFixedPoints`). -/
theorem corollary4_10_symmetric_hardyRogers_counterexample :
    let step : SymmCounterPoint → SymmCounterPoint := fun p ↦
      match p with
      | none => some none
      | some none => some (some 0)
      | some (some n) => some (some (n + 1))
    let T : SymmCounterPoint → Set SymmCounterPoint := fun p ↦ {step p}
    let a₁ : ℝ := 0
    let a₂ : ℝ := 2 / 5
    let a₃ : ℝ := 0
    BMetric.IsBMetric 3 symmCounterDist ∧
    BMetric.IsComplete symmCounterDist ∧
    (0 ≤ a₁ ∧ a₁ < 1) ∧ (0 ≤ a₂ ∧ a₂ < 1) ∧ (0 ≤ a₃ ∧ a₃ < 1) ∧
    (a₁ + 2 * a₂ + 2 * 3 * a₃ < 1) ∧
    IsNonemptyClosedMap symmCounterDist T ∧
    (∀ p q : SymmCounterPoint,
      genHausdorffBDist symmCounterDist (T p) (T q) ≤
        ENNReal.ofReal
          (a₁ * symmCounterDist p q +
            a₂ * (BMetric.ptSetDist symmCounterDist p (T p) +
              BMetric.ptSetDist symmCounterDist q (T q)) +
            a₃ * (BMetric.ptSetDist symmCounterDist p (T q) +
              BMetric.ptSetDist symmCounterDist q (T p)))) ∧
    ¬ (IsHUpperSemicontinuous symmCounterDist T ∨ 3 * a₂ + 3 * a₃ < 1) ∧
    Function.multivaluedFixedPoints T = ∅ := by
  intro step T a₁ a₂ a₃
  rcases symmCounterDist_isBMetric_and_isComplete with ⟨hd, hcomp⟩
  have hT : IsNonemptyClosedMap symmCounterDist T := isNonemptyClosedMap_singleton hd step
  have hineq : ∀ p q : SymmCounterPoint,
      genHausdorffBDist symmCounterDist (T p) (T q) ≤
        ENNReal.ofReal
          (a₁ * symmCounterDist p q +
            a₂ * (BMetric.ptSetDist symmCounterDist p (T p) +
              BMetric.ptSetDist symmCounterDist q (T q)) +
            a₃ * (BMetric.ptSetDist symmCounterDist p (T q) +
              BMetric.ptSetDist symmCounterDist q (T p))) := by
    intro p q
    simp only [T, genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton, a₁, a₂, a₃,
      zero_mul, zero_add, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiag_none : symmCounterDist none (step none) = 3 := by simp [step, symmCounterDist]
    have hdiag_zstar : symmCounterDist (some none) (step (some none)) = 2 := by
      simp [step, symmCounterDist]
    have hdiag_xn : ∀ n : ℕ,
        symmCounterDist (some (some n)) (step (some (some n))) =
          (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ n := by
      intro n
      simp only [step, symmCounterDist, symmCounterVal]
      have hp : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ n :=
        pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (Nat.le_succ n)
      rw [abs_of_nonneg (by linarith)]
      ring
    have hzx : ∀ k : ℕ, symmCounterDist (step (some none)) (step (some (some k))) ≤
        (2 / 5 : ℝ) * (2 + (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) := fun k ↦ by
      simp only [step, symmCounterDist, symmCounterVal, pow_zero, pow_succ']
      have hk0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have hk1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [abs_of_nonneg (by linarith)]; ring_nf; linarith
    rcases p with _ | (_ | m) <;> rcases q with _ | (_ | n)
    · rw [symmCounterDist_self]; positivity
    · simp [step, symmCounterDist]; norm_num
    · have h1 : symmCounterDist (step none) (step (some (some n))) = 1 := rfl
      rw [h1, hdiag_none, hdiag_xn n]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n by positivity]
    · simp [step, symmCounterDist]; norm_num
    · rw [symmCounterDist_self]; positivity
    · rw [hdiag_zstar, hdiag_xn n]; exact hzx n
    · have h1 : symmCounterDist (step (some (some m))) (step none) = 1 := rfl
      rw [h1, hdiag_xn m, hdiag_none]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m by positivity]
    · rw [symmCounterDist_symm, hdiag_xn m, hdiag_zstar, add_comm]; exact hzx m
    · rw [hdiag_xn m, hdiag_xn n]
      simp only [step, symmCounterDist, symmCounterVal, pow_succ']
      have hm0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
      have hn0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
      have habs :
          |(1 / 2 : ℝ) * (1 / 4 * (1 / 4) ^ m) - (1 / 2 : ℝ) * (1 / 4 * (1 / 4) ^ n)| ≤
            (1 / 8 : ℝ) * (1 / 4) ^ m + (1 / 8 : ℝ) * (1 / 4) ^ n := by
        rw [abs_le]; constructor <;> linarith
      linarith
  have hfix_empty : Function.multivaluedFixedPoints T = ∅ := by
    ext p
    rw [Function.mem_multivaluedFixedPoints, mem_empty_iff_false, iff_false]
    rcases p with _ | (_ | n) <;> simp [T, step]
  have hnot_cond : ¬ (IsHUpperSemicontinuous symmCounterDist T ∨ 3 * a₂ + 3 * a₃ < 1) := by
    intro hcond
    rcases (exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers hd hcomp
      (by norm_num [a₁]) (by norm_num [a₂]) (by norm_num [a₃])
      (by norm_num [a₁, a₂, a₃]) hT hineq hcond).1 with ⟨w, hw⟩
    have hw_mem : w ∈ Function.multivaluedFixedPoints T :=
      Function.mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mpr hw
    rw [hfix_empty] at hw_mem
    exact hw_mem
  exact ⟨hd, hcomp, by norm_num [a₁], by norm_num [a₂], by norm_num [a₃],
    by norm_num [a₁, a₂, a₃], hT, hineq, hnot_cond, hfix_empty⟩

/-- Non-vacuity witness for the symmetric constant-coefficient Hardy--Rogers theorem
`exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers` on
$(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via $T(x) = \{x / 3\}$ with strictly positive constants
$a_1 = 1 / 9$, $a_2 = 1 / 16$, $a_3 = 1 / 16$, yielding $\mathrm{SFix}(T) = \mathrm{Fix}(T) =
\{0\}$ (`Function.IsStrictMultivaluedFixedPt`, `Function.strictMultivaluedFixedPoints`,
`Function.multivaluedFixedPoints`). -/
theorem corollary4_10_nonvacuity_witness :
    let T : ℝ → Set ℝ := fun x ↦ {x / 3}
    let a₁ : ℝ := 1 / 9
    let a₂ : ℝ := 1 / 16
    let a₃ : ℝ := 1 / 16
    BMetric.IsBMetric 2 BMetric.sqDist ∧
    BMetric.IsComplete BMetric.sqDist ∧
    (0 ≤ a₁ ∧ a₁ < 1) ∧ (0 ≤ a₂ ∧ a₂ < 1) ∧ (0 ≤ a₃ ∧ a₃ < 1) ∧
    (a₁ + 2 * a₂ + 2 * 2 * a₃ < 1) ∧
    IsNonemptyClosedMap BMetric.sqDist T ∧
    (∀ x y : ℝ,
      genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
        ENNReal.ofReal
          (a₁ * BMetric.sqDist x y +
            a₂ * (BMetric.ptSetDist BMetric.sqDist x (T x) +
              BMetric.ptSetDist BMetric.sqDist y (T y)) +
            a₃ * (BMetric.ptSetDist BMetric.sqDist x (T y) +
              BMetric.ptSetDist BMetric.sqDist y (T x)))) ∧
    (IsHUpperSemicontinuous BMetric.sqDist T ∨ 2 * a₂ + 2 * a₃ < 1) ∧
    Function.IsStrictMultivaluedFixedPt T 0 ∧
    ((∃ w : ℝ, Function.IsMultivaluedFixedPt T w) ∧
      Function.strictMultivaluedFixedPoints T = {0} ∧
        Function.multivaluedFixedPoints T = {0}) := by
  intro T a₁ a₂ a₃
  have hd := BMetric.isBMetric_two_sqDist
  have hcomp := BMetric.isComplete_sqDist
  have hT : IsNonemptyClosedMap BMetric.sqDist T :=
    isNonemptyClosedMap_singleton hd (fun x : ℝ ↦ x / 3)
  have hineq : ∀ x y : ℝ,
      genHausdorffBDist BMetric.sqDist (T x) (T y) ≤
        ENNReal.ofReal
          (a₁ * BMetric.sqDist x y +
            a₂ * (BMetric.ptSetDist BMetric.sqDist x (T x) +
              BMetric.ptSetDist BMetric.sqDist y (T y)) +
            a₃ * (BMetric.ptSetDist BMetric.sqDist x (T y) +
              BMetric.ptSetDist BMetric.sqDist y (T x))) := by
    intro x y
    rw [genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton,
      BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hd.nonneg x (x / 3)
    have h2 := hd.nonneg y (y / 3)
    have h3 := hd.nonneg x (y / 3)
    have h4 := hd.nonneg y (x / 3)
    have heq : BMetric.sqDist (x / 3) (y / 3) = (1 / 9 : ℝ) * BMetric.sqDist x y := by
      simp only [BMetric.sqDist_apply]; ring
    dsimp only [a₁, a₂, a₃] at *
    nlinarith [heq]
  have hcond : IsHUpperSemicontinuous BMetric.sqDist T ∨ 2 * a₂ + 2 * a₃ < 1 :=
    Or.inr (by norm_num [a₂, a₃])
  have h0 : Function.IsStrictMultivaluedFixedPt T 0 := by simp [T]
  have hres := exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers hd hcomp
    (by norm_num [a₁]) (by norm_num [a₂]) (by norm_num [a₃])
    (by norm_num [a₁, a₂, a₃]) hT hineq hcond
  exact ⟨hd, hcomp, by norm_num [a₁], by norm_num [a₂], by norm_num [a₃],
    by norm_num [a₁, a₂, a₃], hT, hineq, hcond, h0, hres.1, hres.2 0 h0⟩

end SymmetricHardyRogersCounterexample

section IterateStrictFixedPointCounterexample

/-- Counterexample showing the necessity of $a + e + f < 1$ for $\mathrm{SFix}(T) =
\mathrm{Fix}(T)$ in the constant-coefficient $p$-Hardy--Rogers iterate theorem: on `Fin 3` with
canonical `BMetric.discreteDist` ($s = 1$) and $p = 1$, the map $T(0) = \{0\}$,
$T(1) = T(2) = \{1, 2\}$ has $0 \in \mathrm{SFix}(T)$, satisfies $a, b, c, e, f \in [0, 1)$ with
$a = 1/4, b = c = e = 0, f = 4/5$, $a + b + c + 2s\min\{e, f\} < 1$, $\gamma(t) < 1$, the
Hardy--Rogers inequality for $T^1$, and all three side conditions (a) $h$-upper semicontinuity,
(b) $s(c + e) < 1$, and (c) $s(b + f) < 1$, yet fails $a + e + f < 1$ and has
$\mathrm{SFix}(T) \neq \mathrm{Fix}(T)$ (`Function.strictMultivaluedFixedPoints`,
`Function.multivaluedFixedPoints`, with $T^1$ via `Function.setValuedIter`). -/
theorem corollary5_5_iterate_sfix_ne_fix_counterexample :
    let T : Fin 3 → Set (Fin 3) := fun x ↦ if x = 0 then {0} else {1, 2}
    let a : ℝ := 1 / 4
    let b : ℝ := 0
    let c : ℝ := 0
    let e : ℝ := 0
    let f : ℝ := 4 / 5
    let p : ℕ := 1
    BMetric.IsBMetric 1 (BMetric.discreteDist : Fin 3 → Fin 3 → ℝ) ∧
    BMetric.IsComplete (BMetric.discreteDist : Fin 3 → Fin 3 → ℝ) ∧
    1 ≤ p ∧
    IsNonemptyClosedMap BMetric.discreteDist T ∧
    (Function.strictMultivaluedFixedPoints T).Nonempty ∧
    (0 ≤ a ∧ a < 1) ∧ (0 ≤ b ∧ b < 1) ∧ (0 ≤ c ∧ c < 1) ∧
    (0 ≤ e ∧ e < 1) ∧ (0 ≤ f ∧ f < 1) ∧
    (a + b + c + 2 * 1 * min e f < 1) ∧
    (∀ t ≥ 0, hardyRogersRatio 1 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ e) (fun _ ↦ f) t < 1) ∧
    IsNonemptyClosedMap BMetric.discreteDist (Function.setValuedIter T p) ∧
    (∀ x y : Fin 3,
      genHausdorffBDist BMetric.discreteDist
          (Function.setValuedIter T p x) (Function.setValuedIter T p y) ≤
        ENNReal.ofReal
          (a * BMetric.discreteDist x y +
            b * BMetric.ptSetDist BMetric.discreteDist x (Function.setValuedIter T p x) +
            c * BMetric.ptSetDist BMetric.discreteDist y (Function.setValuedIter T p y) +
            e * BMetric.ptSetDist BMetric.discreteDist x (Function.setValuedIter T p y) +
            f * BMetric.ptSetDist BMetric.discreteDist y (Function.setValuedIter T p x))) ∧
    IsHUpperSemicontinuous BMetric.discreteDist (Function.setValuedIter T p) ∧
    (1 * (c + e) < 1) ∧
    (1 * (b + f) < 1) ∧
    ¬ (a + e + f < 1) ∧
    Function.strictMultivaluedFixedPoints T ≠ Function.multivaluedFixedPoints T := by
  intro T a b c e f p
  have hd := BMetric.isBMetric_one_discreteDist (Fin 3)
  have hcomp := BMetric.isComplete_discreteDist (Fin 3)
  have hT : IsNonemptyClosedMap BMetric.discreteDist T := by
    intro x
    fin_cases x
    · simpa [T] using isNonemptyClosedSet_singleton hd (0 : Fin 3)
    · simpa [T] using isNonemptyClosedSet_pair hd (1 : Fin 3) 2
    · simpa [T] using isNonemptyClosedSet_pair hd (1 : Fin 3) 2
  have hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty := ⟨0, by simp [T]⟩
  have hTp : IsNonemptyClosedMap BMetric.discreteDist (Function.setValuedIter T p) := fun x ↦ by
    simpa only [p, Function.setValuedIter_one] using hT x
  have hratio : ∀ t ≥ 0, hardyRogersRatio 1 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ e) (fun _ ↦ f) t < 1 := by
    intro t _
    simp [hardyRogersRatio_def, a, b, c, e, f]
    norm_num
  have hineq : ∀ x y : Fin 3,
      genHausdorffBDist BMetric.discreteDist
          (Function.setValuedIter T p x) (Function.setValuedIter T p y) ≤
        ENNReal.ofReal
          (a * BMetric.discreteDist x y +
            b * BMetric.ptSetDist BMetric.discreteDist x (Function.setValuedIter T p x) +
            c * BMetric.ptSetDist BMetric.discreteDist y (Function.setValuedIter T p y) +
            e * BMetric.ptSetDist BMetric.discreteDist x (Function.setValuedIter T p y) +
            f * BMetric.ptSetDist BMetric.discreteDist y (Function.setValuedIter T p x)) := by
    intro x y
    simp only [p, Function.setValuedIter_one]
    have h01 :
        genHausdorffBDist BMetric.discreteDist ({0} : Set (Fin 3)) {1, 2} = ENNReal.ofReal 1 := by
      rw [genHausdorffBDist_singleton_pair hd]; simp [BMetric.discreteDist_eq_ite]
    have h01_pt : BMetric.ptSetDist BMetric.discreteDist (0 : Fin 3) {1, 2} = 1 := by
      rw [ptSetDist_pair hd, BMetric.discreteDist_of_ne (by decide),
        BMetric.discreteDist_of_ne (by decide), min_self]
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp [T, hx, hy, genHausdorffBDist_self hd]
    · have hTx : T x = ({0} : Set (Fin 3)) := by simp [T, hx]
      have hTy : T y = ({1, 2} : Set (Fin 3)) := by simp [T, hy]
      rw [hTx, hTy, h01, hx]
      simp only [BMetric.ptSetDist_singleton]
      rw [BMetric.discreteDist_of_ne (Ne.symm hy), BMetric.discreteDist_of_ne hy]
      dsimp only [a, b, c, e, f]; simp only [zero_mul, add_zero]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have hTx : T x = ({1, 2} : Set (Fin 3)) := by simp [T, hx]
      have hTy : T y = ({0} : Set (Fin 3)) := by simp [T, hy]
      rw [hTx, hTy, genHausdorffBDist_symm, h01, hy, h01_pt,
        BMetric.discreteDist_of_ne hx]
      dsimp only [a, b, c, e, f]; simp only [zero_mul, add_zero]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have hTx : T x = ({1, 2} : Set (Fin 3)) := by simp [T, hx]
      have hTy : T y = ({1, 2} : Set (Fin 3)) := by simp [T, hy]
      rw [hTx, hTy, genHausdorffBDist_self hd]
      exact zero_le
  have husc : IsHUpperSemicontinuous BMetric.discreteDist (Function.setValuedIter T p) := by
    intro x u hu
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (BMetric.convergesTo_iff.mp hu) (1 / 2) (by norm_num)
    have hev : ∀ᶠ n in atTop,
        directedExcessEDist BMetric.discreteDist (Function.setValuedIter T p (u n))
          (Function.setValuedIter T p x) = 0 := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at hlt
      have heq : u n = x := by
        by_contra hne
        rw [BMetric.discreteDist_of_ne hne] at hlt
        norm_num at hlt
      rw [heq]
      have h0 := genHausdorffBDist_self hd (Function.setValuedIter T p x)
      rw [genHausdorffBDist_def, max_self] at h0
      exact h0
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hne : Function.strictMultivaluedFixedPoints T ≠ Function.multivaluedFixedPoints T := by
    intro heq
    have h1 : (1 : Fin 3) ∈ Function.multivaluedFixedPoints T := by simp [T]
    rw [← heq, Function.mem_strictMultivaluedFixedPoints] at h1
    have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := by
      rw [← h1]; simp [T]
    exact absurd (mem_singleton_iff.mp h2) (by decide)
  refine ⟨hd, hcomp, le_rfl, hT, hsfix, by norm_num [a], by norm_num [b], by norm_num [c],
    by norm_num [e], by norm_num [f], ?_, hratio, hTp, hineq, husc,
    by norm_num [c, e], by norm_num [b, f], by norm_num [a, e, f], hne⟩
  dsimp only [a, b, c, e, f]
  rw [min_eq_left (by norm_num)]
  norm_num

/-- Non-vacuity witness for the constant-coefficient $p$-Hardy--Rogers iterate theorem
`exists_fixedPt_iterate_const_hardyRogers` on $(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via
the genuinely multivalued mapping $T(x) = \{-x/4, x/4\}$ with $p = 2$, strictly positive constants
$a = 1 / 256, b = c = e = f = 1 / 16$ satisfying $a + e + f < 1$, and strict fixed-point collapse
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$ (`Function.IsStrictMultivaluedFixedPt`,
`Function.strictMultivaluedFixedPoints`, `Function.multivaluedFixedPoints`, and
`Function.setValuedIter`). -/
theorem corollary5_5_nonvacuity_witness :
    let T : ℝ → Set ℝ := fun x ↦ {-(x / 4), x / 4}
    let a : ℝ := 1 / 256
    let b : ℝ := 1 / 16
    let c : ℝ := 1 / 16
    let e : ℝ := 1 / 16
    let f : ℝ := 1 / 16
    let p : ℕ := 2
    BMetric.IsBMetric 2 BMetric.sqDist ∧
    BMetric.IsComplete BMetric.sqDist ∧
    1 ≤ p ∧
    IsNonemptyClosedMap BMetric.sqDist T ∧
    (Function.strictMultivaluedFixedPoints T).Nonempty ∧
    Function.IsStrictMultivaluedFixedPt T 0 ∧
    (0 ≤ a ∧ a < 1) ∧ (0 ≤ b ∧ b < 1) ∧ (0 ≤ c ∧ c < 1) ∧
    (0 ≤ e ∧ e < 1) ∧ (0 ≤ f ∧ f < 1) ∧
    (a + b + c + 2 * 2 * min e f < 1) ∧
    (∀ t ≥ 0, hardyRogersRatio 2 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ e) (fun _ ↦ f) t < 1) ∧
    IsNonemptyClosedMap BMetric.sqDist (Function.setValuedIter T p) ∧
    (∀ x y : ℝ,
      genHausdorffBDist BMetric.sqDist
          (Function.setValuedIter T p x) (Function.setValuedIter T p y) ≤
        ENNReal.ofReal
          (a * BMetric.sqDist x y +
            b * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T p x) +
            c * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T p y) +
            e * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T p y) +
            f * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T p x))) ∧
    (IsHUpperSemicontinuous BMetric.sqDist (Function.setValuedIter T p) ∨
      2 * (c + e) < 1 ∨ 2 * (b + f) < 1) ∧
    (a + e + f < 1) ∧
    ((∃ z : ℝ, Function.IsMultivaluedFixedPt (Function.setValuedIter T p) z) ∧
      Function.strictMultivaluedFixedPoints T = {0} ∧ Function.multivaluedFixedPoints T = {0} ∧
        Function.strictMultivaluedFixedPoints T = Function.multivaluedFixedPoints T) := by
  intro T a b c e f p
  have hd := BMetric.isBMetric_two_sqDist
  have hcomp := BMetric.isComplete_sqDist
  have hT : IsNonemptyClosedMap BMetric.sqDist T := fun x ↦
    isNonemptyClosedSet_pair hd (-(x / 4)) (x / 4)
  have h0 : Function.IsStrictMultivaluedFixedPt T 0 := by
    rw [Function.isStrictMultivaluedFixedPt_iff]
    ext y
    simp [T]
  have hT2 : ∀ x : ℝ, Function.setValuedIter T 2 x = {-(x / 16), x / 16} := by
    intro x
    ext y
    rw [Function.mem_setValuedIter_succ_iff, Function.setValuedIter_one]
    simp only [T, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, hy⟩
      rcases hu with rfl | rfl <;> rcases hy with rfl | rfl
      · right; ring
      · left; ring
      · left; ring
      · right; ring
    · rintro (rfl | rfl)
      · exact ⟨x / 4, Or.inr rfl, Or.inl (by ring)⟩
      · exact ⟨-(x / 4), Or.inl rfl, Or.inl (by ring)⟩
  have hTp : IsNonemptyClosedMap BMetric.sqDist (Function.setValuedIter T p) := fun x ↦ by
    dsimp only [p]
    rw [hT2 x]
    exact isNonemptyClosedSet_pair hd (-(x / 16)) (x / 16)
  have hratio : ∀ t ≥ 0, hardyRogersRatio 2 (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ e) (fun _ ↦ f) t < 1 := by
    intro t _
    rw [hardyRogersRatio_def]
    simp only [le_refl, ↓reduceIte, a, b, c, e, f]
    norm_num
  have hineq : ∀ x y : ℝ,
      genHausdorffBDist BMetric.sqDist
          (Function.setValuedIter T p x) (Function.setValuedIter T p y) ≤
        ENNReal.ofReal
          (a * BMetric.sqDist x y +
            b * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T p x) +
            c * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T p y) +
            e * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T p y) +
            f * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T p x)) := by
    intro x y
    dsimp only [p]
    rw [hT2 x, hT2 y, genHausdorffBDist_pair_pair hd]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt : ∀ u v : ℝ, 0 ≤ BMetric.ptSetDist BMetric.sqDist u {-(v / 16), v / 16} :=
      fun u v ↦ hd.ptSetDist_nonneg u (by simp)
    have hH_le :
        max
          (max (min (BMetric.sqDist (-(x / 16)) (-(y / 16))) (BMetric.sqDist (-(x / 16)) (y / 16)))
            (min (BMetric.sqDist (x / 16) (-(y / 16))) (BMetric.sqDist (x / 16) (y / 16))))
          (max (min (BMetric.sqDist (-(y / 16)) (-(x / 16))) (BMetric.sqDist (-(y / 16)) (x / 16)))
            (min (BMetric.sqDist (y / 16) (-(x / 16))) (BMetric.sqDist (y / 16) (x / 16)))) ≤
          (1 / 256 : ℝ) * BMetric.sqDist x y := by
      refine max_le (max_le ((min_le_left _ _).trans_eq ?_) ((min_le_right _ _).trans_eq ?_))
        (max_le ((min_le_left _ _).trans_eq ?_) ((min_le_right _ _).trans_eq ?_)) <;>
        (simp only [BMetric.sqDist_apply]; ring)
    dsimp only [a, b, c, e, f] at *
    linarith [hpt x x, hpt y y, hpt x y, hpt y x]
  have hsum : a + b + c + 2 * 2 * min e f < 1 := by
    dsimp only [a, b, c, e, f]
    rw [min_self]
    norm_num
  have hres := exists_fixedPt_iterate_const_hardyRogers hd hcomp
    (by norm_num [a]) (by norm_num [b]) (by norm_num [c]) (by norm_num [e]) (by norm_num [e])
    (by norm_num [f]) (by norm_num [f]) hsum (by norm_num [p] : 1 ≤ p) hTp hineq
    (Or.inr (Or.inl (by norm_num [c, e])))
  rcases hres.2 (by norm_num [a, e, f]) 0 h0 with ⟨hsfix_eq, hfix_eq⟩
  exact ⟨hd, hcomp, by norm_num [p], hT, ⟨0, h0⟩, h0, by norm_num [a], by norm_num [b],
    by norm_num [c], by norm_num [e], by norm_num [f], hsum, hratio, hTp, hineq,
    Or.inr (Or.inl (by norm_num [c, e])), by norm_num [a, e, f], hres.1, hsfix_eq, hfix_eq,
    hsfix_eq.trans hfix_eq.symm⟩

end IterateStrictFixedPointCounterexample

end Papers.arxiv_2608_13286
