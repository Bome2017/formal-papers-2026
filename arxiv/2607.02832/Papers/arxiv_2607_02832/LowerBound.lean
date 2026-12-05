module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_02832.Defs
public import Papers.arxiv_2607_02832.DyadicProcess
public import Papers.arxiv_2607_02832.DyadicMoment
import Papers.arxiv_2607_02832.Encoding
import Papers.arxiv_2607_02832.UpperBound

/-!
# From Moments to Line Multiplicity and the Exponential Lower Bound on `A(k)`

This module formalizes Section 5.5 ("From moments to line multiplicity") and Theorem 1.2 of
Samuel Korsky, *North-East Lattice Paths with Few Collinear
Vertices* (`arXiv:2607.02832v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_02832.exists_dir_card_le_levelCount_of_collinear` and
  `Papers.arxiv_2607_02832.avoidsCollinear_realizedPath_of_forall_levelCount_lt`:
  deterministic box reduction mapping collinear subsets of `realizedPath hJ ω` to bounded
  nonvertical normal vectors `(a, b)` with `|a|, |b| ≤ 2 T`, `b ≠ 0`, plus at most one terminal
  endpoint `t = T`.
- `Papers.arxiv_2607_02832.div_pow_le_choose`,
  `Papers.arxiv_2607_02832.div_exp_mul_pow_le_choose`, and
  `Papers.arxiv_2607_02832.prob_exists_levelCount_ge_le`: binomial lower bound and
  fixed-direction Markov tail estimate on `dyadicMeasure J`.
- `Papers.arxiv_2607_02832.lowerBoundSlopeConst`,
  `Papers.arxiv_2607_02832.lowerBoundMultiplicityConst`,
  `Papers.arxiv_2607_02832.prob_exists_nonvertical_levelCount_ge_le`, and
  `Papers.arxiv_2607_02832.exists_dyadicSample_avoidsCollinear`: union bound over all
  relevant nonvertical directions at `m = J` and `K = C₁ J^3`, yielding a `realizedPath` with
  at most `C₃ J^3` collinear vertices for every `J ≥ 25`.
- `Papers.arxiv_2607_02832.totalPathLen_le_maxNoCollinearMoves` and
  `Papers.arxiv_2607_02832.exists_pos_eventually_le_log_maxNoCollinearMoves`: the
  weighted dyadic slope-field lower bound `\log A(k) ≥ c k^{1/3}`.

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`):
  - Section 5.5 (lines 796–874): `exists_dir_card_le_levelCount_of_collinear`,
    `div_exp_mul_pow_le_choose`, `prob_exists_levelCount_ge_le`,
    `prob_exists_nonvertical_levelCount_ge_le`, `exists_dyadicSample_avoidsCollinear`,
    `totalPathLen_le_maxNoCollinearMoves`.
  -  (lines 84–89): `exists_pos_eventually_le_log_maxNoCollinearMoves`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

open MeasureTheory ProbabilityTheory

/-! ### Deterministic box and normal-vector reduction for collinear subsets -/

/-- Any collinear subset `S` of vertices of `realizedPath hJ ω` either has cardinality at most `2`
or lies (apart from at most the terminal endpoint `t = T`) on a nonvertical integer line
`a * t + b * D_t = q` with `|a|, |b| ≤ 2 T` and `b ≠ 0`. -/
theorem exists_dir_card_le_levelCount_of_collinear {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J)
    (S : Finset (Fin (totalPathLen J + 1)))
    (hcol : Collinear ℝ
      ((realizedPath hJ ω).realVertex '' (↑S : Set (Fin (totalPathLen J + 1))))) :
    S.card ≤ 2 ∨
      ∃ a b q : ℤ,
        |a| ≤ 2 * (totalPathLen J : ℤ) ∧ |b| ≤ 2 * (totalPathLen J : ℤ) ∧ b ≠ 0 ∧
          S.card ≤ levelCount J a b ω q + 1 := by
  classical
  let T : ℕ := totalPathLen J
  let S₀ : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ t.castSucc ∈ S
  have hS_sub : S ⊆ insert (Fin.last T) (S₀.image Fin.castSucc) := by
    intro u hu
    refine Fin.lastCases (fun _ ↦ Finset.mem_insert_self _ _) (fun t ht ↦ ?_) u hu
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩)
  have hS_card : S.card ≤ S₀.card + 1 := by
    calc S.card
        ≤ (insert (Fin.last T) (S₀.image Fin.castSucc)).card := Finset.card_le_card hS_sub
      _ ≤ (S₀.image Fin.castSucc).card + 1 := Finset.card_insert_le _ _
      _ = S₀.card + 1 := by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective T)]
  by_cases hsmall : S₀.card ≤ 1
  · exact Or.inl (by omega)
  · right
    have hgt : 1 < S₀.card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨t₁, ht₁, t₂, ht₂, hne⟩
    let dPoint : Fin T → ℝ × ℝ := fun t ↦ ((t.1 : ℝ), (globalDiagWalk J ω t.castSucc : ℝ))
    have hd_col : Collinear ℝ (dPoint '' (↑S₀ : Set (Fin T))) := by
      have himg_sub : diagCoordEquiv '' (dPoint '' (↑S₀ : Set (Fin T))) ⊆
          (realizedPath hJ ω).realVertex '' (↑S : Set (Fin (T + 1))) := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t.castSucc, Finset.mem_coe.mpr (Finset.mem_filter.mp ht).2, ?_⟩
        exact realizedPath_realVertex_eq hJ ω t.castSucc
      exact (collinear_image_affineEquiv_iff diagCoordEquiv _).mp (hcol.subset himg_sub)
    let a : ℤ := globalDiagWalk J ω t₂.castSucc - globalDiagWalk J ω t₁.castSucc
    let b : ℤ := (t₁.1 : ℤ) - (t₂.1 : ℤ)
    let q : ℤ := a * (t₁.1 : ℤ) + b * globalDiagWalk J ω t₁.castSucc
    have ha_le : |a| ≤ 2 * (T : ℤ) := by
      have h1 := abs_globalDiagWalk_le hJ ω t₁.castSucc
      have h2 := abs_globalDiagWalk_le hJ ω t₂.castSucc
      have ht₁_le : (t₁.1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast t₁.2.le
      have ht₂_le : (t₂.1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast t₂.2.le
      rw [abs_le] at h1 h2 ⊢
      simp only [Fin.val_castSucc] at h1 h2
      dsimp only [a]
      omega
    have hb_le : |b| ≤ 2 * (T : ℤ) := by
      have ht₁_le : (t₁.1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast t₁.2.le
      have ht₂_le : (t₂.1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast t₂.2.le
      rw [abs_le]
      dsimp only [b]
      omega
    have hb_ne : b ≠ 0 := by
      intro hb0
      apply hne
      exact Fin.ext (by dsimp only [b] at hb0; omega)
    have hmem₁ : dPoint t₁ ∈ dPoint '' (↑S₀ : Set (Fin T)) := ⟨t₁, ht₁, rfl⟩
    have hmem₂ : dPoint t₂ ∈ dPoint '' (↑S₀ : Set (Fin T)) := ⟨t₂, ht₂, rfl⟩
    rcases (collinear_iff_of_mem hmem₁).mp hd_col with ⟨v, hv⟩
    rcases hv (dPoint t₂) hmem₂ with ⟨r₂, hr₂⟩
    have hdx₂ : (t₂.1 : ℝ) - (t₁.1 : ℝ) = r₂ * v.1 := by
      have hx := congrArg Prod.fst hr₂
      simp only [dPoint, vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx
      linarith
    have hdy₂ :
        (globalDiagWalk J ω t₂.castSucc : ℝ) - (globalDiagWalk J ω t₁.castSucc : ℝ) =
          r₂ * v.2 := by
      have hy := congrArg Prod.snd hr₂
      simp only [dPoint, vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy
      linarith
    have hS₀_sub : S₀ ⊆ Finset.univ.filter fun t : Fin T ↦
        a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc = q := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      rcases hv (dPoint t) ⟨t, ht, rfl⟩ with ⟨r, hr⟩
      have hdx : (t.1 : ℝ) - (t₁.1 : ℝ) = r * v.1 := by
        have hx := congrArg Prod.fst hr
        simp only [dPoint, vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx
        linarith
      have hdy :
          (globalDiagWalk J ω t.castSucc : ℝ) - (globalDiagWalk J ω t₁.castSucc : ℝ) =
            r * v.2 := by
        have hy := congrArg Prod.snd hr
        simp only [dPoint, vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy
        linarith
      have heqR :
          ((a * (t.1 : ℤ) + b * globalDiagWalk J ω t.castSucc : ℤ) : ℝ) = (q : ℝ) := by
        have haR : (a : ℝ) = r₂ * v.2 := by
          dsimp only [a]; push_cast; linarith
        have hbR : (b : ℝ) = -(r₂ * v.1) := by
          dsimp only [b]; push_cast; linarith
        have hqR : (q : ℝ) = (a : ℝ) * (t₁.1 : ℝ) +
            (b : ℝ) * (globalDiagWalk J ω t₁.castSucc : ℝ) := by
          dsimp only [q]; push_cast; rfl
        push_cast
        rw [hqR]
        have hcross :
            (a : ℝ) * ((t.1 : ℝ) - (t₁.1 : ℝ)) +
              (b : ℝ) * ((globalDiagWalk J ω t.castSucc : ℝ) -
                (globalDiagWalk J ω t₁.castSucc : ℝ)) = 0 := by
          rw [haR, hbR, hdx, hdy]; ring
        linarith
      exact Int.cast_injective heqR
    refine ⟨a, b, q, ha_le, hb_le, hb_ne, ?_⟩
    have hS₀_le : S₀.card ≤ levelCount J a b ω q := by
      rw [levelCount_def]
      exact Finset.card_le_card hS₀_sub
    omega

/-- If every bounded nonvertical line `(a, b)` with `|a|, |b| ≤ 2 T`, `b ≠ 0` has all level counts
strictly below `K` (`2 ≤ K`), then `realizedPath hJ ω` avoids `k` collinear points whenever
`K + 1 ≤ k`. -/
theorem avoidsCollinear_realizedPath_of_forall_levelCount_lt {J k : ℕ} (hJ : 1 ≤ J)
    (ω : DyadicSample J) {K : ℝ} (hK2 : 2 ≤ K) (hKk : K + 1 ≤ (k : ℝ))
    (hbound : ∀ a b : ℤ, |a| ≤ 2 * (totalPathLen J : ℤ) → |b| ≤ 2 * (totalPathLen J : ℤ) →
      b ≠ 0 → ∀ q : ℤ, (levelCount J a b ω q : ℝ) < K) :
    (realizedPath hJ ω).AvoidsCollinear k := by
  rw [NorthEastPath.avoidsCollinear_iff_card_lt]
  intro S hcol
  rcases exists_dir_card_le_levelCount_of_collinear hJ ω S hcol with
    hle2 | ⟨a, b, q, ha, hb, hb0, hcard⟩
  · have hlt : (S.card : ℝ) < (k : ℝ) := by
      have hS2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hle2
      linarith
    exact_mod_cast hlt
  · have hlt : (S.card : ℝ) < (k : ℝ) := by
      have hcardR : (S.card : ℝ) ≤ (levelCount J a b ω q : ℝ) + 1 := by exact_mod_cast hcard
      have hlev := hbound a b ha hb hb0 q
      linarith
    exact_mod_cast hlt

/-! ### Binomial lower bound and fixed-direction Markov tail estimate -/

/-- Elementary binomial lower bound `(n / m)^m ≤ n.choose m` for `1 ≤ m ≤ n`. -/
theorem div_pow_le_choose : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
    ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ)
  | 0, _, hm, _ => absurd hm (by omega)
  | 1, n, _, _ => by simp
  | m + 2, 0, _, hmn => absurd hmn (by omega)
  | m + 2, n + 1, _, hmn => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hmn' : m + 1 ≤ n := Nat.le_of_succ_le_succ hmn
    have ih : ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ (n.choose (m + 1) : ℝ) :=
      div_pow_le_choose hm1 hmn'
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hratio : ((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hm2_pos hm1_pos]
      have hle : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn'
      push_cast
      nlinarith
    have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
    have hpow :
        (((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 1) ≤ (n.choose (m + 1) : ℝ) :=
      (pow_le_pow_left₀ hnonneg hratio (m + 1)).trans ih
    have hid :
        (((n + 1) * n.choose (m + 1) : ℕ) : ℝ) =
          (((n + 1).choose (m + 2) * (m + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n (m + 1)
    calc (((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)
        = (((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 1) := by rw [pow_succ']
      _ ≤ (((n + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (n.choose (m + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hpow hnonneg
      _ = (((n + 1) * n.choose (m + 1) : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, div_mul_eq_mul_div]
      _ = ((n + 1).choose (m + 2) : ℝ) := by
          rw [hid, Nat.cast_mul, mul_div_cancel_right₀ _ hm2_pos.ne']

/-- Binomial lower bound with exponential denominator: if `1 ≤ m ≤ K ≤ n`, then
`(K / (e * m))^m ≤ n.choose m`. -/
theorem div_exp_mul_pow_le_choose {m n : ℕ} {K : ℝ} (hm : 1 ≤ m) (hmK : (m : ℝ) ≤ K)
    (hKn : K ≤ (n : ℝ)) :
    (K / (Real.exp 1 * (m : ℝ))) ^ m ≤ (n.choose m : ℝ) := by
  have hmn : m ≤ n := by exact_mod_cast hmK.trans hKn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_nn : 0 ≤ K := le_trans hm_pos.le hmK
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hem_pos : (0 : ℝ) < Real.exp 1 * (m : ℝ) := mul_pos (Real.exp_pos 1) hm_pos
  have hratio : K / (Real.exp 1 * (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff₀ hem_pos hm_pos]
    calc K * (m : ℝ)
        ≤ (n : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hKn hm_pos.le
      _ ≤ (n : ℝ) * (Real.exp 1 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm_pos.le he_ge1) (Nat.cast_nonneg n)
  exact (pow_le_pow_left₀ (div_nonneg hK_nn hem_pos.le) hratio m).trans (div_pow_le_choose hm hmn)

/-- Fixed-direction Markov tail estimate: for `1 ≤ m ≤ J`, `b ≠ 0`, and `m ≤ K`, the probability
that some level has count at least `K` is bounded by
`T * ((e * dyadicMomentConst * m * J^2) / K)^m`. -/
theorem prob_exists_levelCount_ge_le {J m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ J)
    (a b : ℤ) (hb : b ≠ 0) {K : ℝ} (hmK : (m : ℝ) ≤ K) :
    (dyadicMeasure J).real {ω : DyadicSample J | ∃ q : ℤ, K ≤ (levelCount J a b ω q : ℝ)} ≤
      (totalPathLen J : ℝ) *
        ((Real.exp 1 * dyadicMomentConst * (m : ℝ) * (J : ℝ) ^ 2) / K) ^ m := by
  classical
  let E : Set (DyadicSample J) := {ω | ∃ q : ℤ, K ≤ (levelCount J a b ω q : ℝ)}
  let X : DyadicSample J → ℝ := fun ω ↦ ∑' q : ℤ, ((levelCount J a b ω q).choose m : ℝ)
  let c : ℝ := (K / (Real.exp 1 * (m : ℝ))) ^ m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_pos : 0 < K := lt_of_lt_of_le hm_pos hmK
  have hem_pos : (0 : ℝ) < Real.exp 1 * (m : ℝ) := mul_pos (Real.exp_pos 1) hm_pos
  have hc_pos : 0 < c := pow_pos (div_pos hK_pos hem_pos) m
  have hX_nn : ∀ ω : DyadicSample J, 0 ≤ X ω := fun ω ↦
    tsum_nonneg fun _ ↦ Nat.cast_nonneg _
  have hX_ge : ∀ ω ∈ E, c ≤ X ω := by
    rintro ω ⟨q, hq⟩
    exact (div_exp_mul_pow_le_choose hm hmK hq).trans
      ((summable_choose_levelCount hm a b ω).le_tsum q fun _ _ ↦ Nat.cast_nonneg _)
  have hmarkov : c * (dyadicMeasure J).real E ≤ ∫ ω, X ω ∂(dyadicMeasure J) := by
    rw [dyadicMeasure_real_apply J E, integral_dyadicMeasure]
    have hcard_pos : (0 : ℝ) < (Fintype.card (DyadicSample J) : ℝ) :=
      Nat.cast_pos.mpr (card_dyadicSample_pos J)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hcard_pos]
    calc c * ((Finset.univ.filter (· ∈ E)).card : ℝ)
        = ∑ _ω ∈ Finset.univ.filter (· ∈ E), c := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ Finset.univ.filter (· ∈ E), X ω :=
          Finset.sum_le_sum fun ω hω ↦ hX_ge ω (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : DyadicSample J, X ω :=
          Finset.sum_le_univ_sum_of_nonneg hX_nn
  have hmom := expect_tsum_choose_levelCount_le hm hmJ a b hb
  have hle : (dyadicMeasure J).real E ≤
      ((totalPathLen J : ℝ) * (dyadicMomentConst * (J : ℝ) ^ 2) ^ m) / c :=
    (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hmarkov.trans hmom)
  refine hle.trans_eq ?_
  rw [mul_div_assoc, show c = (K / (Real.exp 1 * (m : ℝ))) ^ m from rfl, ← div_pow]
  congr 1
  congr 1
  field_simp [hK_pos.ne', hem_pos.ne']

/-! ### Union bound over nonvertical directions at `m = J` and `K = C₁ J^3` -/

/-- Explicit slope-multiplicity constant `C₁ = 16 * e * dyadicMomentConst`. -/
noncomputable def lowerBoundSlopeConst : ℝ := 16 * Real.exp 1 * dyadicMomentConst

lemma lowerBoundSlopeConst_def :
    lowerBoundSlopeConst = 16 * Real.exp 1 * dyadicMomentConst := by rfl

lemma lowerBoundSlopeConst_pos : 0 < lowerBoundSlopeConst := by
  rw [lowerBoundSlopeConst_def]
  have := dyadicMomentConst_pos
  positivity

lemma two_le_lowerBoundSlopeConst : 2 ≤ lowerBoundSlopeConst := by
  rw [lowerBoundSlopeConst_def, dyadicMomentConst_def]
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ 100 := one_le_pow₀ (by norm_num)
  nlinarith

/-- Explicit full-path collinearity threshold constant `C₃ = C₁ + 1` accounting for the terminal
endpoint `t = T`. -/
noncomputable def lowerBoundMultiplicityConst : ℝ := lowerBoundSlopeConst + 1

lemma lowerBoundMultiplicityConst_def :
    lowerBoundMultiplicityConst = lowerBoundSlopeConst + 1 := by rfl

lemma lowerBoundMultiplicityConst_pos : 0 < lowerBoundMultiplicityConst := by
  rw [lowerBoundMultiplicityConst_def]
  linarith [lowerBoundSlopeConst_pos]

private lemma card_Icc_neg_two_mul_le (T : ℕ) :
    (Finset.Icc (-2 * (T : ℤ)) (2 * (T : ℤ))).card ≤ 4 * T + 1 := by
  rw [← Finset.card_range (4 * T + 1)]
  refine Finset.card_le_card_of_injOn (fun z : ℤ ↦ (z + 2 * (T : ℤ)).toNat) ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_Icc] at hz
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    omega
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hz₁ hz₂
    dsimp only at heq
    omega

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (f a) (⋃ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-- Union bound over all relevant nonvertical directions `(a, b)` with `|a|, |b| ≤ 2 T`, `b ≠ 0`
at `m = J` and `K = C₁ J^3`: the probability of any level having count at least `C₁ J^3` is at
most `25_000_000 / 2^J`. -/
theorem prob_exists_nonvertical_levelCount_ge_le {J : ℕ} (hJ : 1 ≤ J) :
    (dyadicMeasure J).real
      {ω : DyadicSample J | ∃ a b q : ℤ,
        |a| ≤ 2 * (totalPathLen J : ℤ) ∧ |b| ≤ 2 * (totalPathLen J : ℤ) ∧ b ≠ 0 ∧
          lowerBoundSlopeConst * (J : ℝ) ^ 3 ≤ (levelCount J a b ω q : ℝ)} ≤
      (25000000 : ℝ) / (2 : ℝ) ^ J := by
  classical
  let T : ℕ := totalPathLen J
  let box : Finset ℤ := Finset.Icc (-2 * (T : ℤ)) (2 * (T : ℤ))
  let dirs : Finset (ℤ × ℤ) := (box ×ˢ box).filter (fun p ↦ p.2 ≠ 0)
  let K : ℝ := lowerBoundSlopeConst * (J : ℝ) ^ 3
  have hcov :
      {ω : DyadicSample J | ∃ a b q : ℤ,
        |a| ≤ 2 * (T : ℤ) ∧ |b| ≤ 2 * (T : ℤ) ∧ b ≠ 0 ∧
          K ≤ (levelCount J a b ω q : ℝ)} ⊆
      ⋃ p ∈ dirs, {ω : DyadicSample J | ∃ q : ℤ, K ≤ (levelCount J p.1 p.2 ω q : ℝ)} := by
    rintro ω ⟨a, b, q, ha, hb, hb0, hq⟩
    refine Set.mem_biUnion (x := (a, b)) ?_ ⟨q, hq⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp ha),
        Finset.mem_Icc.mpr (abs_le.mp hb)⟩, hb0⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ_le_K : (J : ℝ) ≤ K := by
    have hC2 := two_le_lowerBoundSlopeConst
    have hJ3 : (J : ℝ) ≤ (J : ℝ) ^ 3 := by nlinarith [sq_nonneg (J : ℝ)]
    dsimp only [K]
    nlinarith
  have hratio :
      (Real.exp 1 * dyadicMomentConst * (J : ℝ) * (J : ℝ) ^ 2) / K = 1 / 16 := by
    have hC_ne : dyadicMomentConst ≠ 0 := dyadicMomentConst_pos.ne'
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    dsimp only [K]
    rw [lowerBoundSlopeConst_def]
    field_simp [hJ_pos.ne', hC_ne, he_ne]
  have hdirs_card : (dirs.card : ℝ) ≤ 25 * (T : ℝ) ^ 2 := by
    have hT1 : 1 ≤ T := totalPathLen_pos J
    have hbox : box.card ≤ 5 * T := by
      have h1 : box.card ≤ 4 * T + 1 := card_Icc_neg_two_mul_le T
      omega
    have hcardN : dirs.card ≤ 25 * T ^ 2 := by
      calc dirs.card
          ≤ (box ×ˢ box).card := Finset.card_filter_le _ _
        _ = box.card * box.card := Finset.card_product box box
        _ ≤ (5 * T) * (5 * T) := Nat.mul_le_mul hbox hbox
        _ = 25 * T ^ 2 := by ring
    exact_mod_cast hcardN
  have hT_eq : (T : ℝ) = (2 : ℝ) ^ J * 100 := by
    dsimp only [T]
    rw [totalPathLen_apply, coarseBlockCount_apply, coarseBlockLen_def]
    push_cast
    rfl
  calc (dyadicMeasure J).real
        {ω : DyadicSample J | ∃ a b q : ℤ,
          |a| ≤ 2 * (T : ℤ) ∧ |b| ≤ 2 * (T : ℤ) ∧ b ≠ 0 ∧
            K ≤ (levelCount J a b ω q : ℝ)}
      ≤ (dyadicMeasure J).real
          (⋃ p ∈ dirs, {ω : DyadicSample J | ∃ q : ℤ, K ≤ (levelCount J p.1 p.2 ω q : ℝ)}) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ p ∈ dirs,
          (dyadicMeasure J).real {ω : DyadicSample J | ∃ q : ℤ,
            K ≤ (levelCount J p.1 p.2 ω q : ℝ)} :=
        measureReal_biUnion_finset_le (dyadicMeasure J) dirs _
    _ ≤ ∑ _p ∈ dirs, (T : ℝ) * (1 / 16 : ℝ) ^ J := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hb0 : p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
        have htail := prob_exists_levelCount_ge_le hJ le_rfl p.1 p.2 hb0 hJ_le_K
        simpa only [hratio] using htail
    _ = (dirs.card : ℝ) * ((T : ℝ) * (1 / 16 : ℝ) ^ J) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (25 * (T : ℝ) ^ 2) * ((T : ℝ) * (1 / 16 : ℝ) ^ J) :=
        mul_le_mul_of_nonneg_right hdirs_card (by positivity)
    _ = (25000000 : ℝ) / (2 : ℝ) ^ J := by
        rw [hT_eq]
        have hpow_id : ((2 : ℝ) ^ J) ^ 3 * (1 / 16 : ℝ) ^ J = 1 / (2 : ℝ) ^ J := by
          have h8 : ((2 : ℝ) ^ J) ^ 3 = (8 : ℝ) ^ J := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h8, ← mul_pow]
          have hhalf : (8 : ℝ) * (1 / 16 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          rw [hhalf, inv_pow, one_div]
        calc 25 * ((2 : ℝ) ^ J * 100) ^ 2 * ((2 : ℝ) ^ J * 100 * (1 / 16 : ℝ) ^ J)
            = 25000000 * (((2 : ℝ) ^ J) ^ 3 * (1 / 16 : ℝ) ^ J) := by ring
          _ = 25000000 * (1 / (2 : ℝ) ^ J) := by rw [hpow_id]
          _ = (25000000 : ℝ) / (2 : ℝ) ^ J := by ring

/-- Existence of a good dyadic realization for all `J ≥ 25`: there exists `ω : DyadicSample J`
whose realized north-east path of length `T = 2^J * 100` avoids `k` collinear points for every
`k ≥ lowerBoundMultiplicityConst * J^3`. -/
theorem exists_dyadicSample_avoidsCollinear {J : ℕ} (hJ : 25 ≤ J) :
    ∃ ω : DyadicSample J, ∀ k : ℕ,
      lowerBoundMultiplicityConst * (J : ℝ) ^ 3 ≤ (k : ℝ) →
        (realizedPath (by omega : 1 ≤ J) ω).AvoidsCollinear k := by
  let hJ1 : 1 ≤ J := by omega
  let Bad : Set (DyadicSample J) :=
    {ω : DyadicSample J | ∃ a b q : ℤ,
      |a| ≤ 2 * (totalPathLen J : ℤ) ∧ |b| ≤ 2 * (totalPathLen J : ℤ) ∧ b ≠ 0 ∧
        lowerBoundSlopeConst * (J : ℝ) ^ 3 ≤ (levelCount J a b ω q : ℝ)}
  have hprob_lt : (dyadicMeasure J).real Bad < 1 := by
    have hpow : ((2 : ℝ) ^ (25 : ℕ)) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJ
    calc (dyadicMeasure J).real Bad
        ≤ (25000000 : ℝ) / (2 : ℝ) ^ J := prob_exists_nonvertical_levelCount_ge_le hJ1
      _ ≤ (25000000 : ℝ) / (2 : ℝ) ^ (25 : ℕ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ < 1 := by norm_num
  have hex : ∃ ω : DyadicSample J, ω ∉ Bad := by
    by_contra hall
    push Not at hall
    have huniv : Bad = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, probReal_univ] at hprob_lt
    exact lt_irrefl 1 hprob_lt
  rcases hex with ⟨ω, hω⟩
  refine ⟨ω, fun k hk ↦ ?_⟩
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hJ3_ge1 : (1 : ℝ) ≤ (J : ℝ) ^ 3 := one_le_pow₀ hJ_ge1
  have hK2 : 2 ≤ lowerBoundSlopeConst * (J : ℝ) ^ 3 := by
    nlinarith [two_le_lowerBoundSlopeConst]
  have hKk : lowerBoundSlopeConst * (J : ℝ) ^ 3 + 1 ≤ (k : ℝ) := by
    rw [lowerBoundMultiplicityConst_def] at hk
    nlinarith
  refine avoidsCollinear_realizedPath_of_forall_levelCount_lt hJ1 ω hK2 hKk ?_
  intro a b ha hb hb0 q
  by_contra hge
  push Not at hge
  exact hω ⟨a, b, q, ha, hb, hb0, hge⟩

/-- For every `J ≥ 25`, some realized dyadic path avoids
`⌈lowerBoundMultiplicityConst * J^3⌉` collinear vertices. -/
theorem exists_realizedPath_avoidsCollinear_ceil {J : ℕ} (hJ : 25 ≤ J) :
    ∃ ω : DyadicSample J,
      (realizedPath (by omega : 1 ≤ J) ω).AvoidsCollinear
        (Nat.ceil (lowerBoundMultiplicityConst * (J : ℝ) ^ 3)) := by
  rcases exists_dyadicSample_avoidsCollinear hJ with ⟨ω, hω⟩
  exact ⟨ω, hω _ (Nat.le_ceil _)⟩

/-- For every `J ≥ 25` and `k ≥ lowerBoundMultiplicityConst * J^3`, the extremal move count
satisfies `totalPathLen J ≤ maxNoCollinearMoves k`. -/
theorem totalPathLen_le_maxNoCollinearMoves {J k : ℕ} (hJ : 25 ≤ J)
    (hk : lowerBoundMultiplicityConst * (J : ℝ) ^ 3 ≤ (k : ℝ)) :
    totalPathLen J ≤ maxNoCollinearMoves k := by
  rcases exists_dyadicSample_avoidsCollinear hJ with ⟨ω, hω⟩
  have hk2 : 2 ≤ k := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
    have hJ3 : (1 : ℝ) ≤ (J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have hC2 : 2 ≤ lowerBoundMultiplicityConst := by
      rw [lowerBoundMultiplicityConst_def]; linarith [two_le_lowerBoundSlopeConst]
    exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) by nlinarith)
  exact (isGreatest_maxNoCollinearMoves hk2).2
    (mem_validMoveCounts_iff.mpr ⟨realizedPath (by omega : 1 ≤ J) ω, hω k hk⟩)

/-! ### Main lower bound and positivity -/

/-- For every `k ≥ 3`, the extremal move count satisfies `0 < A(k)`. -/
theorem pos_maxNoCollinearMoves {k : ℕ} (hk : 3 ≤ k) : 0 < maxNoCollinearMoves k :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_maxNoCollinearMoves hk)

/-- Weighted dyadic slope-field lower bound: there is an absolute
constant `c > 0` such that for all sufficiently large `k`, `c * k ^ (1 / 3) ≤ log A(k)`. -/
theorem exists_pos_eventually_le_log_maxNoCollinearMoves :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        c * (k : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.log (maxNoCollinearMoves k : ℝ) := by
  let C₃ : ℝ := lowerBoundMultiplicityConst
  have hC₃_pos : 0 < C₃ := lowerBoundMultiplicityConst_pos
  have h2C₃_pos : 0 < 2 * C₃ := by positivity
  let c : ℝ := Real.log 2 / (2 * (2 * C₃) ^ ((1 : ℝ) / 3))
  have hc_pos : 0 < c := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hden : 0 < 2 * (2 * C₃) ^ ((1 : ℝ) / 3) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos h2C₃_pos _)
    exact div_pos hlog2 hden
  refine ⟨c, hc_pos, Filter.eventually_atTop.mpr ⟨Nat.ceil (2 * C₃ * (26 : ℝ) ^ 3) + 3, ?_⟩⟩
  intro k hk
  let x : ℝ := ((k : ℝ) / (2 * C₃)) ^ ((1 : ℝ) / 3)
  let J : ℕ := Nat.floor x
  have hk_ge : 2 * C₃ * (26 : ℝ) ^ 3 ≤ (k : ℝ) := by
    have hceil : 2 * C₃ * (26 : ℝ) ^ 3 ≤ (Nat.ceil (2 * C₃ * (26 : ℝ) ^ 3) : ℝ) := Nat.le_ceil _
    have hkR : ((Nat.ceil (2 * C₃ * (26 : ℝ) ^ 3) + 3 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    push_cast at hkR
    linarith
  have hx_ge26 : (26 : ℝ) ≤ x := by
    have hdiv : (26 : ℝ) ^ 3 ≤ (k : ℝ) / (2 * C₃) :=
      (le_div_iff₀ h2C₃_pos).mpr (by linarith)
    have h26_eq : (26 : ℝ) = ((26 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 26)]
      norm_num
    rw [h26_eq]
    exact Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
  have hJ26 : 26 ≤ J := Nat.le_floor hx_ge26
  have hJ25 : 25 ≤ J := by omega
  have hJ_le_x : (J : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_half_le_J : x / 2 ≤ (J : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    dsimp only [J]
    linarith
  have hx_cube : x ^ 3 = (k : ℝ) / (2 * C₃) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg k) h2C₃_pos.le)]
    norm_num
  have hC₃J3_le : C₃ * (J : ℝ) ^ 3 ≤ (k : ℝ) := by
    have hJ3_le : (J : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ_le_x 3
    calc C₃ * (J : ℝ) ^ 3
        ≤ C₃ * x ^ 3 := mul_le_mul_of_nonneg_left hJ3_le hC₃_pos.le
      _ = C₃ * ((k : ℝ) / (2 * C₃)) := by rw [hx_cube]
      _ = (k : ℝ) / 2 := by field_simp [hC₃_pos.ne']
      _ ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hT_le : totalPathLen J ≤ maxNoCollinearMoves k :=
    totalPathLen_le_maxNoCollinearMoves hJ25 hC₃J3_le
  have hpow_le : (2 : ℝ) ^ J ≤ (maxNoCollinearMoves k : ℝ) := by
    have h1 : 2 ^ J ≤ totalPathLen J := by
      rw [totalPathLen_apply, coarseBlockCount_apply, coarseBlockLen_def]
      omega
    exact_mod_cast h1.trans hT_le
  have hlog_ge : (J : ℝ) * Real.log 2 ≤ Real.log (maxNoCollinearMoves k : ℝ) := by
    calc (J : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ J) := (Real.log_pow 2 J).symm
      _ ≤ Real.log (maxNoCollinearMoves k : ℝ) := Real.log_le_log (by positivity) hpow_le
  have hx_rpow : x = (k : ℝ) ^ ((1 : ℝ) / 3) / (2 * C₃) ^ ((1 : ℝ) / 3) :=
    Real.div_rpow (Nat.cast_nonneg k) h2C₃_pos.le _
  have hmul_eq : c * (k : ℝ) ^ ((1 : ℝ) / 3) = (x / 2) * Real.log 2 := by
    dsimp only [c]
    rw [hx_rpow]
    ring
  rw [hmul_eq]
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact (mul_le_mul_of_nonneg_right hx_half_le_J hlog2_nn).trans hlog_ge

end Papers.arxiv_2607_02832
