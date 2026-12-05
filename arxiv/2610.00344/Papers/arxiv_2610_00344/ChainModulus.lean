module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Canel, "A Metric Extension Theorem",
   arXiv:2610.00344, https://arxiv.org/abs/2610.00344. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00344.ChainReduction

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Concave Chain-Moduli for Closed Equivalence Relations on Compact Metrizable Spaces

This module constructs a continuous, nondecreasing, subadditive modulus `φ : ℝ → ℝ` on
`[0, ∞)` (vanishing only at `0`) that controls finite chains of `R`-pairs bridged by
non-`R` gaps in a compact metrizable space `X` equipped with a closed equivalence relation
`R ⊆ X × X`, a continuous family of fiberwise metrics `d : R → ℝ`, a continuous extension
`dHat : C(X × X, ℝ)` of `d`, and a compatible metric `r₀` on `X / R`.

## Main declarations

- `Papers.arxiv_2610_00344.exists_chain_modulus`: existence of a continuous, nondecreasing,
  subadditive modulus `φ : ℝ → ℝ` (`φ 0 = 0`, `0 < φ t` for `0 < t`) dominating `chainExcess`
  by `∑ j, φ (r₀ [v_j] [u_{j+1}])` for every chain.

## Source correspondence

- Preprint: `main.tex` (`arXiv:2610.00344`).
- Concave modulus infrastructure supporting the repaired proof of `\label{thm:maintheorem}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology PaperLib

namespace Papers.arxiv_2610_00344

section ChainModulus

private noncomputable def modulusAtom (B c t : ℝ) : ℝ :=
  B * min 1 (max t 0 / c)

private lemma modulusAtom_zero (B c : ℝ) : modulusAtom B c 0 = 0 := by
  simp [modulusAtom]

private lemma modulusAtom_nonneg {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (t : ℝ) :
    0 ≤ modulusAtom B c t := by
  refine mul_nonneg hB (le_min zero_le_one (div_nonneg (le_max_right t 0) hc.le))

private lemma modulusAtom_le {B c : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    modulusAtom B c t ≤ B := by
  calc
    B * min 1 (max t 0 / c) ≤ B * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hB
    _ = B := mul_one B

private lemma modulusAtom_eq_of_lt {B c t : ℝ} (hc : 0 < c) (hct : c < t) :
    modulusAtom B c t = B := by
  have ht0 : 0 < t := hc.trans hct
  have hmax : max t 0 = t := max_eq_left ht0.le
  have hdiv : 1 ≤ t / c := (one_le_div hc).mpr hct.le
  simp [modulusAtom, hmax, min_eq_left hdiv]

private lemma modulusAtom_monotone {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    Monotone (modulusAtom B c) := by
  intro x y hxy
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hB
  exact div_le_div_of_nonneg_right (max_le_max hxy le_rfl) hc.le

private lemma modulusAtom_subadditive {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (x y : ℝ) :
    modulusAtom B c (x + y) ≤ modulusAtom B c x + modulusAtom B c y := by
  rw [modulusAtom, modulusAtom, modulusAtom, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hB
  by_cases hx : 1 ≤ max x 0 / c
  · have hy : 0 ≤ min 1 (max y 0 / c) :=
      le_min zero_le_one (div_nonneg (le_max_right y 0) hc.le)
    rw [min_eq_left hx]
    linarith [min_le_left 1 (max (x + y) 0 / c)]
  · by_cases hy : 1 ≤ max y 0 / c
    · have hx0 : 0 ≤ min 1 (max x 0 / c) :=
        le_min zero_le_one (div_nonneg (le_max_right x 0) hc.le)
      rw [min_eq_left hy]
      linarith [min_le_left 1 (max (x + y) 0 / c)]
    · have hx' : max x 0 / c < 1 := lt_of_not_ge hx
      have hy' : max y 0 / c < 1 := lt_of_not_ge hy
      rw [min_eq_right hx'.le, min_eq_right hy'.le]
      refine (min_le_right _ _).trans ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hc.le
      exact max_le (add_le_add (le_max_left x 0) (le_max_left y 0))
        (add_nonneg (le_max_right x 0) (le_max_right y 0))

private lemma modulusAtom_continuous (B c : ℝ) : Continuous (modulusAtom B c) := by
  unfold modulusAtom
  fun_prop

private noncomputable def levelCoeff (B : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then B else B / (k : ℝ)

private lemma levelCoeff_nonneg {B : ℝ} (hB : 0 ≤ B) (k : ℕ) : 0 ≤ levelCoeff B k := by
  by_cases hk : k = 0
  · simp [levelCoeff, hk, hB]
  · simp only [levelCoeff, hk, ↓reduceIte]
    positivity

private lemma levelCoeff_le {B : ℝ} (hB : 0 ≤ B) (k : ℕ) : levelCoeff B k ≤ B := by
  by_cases hk : k = 0
  · simp [levelCoeff, hk]
  · simp only [levelCoeff, hk, ↓reduceIte]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    exact div_le_self hB hk1

private noncomputable def levelModulus (B : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ⨆ k : ℕ, modulusAtom (levelCoeff B k) (c k) t

private lemma levelModulus_bddAbove {B : ℝ} (hB : 0 ≤ B) (c : ℕ → ℝ) (t : ℝ) :
    BddAbove (Set.range fun k : ℕ ↦ modulusAtom (levelCoeff B k) (c k) t) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (modulusAtom_le (levelCoeff_nonneg hB k) t).trans (levelCoeff_le hB k)

private lemma levelModulus_zero (B : ℝ) (c : ℕ → ℝ) : levelModulus B c 0 = 0 := by
  simp [levelModulus, modulusAtom_zero]

private lemma levelModulus_nonneg {B : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (t : ℝ) :
    0 ≤ levelModulus B c t :=
  (modulusAtom_nonneg (levelCoeff_nonneg hB 0) (hc 0) t).trans
    (le_ciSup (levelModulus_bddAbove hB c t) 0)

private lemma levelModulus_le {B : ℝ} (hB : 0 ≤ B) (c : ℕ → ℝ) (t : ℝ) :
    levelModulus B c t ≤ B :=
  ciSup_le fun k ↦ (modulusAtom_le (levelCoeff_nonneg hB k) t).trans (levelCoeff_le hB k)

private lemma levelModulus_monotone {B : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) :
    Monotone (levelModulus B c) := by
  intro x y hxy
  refine ciSup_mono (levelModulus_bddAbove hB c y) fun k ↦ ?_
  exact modulusAtom_monotone (levelCoeff_nonneg hB k) (hc k) hxy

private lemma levelModulus_subadditive {B : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (x y : ℝ) :
    levelModulus B c (x + y) ≤ levelModulus B c x + levelModulus B c y := by
  refine ciSup_le fun k ↦ ?_
  calc
    modulusAtom (levelCoeff B k) (c k) (x + y)
      ≤ modulusAtom (levelCoeff B k) (c k) x + modulusAtom (levelCoeff B k) (c k) y :=
        modulusAtom_subadditive (levelCoeff_nonneg hB k) (hc k) x y
    _ ≤ levelModulus B c x + levelModulus B c y :=
        add_le_add (le_ciSup (levelModulus_bddAbove hB c x) k)
          (le_ciSup (levelModulus_bddAbove hB c y) k)

private lemma levelModulus_continuous {B : ℝ} (hB : 0 ≤ B) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) :
    Continuous (levelModulus B c) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hzero : levelModulus 0 c = fun _ ↦ 0 := by
      ext t
      exact le_antisymm (levelModulus_le le_rfl c t) (levelModulus_nonneg le_rfl hc t)
    rw [hzero]
    exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have htend : Tendsto (fun K : ℕ ↦ B / ((K : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨K, hK⟩ := (htend.eventually (Iio_mem_nhds hε3)).exists
    let F : ℕ → ℝ → ℝ := Nat.rec (fun t ↦ modulusAtom (levelCoeff B 0) (c 0) t)
      fun k prev t ↦ max (prev t) (modulusAtom (levelCoeff B (k + 1)) (c (k + 1)) t)
    have hF_cont : ∀ n : ℕ, Continuous (F n) := by
      intro n
      induction n with
      | zero => exact modulusAtom_continuous (levelCoeff B 0) (c 0)
      | succ n ih => exact ih.max (modulusAtom_continuous (levelCoeff B (n + 1)) (c (n + 1)))
    have hF_le : ∀ n : ℕ, ∀ t : ℝ, F n t ≤ levelModulus B c t := by
      intro n t
      induction n with
      | zero => exact le_ciSup (levelModulus_bddAbove hB c t) 0
      | succ n ih => exact max_le ih (le_ciSup (levelModulus_bddAbove hB c t) (n + 1))
    have hF_nonneg : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ F n t := by
      intro n t
      induction n with
      | zero => exact modulusAtom_nonneg (levelCoeff_nonneg hB 0) (hc 0) t
      | succ n ih => exact le_max_of_le_left ih
    have hle_F_prefix : ∀ n k : ℕ, k ≤ n → ∀ t : ℝ,
        modulusAtom (levelCoeff B k) (c k) t ≤ F n t := by
      intro n
      induction n with
      | zero =>
        intro k hk t
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        exact le_rfl
      | succ n ih =>
        intro k hk t
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact le_max_right _ _
        · exact (ih k (Nat.lt_succ_iff.mp hlt) t).trans (le_max_left _ _)
    have hle_F : ∀ t : ℝ, levelModulus B c t ≤ F K t + ε / 3 := fun t ↦ by
      refine ciSup_le fun k ↦ ?_
      by_cases hk : k ≤ K
      · exact (hle_F_prefix K k hk t).trans (le_add_of_nonneg_right hε3.le)
      · have hk1 : K + 1 ≤ k := by omega
        have hk0 : k ≠ 0 := by omega
        have hk_cast : ((K : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hatom : modulusAtom (levelCoeff B k) (c k) t ≤ ε / 3 := by
          calc
            modulusAtom (levelCoeff B k) (c k) t
              ≤ levelCoeff B k := modulusAtom_le (levelCoeff_nonneg hB k) t
            _ = B / (k : ℝ) := by simp [levelCoeff, hk0]
            _ ≤ B / ((K : ℝ) + 1) := div_le_div_of_nonneg_left hBpos.le (by positivity) hk_cast
            _ ≤ ε / 3 := hK.le
        linarith [hF_nonneg K t]
    obtain ⟨δ, hδ, hF_ball⟩ :=
      Metric.continuousAt_iff.mp (hF_cont K).continuousAt (ε / 3) hε3
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    simp_rw [Real.dist_eq] at hF_ball ⊢
    have hFt : |F K t - F K t₀| < ε / 3 := hF_ball ht
    have h1 : levelModulus B c t - levelModulus B c t₀ < ε := by
      linarith [hle_F t, hF_le K t₀, (abs_lt.mp hFt).2]
    have h2 : -(levelModulus B c t - levelModulus B c t₀) < ε := by
      linarith [hF_le K t, hle_F t₀, (abs_lt.mp hFt).1]
    exact abs_lt.mpr ⟨by linarith, h1⟩

private lemma sum_levelModulus_ge_of_not_sorted_le {B : ℝ} (hB : 0 ≤ B)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {k : ℕ} (g : Fin k → ℝ)
    (hnot : ¬ ∃ σ : Fin k ≃ Fin k, ∀ j : Fin k, g (σ j) ≤ c (j.1 + 1)) :
    B ≤ ∑ j : Fin k, levelModulus B c (g j) := by
  let σ : Equiv.Perm (Fin k) := Tuple.sortDesc g
  have hσ_anti : Antitone (g ∘ σ) := Tuple.antitone_sortDesc g
  have hex : ∃ p : Fin k, c (p.1 + 1) < g (σ p) := by
    by_contra! hle
    exact hnot ⟨σ, hle⟩
  obtain ⟨p, hp⟩ := hex
  let m : ℕ := p.1 + 1
  have hm0 : m ≠ 0 := Nat.succ_ne_zero p.1
  let ι : Fin m ↪ Fin k :=
    ⟨fun q ↦ ⟨q.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S : Finset (Fin k) := Finset.univ.map ι
  have hScard : S.card = m := by simp [S]
  have hterm : ∀ q ∈ S, B / (m : ℝ) ≤ levelModulus B c (g (σ q)) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨q', -, rfl⟩ := hq
    have hqp : (ι q') ≤ p := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp q'.isLt)
    have hg : c m < g (σ (ι q')) := hp.trans_le (hσ_anti hqp)
    have hatom : modulusAtom (levelCoeff B m) (c m) (g (σ (ι q'))) = B / (m : ℝ) := by
      rw [modulusAtom_eq_of_lt (hc m) hg]
      simp [levelCoeff, hm0]
    rw [← hatom]
    exact le_ciSup (levelModulus_bddAbove hB c (g (σ (ι q')))) m
  calc
    B = (m : ℝ) * (B / (m : ℝ)) := (mul_div_cancel₀ B (Nat.cast_ne_zero.mpr hm0)).symm
    _ = (S.card : ℝ) * (B / (m : ℝ)) := by rw [hScard]
    _ = ∑ _ ∈ S, B / (m : ℝ) := by simp
    _ ≤ ∑ q ∈ S, levelModulus B c (g (σ q)) := Finset.sum_le_sum hterm
    _ ≤ ∑ q : Fin k, levelModulus B c (g (σ q)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun q _ _ ↦ levelModulus_nonneg hB hc _
    _ = ∑ j : Fin k, levelModulus B c (g j) := Equiv.sum_comp σ fun j ↦ levelModulus B c (g j)

/-- For any compact metrizable space `X` equipped with a closed equivalence relation `R ⊆ X × X`,
a continuous family of fiberwise metrics `d : R → ℝ`, a continuous extension `dHat : C(X × X, ℝ)`
of `d`, and a compatible metric `r₀` on `X / R`, there exists a continuous, monotone, subadditive
modulus `φ : ℝ → ℝ` vanishing at `0` and strictly positive on `(0, ∞)` such that for every finite
chain of `R`-pairs `(u i, v i)` (`i : Fin (k + 1)`) with `(u 0, v (Fin.last k)) ∈ R`, the net
chain excess is bounded above by `∑ j : Fin k, φ (chainGap r₀ u v j)`. -/
theorem exists_chain_modulus {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {R : Set (X × X)} (hRc : IsClosed R)
    (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (hdHat : ∀ (x y : X) (hxy : (x, y) ∈ R), dHat (x, y) = d ⟨(x, y), hxy⟩)
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe))) :
    ∃ φ : ℝ → ℝ,
      Continuous φ ∧
      φ 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ φ t) ∧
      (∀ t : ℝ, 0 < t → 0 < φ t) ∧
      Monotone φ ∧
      (∀ x y : ℝ, φ (x + y) ≤ φ x + φ y) ∧
      ∀ (k : ℕ) (u v : Fin (k + 1) → X) (hR : ∀ i : Fin (k + 1), (u i, v i) ∈ R)
        (hEnd : (u 0, v (Fin.last k)) ∈ R),
        chainExcess d dHat hR hEnd ≤ ∑ j : Fin k, φ (chainGap r₀ u v j) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have _ : CompactSpace R := isCompact_iff_compactSpace.mp hRc.isCompact
    have hRne : (univ : Set R).Nonempty := ⟨⟨(x₀, x₀), hRe.refl x₀⟩, mem_univ _⟩
    obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn hRne hd.continuous.continuousOn
    let M : ℝ := max (d p₀) 0 + 1
    have hMpos : 0 < M := by positivity
    have hd_le_M : ∀ p : R, d p ≤ M := fun p ↦ by
      have h1 : d p ≤ d p₀ := hp₀ (mem_univ p)
      linarith [le_max_left (d p₀) 0]
    let η : ℕ → ℝ := fun n ↦ M / (2 : ℝ) ^ (n + 1)
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by positivity
    have hc_exists : ∀ n : ℕ,
        ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
          ∀ (k : ℕ) (u v : Fin (k + 1) → X) (hR : ∀ i : Fin (k + 1), (u i, v i) ∈ R)
            (hEnd : (u 0, v (Fin.last k)) ∈ R),
            η n ≤ chainExcess d dHat hR hEnd →
            ¬ ∃ σ : Fin k ≃ Fin k, ∀ j : Fin k, chainGap r₀ u v (σ j) ≤ c (j.1 + 1) :=
      fun n ↦ exists_dominating_seq_for_eta hRc hRe hd dHat hdHat r₀ (hη_pos n)
    choose c hc_pos hc_spec using hc_exists
    let ψ : ℕ → ℝ → ℝ := fun n t ↦ levelModulus (2 * η n) (c n) t
    have hψ_cont : ∀ n : ℕ, Continuous (ψ n) := fun n ↦
      levelModulus_continuous (by positivity) (hc_pos n)
    have hψ_zero : ∀ n : ℕ, ψ n 0 = 0 := fun n ↦
      levelModulus_zero (2 * η n) (c n)
    have hψ_nonneg : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ ψ n t := fun n t ↦
      levelModulus_nonneg (by positivity) (hc_pos n) t
    have hψ_le : ∀ n : ℕ, ∀ t : ℝ, ψ n t ≤ M * (1 / 2 : ℝ) ^ n := fun n t ↦ by
      have h1 : ψ n t ≤ 2 * η n := levelModulus_le (by positivity) (c n) t
      have h2 : 2 * η n = M * (1 / 2 : ℝ) ^ n := by
        dsimp only [η]
        rw [pow_succ']
        field_simp
        rw [← mul_pow]
        norm_num
      linarith
    have hψ_mono : ∀ n : ℕ, Monotone (ψ n) := fun n ↦
      levelModulus_monotone (by positivity) (hc_pos n)
    have hψ_sub : ∀ n : ℕ, ∀ x y : ℝ, ψ n (x + y) ≤ ψ n x + ψ n y := fun n x y ↦
      levelModulus_subadditive (by positivity) (hc_pos n) x y
    have hMaj_sum : Summable (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M
    have hψ_sum : ∀ t : ℝ, Summable (fun n : ℕ ↦ ψ n t) := fun t ↦
      Summable.of_nonneg_of_le (fun n ↦ hψ_nonneg n t) (fun n ↦ hψ_le n t) hMaj_sum
    let φ : ℝ → ℝ := fun t ↦ max t 0 + ∑' n : ℕ, ψ n t
    have hφ_cont : Continuous φ := by
      refine (continuous_id.max continuous_const).add
        (continuous_tsum hψ_cont hMaj_sum fun n t ↦ ?_)
      rw [Real.norm_of_nonneg (hψ_nonneg n t)]
      exact hψ_le n t
    have hφ_zero : φ 0 = 0 := by
      simp [φ, hψ_zero]
    have hφ_nonneg : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
      add_nonneg (le_max_right t 0) (tsum_nonneg fun n ↦ hψ_nonneg n t)
    have hφ_pos : ∀ t : ℝ, 0 < t → 0 < φ t := fun t ht ↦ by
      have htsum : 0 ≤ ∑' n : ℕ, ψ n t := tsum_nonneg fun n ↦ hψ_nonneg n t
      have hmax : max t 0 = t := max_eq_left ht.le
      dsimp only [φ]
      linarith
    have hφ_mono : Monotone φ := fun x y hxy ↦
      add_le_add (max_le_max hxy le_rfl)
        ((hψ_sum x).tsum_le_tsum (fun n ↦ hψ_mono n hxy) (hψ_sum y))
    have hφ_sub : ∀ x y : ℝ, φ (x + y) ≤ φ x + φ y := fun x y ↦ by
      have hmax : max (x + y) 0 ≤ max x 0 + max y 0 :=
        max_le (add_le_add (le_max_left x 0) (le_max_left y 0))
          (add_nonneg (le_max_right x 0) (le_max_right y 0))
      have htsum : (∑' n : ℕ, ψ n (x + y)) ≤ (∑' n : ℕ, ψ n x) + ∑' n : ℕ, ψ n y := by
        calc
          (∑' n : ℕ, ψ n (x + y))
            ≤ ∑' n : ℕ, (ψ n x + ψ n y) :=
              (hψ_sum (x + y)).tsum_le_tsum (fun n ↦ hψ_sub n x y) ((hψ_sum x).add (hψ_sum y))
          _ = (∑' n : ℕ, ψ n x) + ∑' n : ℕ, ψ n y := (hψ_sum x).tsum_add (hψ_sum y)
      dsimp only [φ]
      linarith
    refine ⟨φ, hφ_cont, hφ_zero, hφ_nonneg, hφ_pos, hφ_mono, hφ_sub, fun k u v hR hEnd ↦ ?_⟩
    by_cases hex0 : chainExcess d dHat hR hEnd ≤ 0
    · exact hex0.trans (Finset.sum_nonneg fun j _ ↦ hφ_nonneg _)
    · have hex_pos : 0 < chainExcess d dHat hR hEnd := lt_of_not_ge hex0
      have hex_le_M : chainExcess d dHat hR hEnd ≤ M := by
        have h1 : 0 ≤ ∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩ :=
          Finset.sum_nonneg fun i _ ↦ hd.dist_nonneg (hR i)
        have h2 : 0 ≤ ∑ j : Fin k, max (dHat (v j.castSucc, u j.succ)) 0 :=
          Finset.sum_nonneg fun j _ ↦ le_max_right _ 0
        have h3 : d ⟨(u 0, v (Fin.last k)), hEnd⟩ ≤ M := hd_le_M ⟨(u 0, v (Fin.last k)), hEnd⟩
        rw [chainExcess_def]
        linarith
      have htend_η : Tendsto η atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
      have hex_n : ∃ n : ℕ, η n ≤ chainExcess d dHat hR hEnd := by
        obtain ⟨n, hn⟩ := (htend_η.eventually (Iio_mem_nhds hex_pos)).exists
        exact ⟨n, hn.le⟩
      classical
      let n₀ : ℕ := Nat.find hex_n
      have hn₀_spec : η n₀ ≤ chainExcess d dHat hR hEnd := Nat.find_spec hex_n
      have hex_le_2η : chainExcess d dHat hR hEnd ≤ 2 * η n₀ := by
        rcases hn₀ : n₀ with _ | m
        · have h2η : 2 * η 0 = M := by
            dsimp only [η]
            simp only [zero_add, pow_one]
            ring
          rw [h2η]
          exact hex_le_M
        · have hm_lt : m < n₀ := hn₀ ▸ Nat.lt_succ_self m
          have hnot : ¬ η m ≤ chainExcess d dHat hR hEnd := Nat.find_min hex_n hm_lt
          have hlt : chainExcess d dHat hR hEnd < η m := lt_of_not_ge hnot
          have h2η : 2 * η (m + 1) = η m := by
            dsimp only [η]
            rw [pow_succ']
            ring
          rw [h2η]
          exact hlt.le
      have hnot_dom : ¬ ∃ σ : Fin k ≃ Fin k,
          ∀ j : Fin k, chainGap r₀ u v (σ j) ≤ c n₀ (j.1 + 1) :=
        hc_spec n₀ k u v hR hEnd hn₀_spec
      have hsum_ψ : 2 * η n₀ ≤ ∑ j : Fin k, ψ n₀ (chainGap r₀ u v j) :=
        sum_levelModulus_ge_of_not_sorted_le (by positivity) (hc_pos n₀)
          (chainGap r₀ u v) hnot_dom
      have hsum_φ : (∑ j : Fin k, ψ n₀ (chainGap r₀ u v j)) ≤
          ∑ j : Fin k, φ (chainGap r₀ u v j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle_tsum : ψ n₀ (chainGap r₀ u v j) ≤ ∑' n : ℕ, ψ n (chainGap r₀ u v j) :=
          (hψ_sum (chainGap r₀ u v j)).le_tsum n₀ fun n _ ↦ hψ_nonneg n _
        have hle_max : 0 ≤ max (chainGap r₀ u v j) 0 := le_max_right _ 0
        dsimp only [φ]
        linarith
      exact hex_le_2η.trans (hsum_ψ.trans hsum_φ)
  · have _ : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨fun t ↦ max t 0, continuous_id.max continuous_const, by simp, fun t ↦ le_max_right t 0,
      fun t ht ↦ lt_of_lt_of_le ht (le_max_left t 0), fun x y hxy ↦ max_le_max hxy le_rfl,
      fun x y ↦ max_le (add_le_add (le_max_left x 0) (le_max_left y 0))
        (add_nonneg (le_max_right x 0) (le_max_right y 0)),
      fun k u v hR hEnd ↦ isEmptyElim (u 0)⟩

end ChainModulus

end Papers.arxiv_2610_00344
