module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03058.SchurIntegralRep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Schur-Monotonicity of Remainders and Low Moments (`arXiv:2602.03058`)

This module formalizes Section 3.3 (Claim, Lemma 14 repair and disproof) and the positive and
negative Schur-monotonicity regimes of Theorem 5 of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

Lemma 15 and the combined headline Theorem 5 statement live in
`Papers.arxiv_2602_03058.SchurFailure`.

All proofs use only standard Lean axioms.

## Main results

* **Schur–Ostrowski pinch criterion**: `isSchurConcaveOn_nonneg_of_pinch_deriv` reduces
  Schur-concavity on `ℝ_+^n` to permutation invariance, continuity, and nonnegativity of the
  two-coordinate pinch derivative on strictly positive points.
* **Claim (`exps-moments.tex:668`)**: `claim_laplace_bracket_gt`, establishing
  `(1 - ∑ b_k) ∏ (1 + b_k) < (1 + b_i + b_j) / ((1 + b_i)(1 + b_j))` for `b_k > 0`.
* **Lemma 14 (, repaired & literal disproof)**:
  `isSchurConcaveOn_expRemainderFk` proves that `F_ℓ` is Schur-concave on `ℝ_+^n` for `ℓ ≤ 3`
  (and `isSchurConvexOn_laplaceProdP` proves Schur-convexity of `P`), while
  `not_isSchurConvexOn_expRemainderFk` refutes the literal "Schur-convex" wording in the source
  statement for every `n ≥ 2` and `ℓ ≤ 3`.
* **Theorem 5 (positive and negative regimes, )**:
  `isSchurConvexOn_lowMomentMp_neg` proves Schur-convexity of `M_p` for `-1 < p < 0` and
  `isSchurConcaveOn_lowMomentMp` proves Schur-concavity of `M_p` for `0 ≤ p ≤ 4`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set Finset

namespace Papers.arxiv_2602_03058

/-! ### 1. Permutation invariance and the Schur–Ostrowski pinch criterion -/

private theorem integral_comp_sqrt_sum_perm {n : ℕ} (g : ℝ → ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∫ ω, g (∑ j : Fin n, Real.sqrt ((x ∘ σ) j) * ω j) ∂iidExpMeasure n) =
      ∫ ω, g (∑ j : Fin n, Real.sqrt (x j) * ω j) ∂iidExpMeasure n := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have hmp : MeasurePreserving e (iidExpMeasure n) (iidExpMeasure n) := by
    rw [iidExpMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure 1) σ
  have hrew : (fun ω : Fin n → ℝ ↦ g (∑ j : Fin n, Real.sqrt ((x ∘ σ) j) * ω j)) =
      fun ω : Fin n → ℝ ↦ g (∑ j : Fin n, Real.sqrt (x j) * (e ω) j) := by
    ext ω
    congr 1
    refine Fintype.sum_equiv σ _ _ (fun j ↦ ?_)
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hrew]
  exact hmp.integral_comp' (fun ω ↦ g (∑ j : Fin n, Real.sqrt (x j) * ω j))

/-- Permutation invariance of `P(x)`. -/
theorem isPermInvariant_laplaceProdP {n : ℕ} :
    TauCeti.IsPermInvariant (laplaceProdP (n := n)) := by
  rw [TauCeti.isPermInvariant_iff]
  intro x σ
  simp only [laplaceProdP_def, Function.comp_apply]
  exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

/-- Permutation invariance of `F_k(x)`. -/
theorem isPermInvariant_expRemainderFk {n : ℕ} (k : ℕ) :
    TauCeti.IsPermInvariant (expRemainderFk (n := n) k) := by
  rw [TauCeti.isPermInvariant_iff]
  intro x σ
  simp only [expRemainderFk_def]
  exact integral_comp_sqrt_sum_perm (taylorRemainderQk k) x σ

/-- Permutation invariance of `M_p(x)`. -/
theorem isPermInvariant_lowMomentMp {n : ℕ} (p : ℝ) :
    TauCeti.IsPermInvariant (lowMomentMp (n := n) p) := by
  rw [TauCeti.isPermInvariant_iff]
  intro x σ
  simp only [lowMomentMp_def]
  exact integral_comp_sqrt_sum_perm (fun u : ℝ ↦ u ^ p) x σ

/-- Permutation invariance of `P` on the nonnegative orthant. -/
theorem isPermInvariantOn_laplaceProdP {n : ℕ} :
    TauCeti.IsPermInvariantOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (laplaceProdP (n := n)) :=
  isPermInvariant_laplaceProdP.isPermInvariantOn _

/-- Permutation invariance of `F_k` on the nonnegative orthant. -/
theorem isPermInvariantOn_expRemainderFk {n : ℕ} (k : ℕ) :
    TauCeti.IsPermInvariantOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (expRemainderFk (n := n) k) :=
  (isPermInvariant_expRemainderFk k).isPermInvariantOn _

/-- Permutation invariance of `M_p` on the nonnegative orthant. -/
theorem isPermInvariantOn_lowMomentMp {n : ℕ} (p : ℝ) :
    TauCeti.IsPermInvariantOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp (n := n) p) :=
  (isPermInvariant_lowMomentMp p).isPermInvariantOn _

private theorem update_pinch_comm {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    Function.update (Function.update x i ((1 - t) * x i + t * x j)) j (t * x i + (1 - t) * x j) =
      Function.update (Function.update x j ((1 - t) * x j + t * x i)) i
        (t * x j + (1 - t) * x i) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_self]; ring
  · rw [Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self, Function.update_self]; ring
    · rw [Function.update_of_ne hki, Function.update_of_ne hki, Function.update_of_ne hkj]

private theorem update_pinch_comp_swap {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (t : ℝ) :
    Function.update (Function.update x i ((1 - t) * x i + t * x j)) j (t * x i + (1 - t) * x j) =
      (Function.update (Function.update x i ((1 - (1 - t)) * x i + (1 - t) * x j)) j
        ((1 - t) * x i + (1 - (1 - t)) * x j)) ∘ Equiv.swap i j := by
  ext k
  simp only [Function.comp_apply]
  by_cases hkj : k = j
  · subst hkj
    rw [Equiv.swap_apply_right, Function.update_self, Function.update_of_ne hij,
      Function.update_self]; ring
  · by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left, Function.update_of_ne hij, Function.update_self,
        Function.update_self]; ring
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hkj,
        Function.update_of_ne hki, Function.update_of_ne hkj, Function.update_of_ne hki]

private theorem update_pinch_add_const {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (t ε : ℝ) :
    Function.update (Function.update (fun k ↦ x k + ε) i
        ((1 - t) * (x i + ε) + t * (x j + ε))) j (t * (x i + ε) + (1 - t) * (x j + ε)) =
      fun k ↦ Function.update (Function.update x i ((1 - t) * x i + t * x j)) j
        (t * x i + (1 - t) * x j) k + ε := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp only [Function.update_self]; ring
  · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self]; ring
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]

private theorem continuous_update_pinch_path {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    Continuous (fun u : ℝ ↦ Function.update (Function.update x i (x i - u)) j (x j + u)) := by
  refine continuous_pi (fun k ↦ ?_)
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hki]
      exact continuous_const

/-- **Schur–Ostrowski pinch criterion on `ℝ_+^n`**: a permutation-invariant function `φ` that is
continuous on `{x | ∀ k, 0 ≤ x k}` is Schur-concave on `{x | ∀ k, 0 ≤ x k}` whenever, at every
strictly positive point `x` and indices `i ≠ j` with `x j < x i`, the two-coordinate pinch
`u ↦ φ (update (update x i (x i - u)) j (x j + u))` has nonnegative derivative on
`(0, (x i - x j) / 2)`. -/
theorem isSchurConcaveOn_nonneg_of_pinch_deriv {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hperm : TauCeti.IsPermInvariantOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} φ)
    (hcont : ContinuousOn φ {x : Fin n → ℝ | ∀ k, 0 ≤ x k})
    (hderiv : ∀ ⦃x : Fin n → ℝ⦄, (∀ k, 0 < x k) → ∀ {i j : Fin n}, i ≠ j → x j < x i →
      ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) ((x i - x j) / 2) →
        ∃ d : ℝ, 0 ≤ d ∧
          HasDerivAt
            (fun u : ℝ ↦ φ (Function.update (Function.update x i (x i - u)) j (x j + u))) d s) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} φ := by
  have hpos_le : ∀ ⦃x : Fin n → ℝ⦄, (∀ k, 0 < x k) → ∀ {i j : Fin n}, i ≠ j → x j < x i →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) →
        φ x ≤ φ (Function.update (Function.update x i ((1 - t) * x i + t * x j)) j
          (t * x i + (1 - t) * x j)) := by
    intro x hx i j hij hlt t ht
    let γ : ℝ → (Fin n → ℝ) := fun u ↦ Function.update (Function.update x i (x i - u)) j (x j + u)
    have hmaps : MapsTo γ (Icc (0 : ℝ) ((x i - x j) / 2)) {z : Fin n → ℝ | ∀ k, 0 ≤ z k} := by
      intro u hu k
      dsimp only [γ]
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; linarith [hx k, hu.1]
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; rw [Function.update_self]; linarith [hx j, hu.2]
        · rw [Function.update_of_ne hki]; exact le_of_lt (hx k)
    have hmono : MonotoneOn (φ ∘ γ) (Icc (0 : ℝ) ((x i - x j) / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.comp (continuous_update_pinch_path x i j).continuousOn hmaps) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        rcases hderiv hx hij hlt hs with ⟨d, _, hd⟩
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rcases hderiv hx hij hlt hs with ⟨d, hd0, hd⟩
        change 0 ≤ deriv (fun u : ℝ ↦ φ (γ u)) s
        rw [hd.deriv]; exact hd0
    have hs_mem : t * (x i - x j) ∈ Icc (0 : ℝ) ((x i - x j) / 2) :=
      ⟨mul_nonneg ht.1 (by linarith), by nlinarith [ht.2, hlt]⟩
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) ((x i - x j) / 2) := ⟨le_rfl, by linarith⟩
    have hle := hmono h0_mem hs_mem (mul_nonneg ht.1 (by linarith))
    have hγ0 : γ 0 = x := by
      ext k
      dsimp only [γ]
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; simp
        · rw [Function.update_of_ne hki]
    have hγs : γ (t * (x i - x j)) =
        Function.update (Function.update x i ((1 - t) * x i + t * x j)) j
          (t * x i + (1 - t) * x j) := by
      ext k
      dsimp only [γ]
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]; ring
      · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; simp only [Function.update_self]; ring
        · rw [Function.update_of_ne hki, Function.update_of_ne hki]
    simpa only [Function.comp_apply, hγ0, hγs] using hle
  have hpos_all : ∀ ⦃x : Fin n → ℝ⦄, (∀ k, 0 < x k) → ∀ {i j : Fin n}, i ≠ j →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        φ x ≤ φ (Function.update (Function.update x i ((1 - t) * x i + t * x j)) j
          (t * x i + (1 - t) * x j)) := by
    intro x hx i j hij t ht
    have hcase : ∀ {a b : Fin n}, a ≠ b → x b < x a →
        φ x ≤ φ (Function.update (Function.update x a ((1 - t) * x a + t * x b)) b
          (t * x a + (1 - t) * x b)) := by
      intro a b hab hlt
      by_cases ht2 : t ≤ 1 / 2
      · exact hpos_le hx hab hlt ⟨ht.1, ht2⟩
      · have ht' : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
        have hstep := hpos_le hx hab hlt ht'
        have hnn : ∀ k, 0 ≤ Function.update (Function.update x a
            ((1 - (1 - t)) * x a + (1 - t) * x b)) b
            ((1 - t) * x a + (1 - (1 - t)) * x b) k := by
          intro k
          by_cases hkb : k = b
          · subst hkb; rw [Function.update_self]; nlinarith [hx a, hx k, ht.1, ht.2]
          · rw [Function.update_of_ne hkb]
            by_cases hka : k = a
            · subst hka; rw [Function.update_self]; nlinarith [hx k, hx b, ht.1, ht.2]
            · rw [Function.update_of_ne hka]; exact le_of_lt (hx k)
        rw [update_pinch_comp_swap x hab t,
          (TauCeti.isPermInvariantOn_iff.mp hperm) hnn (Equiv.swap a b)]
        exact hstep
    rcases lt_trichotomy (x j) (x i) with hlt | heq | hgt
    · exact hcase hij hlt
    · have hself : Function.update (Function.update x i ((1 - t) * x i + t * x j)) j
          (t * x i + (1 - t) * x j) = x := by
        ext k
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self, ← heq]; ring
        · rw [Function.update_of_ne hkj]
          by_cases hki : k = i
          · subst hki; rw [Function.update_self, ← heq]; ring
          · rw [Function.update_of_ne hki]
      rw [hself]
    · rw [update_pinch_comm x hij t]
      exact hcase hij.symm hgt
  refine TauCeti.isSchurConcaveOn_pi_of_pinch (convex_Ici (0 : ℝ)) hperm ?_
  intro x hx i j hij t ht
  let y : Fin n → ℝ :=
    Function.update (Function.update x i ((1 - t) * x i + t * x j)) j (t * x i + (1 - t) * x j)
  have hy : ∀ k, 0 ≤ y k := by
    intro k
    dsimp only [y]
    by_cases hkj : k = j
    · subst hkj; rw [Function.update_self]
      nlinarith [Set.mem_Ici.mp (hx i), Set.mem_Ici.mp (hx k), ht.1, ht.2]
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · subst hki; rw [Function.update_self]
        nlinarith [Set.mem_Ici.mp (hx k), Set.mem_Ici.mp (hx j), ht.1, ht.2]
      · rw [Function.update_of_ne hki]; exact hx k
  let seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hseq_pos : ∀ m : ℕ, 0 < seq m := fun m ↦ by dsimp only [seq]; positivity
  have hseq_zero : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let xseq : ℕ → Fin n → ℝ := fun m k ↦ x k + seq m
  let yseq : ℕ → Fin n → ℝ := fun m k ↦ y k + seq m
  have hxseq_tendsto : Tendsto xseq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro k
    simpa only [add_zero] using tendsto_const_nhds.add hseq_zero
  have hyseq_tendsto : Tendsto yseq atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro k
    simpa only [add_zero] using tendsto_const_nhds.add hseq_zero
  have hφx : Tendsto (fun m ↦ φ (xseq m)) atTop (𝓝 (φ x)) :=
    (hcont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxseq_tendsto
        (Filter.Eventually.of_forall (fun m k ↦ add_nonneg (hx k) (hseq_pos m).le)))
  have hφy : Tendsto (fun m ↦ φ (yseq m)) atTop (𝓝 (φ y)) :=
    (hcont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyseq_tendsto
        (Filter.Eventually.of_forall (fun m k ↦ add_nonneg (hy k) (hseq_pos m).le)))
  refine le_of_tendsto_of_tendsto hφx hφy (Filter.Eventually.of_forall (fun m ↦ ?_))
  have hstep := hpos_all (x := xseq m) (fun k ↦ add_pos_of_nonneg_of_pos (hx k) (hseq_pos m))
    hij ht
  simpa only [xseq, yseq, y, update_pinch_add_const x hij t (seq m)] using hstep

/-! ### 2. Claim (`exps-moments.tex:668–702`) -/

/-- **Claim (`exps-moments.tex:668`)**: for positive real numbers `b_1, …, b_n` and distinct
indices `i ≠ j`, `(1 - ∑ b_k) ∏ (1 + b_k) < (1 + b_i + b_j) / ((1 + b_i)(1 + b_j))`. -/
theorem claim_laplace_bracket_gt {n : ℕ} {b : Fin n → ℝ} (hb : ∀ k, 0 < b k)
    {i j : Fin n} (hij : i ≠ j) :
    (1 - ∑ k : Fin n, b k) * (∏ k : Fin n, (1 + b k)) <
      (1 + b i + b j) / ((1 + b i) * (1 + b j)) := by
  have hbi : 0 < b i := hb i
  have hbj : 0 < b j := hb j
  have h1i : 0 < 1 + b i := by linarith
  have h1j : 0 < 1 + b j := by linarith
  have hrhs_pos : 0 < (1 + b i + b j) / ((1 + b i) * (1 + b j)) := by positivity
  by_cases hsum : 1 ≤ ∑ k : Fin n, b k
  · have hprod_pos : 0 < ∏ k : Fin n, (1 + b k) :=
      Finset.prod_pos (fun k _ ↦ by linarith [hb k])
    have hlhs_le : (1 - ∑ k : Fin n, b k) * (∏ k : Fin n, (1 + b k)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hprod_pos.le
    linarith
  · push Not at hsum
    have h1sub_pos : 0 < 1 - ∑ k : Fin n, b k := by linarith
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    let R : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hprod_split : (∏ k : Fin n, (1 + b k)) =
        (1 + b i) * (1 + b j) * ∏ k ∈ R, (1 + b k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, mul_assoc]
    have hsum_split : (∑ k : Fin n, b k) = b i + b j + ∑ k ∈ R, b k := by
      rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) b hj_mem, add_assoc]
    have hprod_R : (∏ k ∈ R, (1 + b k)) ≤ Real.exp (∑ k ∈ R, b k) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun k _ ↦ by linarith [hb k]) (fun k _ ↦ by
        linarith [Real.add_one_le_exp (b k)])
    have h1sub_le : 1 - ∑ k : Fin n, b k ≤ Real.exp (-(∑ k : Fin n, b k)) := by
      linarith [Real.add_one_le_exp (-(∑ k : Fin n, b k))]
    have hstep1 : (1 - ∑ k : Fin n, b k) * (∏ k : Fin n, (1 + b k)) ≤
        Real.exp (-(b i + b j)) * ((1 + b i) * (1 + b j)) := by
      rw [hprod_split]
      have hprod_R_nn : 0 ≤ ∏ k ∈ R, (1 + b k) :=
        Finset.prod_nonneg (fun k _ ↦ by linarith [hb k])
      calc
        (1 - ∑ k : Fin n, b k) * ((1 + b i) * (1 + b j) * ∏ k ∈ R, (1 + b k))
          ≤ Real.exp (-(∑ k : Fin n, b k)) *
              ((1 + b i) * (1 + b j) * Real.exp (∑ k ∈ R, b k)) := by
            refine mul_le_mul h1sub_le
              (mul_le_mul_of_nonneg_left hprod_R (mul_pos h1i h1j).le)
              (mul_nonneg (mul_pos h1i h1j).le hprod_R_nn) (Real.exp_pos _).le
        _ = (Real.exp (-(∑ k : Fin n, b k)) * Real.exp (∑ k ∈ R, b k)) *
              ((1 + b i) * (1 + b j)) := by ring
        _ = Real.exp (-(b i + b j)) * ((1 + b i) * (1 + b j)) := by
            rw [← Real.exp_add, hsum_split]; ring_nf
    let s : ℝ := b i + b j
    have hs_pos : 0 < s := add_pos hbi hbj
    have hexp_gt : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 < Real.exp s := by
      have h5 := Real.sum_le_exp_of_nonneg hs_pos.le 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial] at h5
      norm_num at h5
      have hs4 : 0 < s ^ 4 / 24 := by positivity
      linarith
    have hpoly : (1 + s / 2) ^ 4 < (1 + s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) := by
      have hdiff : (1 + s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6) - (1 + s / 2) ^ 4 =
          s ^ 3 / 6 + 5 * s ^ 4 / 48 := by ring
      have hpos : 0 < s ^ 3 / 6 + 5 * s ^ 4 / 48 := by positivity
      linarith
    have hsq_le : (1 + b i) * (1 + b j) ≤ (1 + s / 2) ^ 2 := by
      dsimp only [s]; nlinarith [sq_nonneg (b i - b j)]
    have hpow4 : ((1 + b i) * (1 + b j)) ^ 2 ≤ (1 + s / 2) ^ 4 := by
      have h2 := mul_self_le_mul_self (mul_pos h1i h1j).le hsq_le
      nlinarith
    have hcore : ((1 + b i) * (1 + b j)) ^ 2 < (1 + s) * Real.exp s :=
      lt_of_le_of_lt hpow4 (lt_trans hpoly (mul_lt_mul_of_pos_left hexp_gt (by linarith)))
    have hstep2 : Real.exp (-(b i + b j)) * ((1 + b i) * (1 + b j)) <
        (1 + b i + b j) / ((1 + b i) * (1 + b j)) := by
      have h1s : 1 + b i + b j = 1 + s := by dsimp only [s]; ring
      rw [h1s, show b i + b j = s from rfl, Real.exp_neg, lt_div_iff₀ (mul_pos h1i h1j)]
      have h1 : (Real.exp s)⁻¹ * ((1 + b i) * (1 + b j)) * ((1 + b i) * (1 + b j)) =
          (Real.exp s)⁻¹ * ((1 + b i) * (1 + b j)) ^ 2 := by ring
      rw [h1, inv_mul_lt_iff₀ (Real.exp_pos s)]
      linarith
    exact lt_of_le_of_lt hstep1 hstep2

/-! ### 3. Lemma 14: repaired Schur-concavity & literal disproof -/

private theorem sum_sq_le_sq_sum_nonneg {ι : Type*} (T : Finset ι) {b : ι → ℝ}
    (hb : ∀ k ∈ T, 0 ≤ b k) :
    (∑ k ∈ T, (b k) ^ 2) ≤ (∑ k ∈ T, b k) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hba : 0 ≤ b a := hb a (Finset.mem_insert_self a s)
    have hs : ∀ k ∈ s, 0 ≤ b k := fun k hk ↦ hb k (Finset.mem_insert_of_mem hk)
    have hsum_nn : 0 ≤ ∑ k ∈ s, b k := Finset.sum_nonneg hs
    nlinarith [ih hs]

private theorem one_add_sum_add_half_le_prod {ι : Type*} (T : Finset ι) {b : ι → ℝ}
    (hb : ∀ k ∈ T, 0 ≤ b k) :
    1 + (∑ k ∈ T, b k) + (1 / 2) * ((∑ k ∈ T, b k) ^ 2 - ∑ k ∈ T, (b k) ^ 2) ≤
      ∏ k ∈ T, (1 + b k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hba : 0 ≤ b a := hb a (Finset.mem_insert_self a s)
    have hs : ∀ k ∈ s, 0 ≤ b k := fun k hk ↦ hb k (Finset.mem_insert_of_mem hk)
    have hih := ih hs
    have hsq := sum_sq_le_sq_sum_nonneg s hs
    have hmul := mul_le_mul_of_nonneg_left hih (show 0 ≤ 1 + b a by linarith)
    nlinarith

private theorem bracket_three_pos {n : ℕ} {b : Fin n → ℝ} (hb : ∀ k, 0 < b k)
    {i j : Fin n} (hij : i ≠ j) :
    0 < (1 / 2) * (∑ k : Fin n, (b k) ^ 2) + (1 / 2) * (∑ k : Fin n, b k) ^ 2 -
        b i * b j - (∑ k : Fin n, b k) + 1 -
        ((1 + b i + b j) / ((1 + b i) * (1 + b j))) * (∏ k : Fin n, (1 + b k)⁻¹) := by
  have hbi : 0 < b i := hb i
  have hbj : 0 < b j := hb j
  have h1i : 0 < 1 + b i := by linarith
  have h1j : 0 < 1 + b j := by linarith
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let R : Finset (Fin n) := (Finset.univ.erase i).erase j
  let s : ℝ := b i + b j
  let r : ℝ := ∑ k ∈ R, b k
  let Q : ℝ := ∑ k ∈ R, (b k) ^ 2
  let c : ℝ := 1 - b i - b j + (b i) ^ 2 + (b j) ^ 2
  let A : ℝ := (1 / 2) * (∑ k : Fin n, (b k) ^ 2) + (1 / 2) * (∑ k : Fin n, b k) ^ 2 -
      b i * b j - (∑ k : Fin n, b k) + 1
  have hr_nn : 0 ≤ r := Finset.sum_nonneg (fun k _ ↦ (hb k).le)
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg (fun k _ ↦ sq_nonneg (b k))
  have hQ_le : Q ≤ r ^ 2 := sum_sq_le_sq_sum_nonneg R (fun k _ ↦ (hb k).le)
  have hsum_b : (∑ k : Fin n, b k) = b i + b j + r := by
    rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) b hj_mem, add_assoc]
  have hsum_b2 : (∑ k : Fin n, (b k) ^ 2) = (b i) ^ 2 + (b j) ^ 2 + Q := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (b k) ^ 2) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (b k) ^ 2) hj_mem, add_assoc]
  have hprod_R_lb : 1 + r + (1 / 2) * (r ^ 2 - Q) ≤ ∏ k ∈ R, (1 + b k) :=
    one_add_sum_add_half_le_prod R (fun k _ ↦ (hb k).le)
  let u : ℝ := (1 / 2) * (r ^ 2 - Q)
  have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
  have hu_le : u ≤ r ^ 2 / 2 := by dsimp only [u]; linarith
  have hA_eq : A = c - r * (1 - s) + r ^ 2 - u := by
    dsimp only [A, c, s, u]
    rw [hsum_b, hsum_b2]
    ring
  have hAu_ge : c ≤ A * (1 + r + u) := by
    rw [hA_eq]
    by_cases hr0 : r = 0
    · have hu0 : u = 0 := by nlinarith
      rw [hr0, hu0]; ring_nf; exact le_rfl
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      let M : ℝ := r ^ 2 / 2
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have h0_nn : 0 ≤ r * ((b i) ^ 2 + (b j) ^ 2) + r ^ 2 * s + r ^ 3 := by
        dsimp only [s]; positivity
      have h1_nn : 0 ≤ r * ((b i) ^ 2 + (b j) ^ 2) +
          r ^ 2 * (s + (b i) ^ 2 + (b j) ^ 2) / 2 + r ^ 3 * s / 2 + r ^ 4 / 4 := by
        dsimp only [s]; positivity
      have hid : M * ((c - r * (1 - s) + r ^ 2 - u) * (1 + r + u) - c) =
          (M - u) * (r * ((b i) ^ 2 + (b j) ^ 2) + r ^ 2 * s + r ^ 3) +
            u * (r * ((b i) ^ 2 + (b j) ^ 2) +
              r ^ 2 * (s + (b i) ^ 2 + (b j) ^ 2) / 2 + r ^ 3 * s / 2 + r ^ 4 / 4) +
            M * u * (M - u) := by
        dsimp only [M, c, s]; ring
      have hprod_nn : 0 ≤ M * ((c - r * (1 - s) + r ^ 2 - u) * (1 + r + u) - c) := by
        rw [hid]
        have hMu : 0 ≤ M - u := by dsimp only [M]; linarith
        linarith [mul_nonneg hMu h0_nn, mul_nonneg hu_nn h1_nn,
          mul_nonneg (mul_nonneg hM_pos.le hu_nn) hMu]
      have hsub_nn : 0 ≤ (c - r * (1 - s) + r ^ 2 - u) * (1 + r + u) - c :=
        nonneg_of_mul_nonneg_right hprod_nn hM_pos
      linarith
  have hc_pos : 0 < c := by
    dsimp only [c]; nlinarith [sq_nonneg (b i - 1 / 2), sq_nonneg (b j - 1 / 2)]
  have h1ru_pos : 0 < 1 + r + u := by linarith
  have hA_pos : 0 < A := by nlinarith
  have hprod_R_pos : 0 < ∏ k ∈ R, (1 + b k) :=
    Finset.prod_pos (fun k _ ↦ by linarith [hb k])
  have hc_strict : 1 + b i + b j < c * ((1 + b i) ^ 2 * (1 + b j) ^ 2) := by
    have hexp : c * ((1 + b i) ^ 2 * (1 + b j) ^ 2) - (1 + b i + b j) =
        (b i + b j) * (b i - b j) ^ 2 + ((b i) ^ 2 - (b j) ^ 2) ^ 2 + (b i) ^ 2 * (b j) ^ 2 +
          2 * b i * b j * ((b i) ^ 2 + (b j) ^ 2) + 2 * (b i) ^ 4 * b j +
          (b i) ^ 3 * (b j) ^ 2 + (b i) ^ 2 * (b j) ^ 3 + 2 * b i * (b j) ^ 4 +
          (b i) ^ 4 * (b j) ^ 2 + (b i) ^ 2 * (b j) ^ 4 := by
      dsimp only [c]; ring
    have ht : 0 < (b i) ^ 2 * (b j) ^ 2 := by positivity
    have hrest : 0 ≤ (b i + b j) * (b i - b j) ^ 2 + ((b i) ^ 2 - (b j) ^ 2) ^ 2 +
        2 * b i * b j * ((b i) ^ 2 + (b j) ^ 2) + 2 * (b i) ^ 4 * b j +
        (b i) ^ 3 * (b j) ^ 2 + (b i) ^ 2 * (b j) ^ 3 + 2 * b i * (b j) ^ 4 +
        (b i) ^ 4 * (b j) ^ 2 + (b i) ^ 2 * (b j) ^ 4 := by positivity
    linarith
  have hprod_inv : (∏ k : Fin n, (1 + b k)⁻¹) =
      (1 + b i)⁻¹ * (1 + b j)⁻¹ * (∏ k ∈ R, (1 + b k))⁻¹ := by
    rw [Finset.prod_inv_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, mul_inv, mul_inv, mul_assoc]
  have hA_mul : c ≤ A * ∏ k ∈ R, (1 + b k) :=
    le_trans hAu_ge (mul_le_mul_of_nonneg_left hprod_R_lb hA_pos.le)
  have hden_pos : 0 < (1 + b i) ^ 2 * (1 + b j) ^ 2 * ∏ k ∈ R, (1 + b k) := by positivity
  have hlt : 1 + b i + b j < A * ((1 + b i) ^ 2 * (1 + b j) ^ 2 * ∏ k ∈ R, (1 + b k)) := by
    calc
      1 + b i + b j < c * ((1 + b i) ^ 2 * (1 + b j) ^ 2) := hc_strict
      _ ≤ (A * ∏ k ∈ R, (1 + b k)) * ((1 + b i) ^ 2 * (1 + b j) ^ 2) :=
          mul_le_mul_of_nonneg_right hA_mul (by positivity)
      _ = A * ((1 + b i) ^ 2 * (1 + b j) ^ 2 * ∏ k ∈ R, (1 + b k)) := by ring
  have hK_eq : ((1 + b i + b j) / ((1 + b i) * (1 + b j))) * (∏ k : Fin n, (1 + b k)⁻¹) =
      (1 + b i + b j) / ((1 + b i) ^ 2 * (1 + b j) ^ 2 * ∏ k ∈ R, (1 + b k)) := by
    rw [hprod_inv]
    field_simp [h1i.ne', h1j.ne', hprod_R_pos.ne']
  change 0 < A - ((1 + b i + b j) / ((1 + b i) * (1 + b j))) * (∏ k : Fin n, (1 + b k)⁻¹)
  rw [hK_eq, sub_pos, div_lt_iff₀ hden_pos]
  exact hlt

/-- **Repaired Lemma 14**: for every `n : ℕ` and `ℓ ≤ 3`, the averaged exponential
Taylor remainder `F_ℓ` is Schur-concave on the nonnegative orthant `{x | ∀ k, 0 ≤ x k}`. -/
theorem isSchurConcaveOn_expRemainderFk {n ℓ : ℕ} (hℓ : ℓ ≤ 3) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (expRemainderFk (n := n) ℓ) := by
  refine isSchurConcaveOn_nonneg_of_pinch_deriv (isPermInvariantOn_expRemainderFk ℓ)
    (continuousOn_expRemainderFk_of_le_three hℓ) ?_
  intro x hx i j hij hlt s hs
  have hsi : 0 < x i - s := by linarith [hx j, hs.2]
  have hsj : 0 < x j + s := by linarith [hx j, hs.1]
  let y : Fin n → ℝ := Function.update (Function.update x i (x i - s)) j (x j + s)
  have hy_pos : ∀ k : Fin n, 0 < y k := by
    intro k
    dsimp only [y]
    by_cases hkj : k = j
    · subst hkj; simpa using hsj
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · subst hki; simpa using hsi
      · rw [Function.update_of_ne hki]; exact hx k
  have hy_nn : ∀ k : Fin n, 0 ≤ y k := fun k ↦ (hy_pos k).le
  let b : Fin n → ℝ := fun k ↦ Real.sqrt (y k)
  have hb_pos : ∀ k : Fin n, 0 < b k := fun k ↦ Real.sqrt_pos.mpr (hy_pos k)
  have hbi_eq : b i = Real.sqrt (x i - s) := by
    dsimp only [b, y]; rw [Function.update_of_ne hij, Function.update_self]
  have hbj_eq : b j = Real.sqrt (x j + s) := by
    dsimp only [b, y]; rw [Function.update_self]
  have hbj_lt_bi : b j < b i := by
    rw [hbi_eq, hbj_eq]
    exact Real.sqrt_lt_sqrt hsj.le (by linarith [hs.2])
  have hbi_pos : 0 < b i := hb_pos i
  have hbj_pos : 0 < b j := hb_pos j
  have h1i_pos : 0 < 1 + b i := by linarith
  have h1j_pos : 0 < 1 + b j := by linarith
  let D : ℝ := (b i - b j) / (2 * b i * b j)
  have hD_pos : 0 < D := div_pos (by linarith) (by positivity)
  let K : ℝ := ((1 + b i + b j) / ((1 + b i) * (1 + b j))) * laplaceProdP y
  have hdP : HasDerivAt
      (fun u : ℝ ↦ laplaceProdP (Function.update (Function.update x i (x i - u)) j (x j + u)))
      (-D * K) s := by
    refine (hasDerivAt_laplaceProdP_pinch x hij hsi hsj).congr_deriv ?_
    dsimp only [D, K]
    rw [← hbi_eq, ← hbj_eq]
    field_simp [hbi_pos.ne', hbj_pos.ne', h1i_pos.ne', h1j_pos.ne']
    ring
  have hdM1 : HasDerivAt
      (fun u : ℝ ↦ lowMomentMp 1 (Function.update (Function.update x i (x i - u)) j (x j + u)))
      D s := by
    refine (hasDerivAt_lowMomentMp_one_pinch x hij hsi hsj).congr_deriv ?_
    dsimp only [D]
    rw [← hbi_eq, ← hbj_eq]
    field_simp [hbi_pos.ne', hbj_pos.ne']
  have hdM2 : HasDerivAt
      (fun u : ℝ ↦ lowMomentMp 2 (Function.update (Function.update x i (x i - u)) j (x j + u)))
      (2 * D * lowMomentMp 1 y) s := by
    refine (hasDerivAt_lowMomentMp_two_pinch (fun k ↦ (hx k).le) hij hsi hsj).congr_deriv ?_
    dsimp only [D]
    rw [← hbi_eq, ← hbj_eq]
    field_simp [hbi_pos.ne', hbj_pos.ne']
    ring
  have hdM3 : HasDerivAt
      (fun u : ℝ ↦ lowMomentMp 3 (Function.update (Function.update x i (x i - u)) j (x j + u)))
      (3 * D * (lowMomentMp 2 y - 2 * b i * b j)) s := by
    refine (hasDerivAt_lowMomentMp_three_pinch (fun k ↦ (hx k).le) hij hsi hsj).congr_deriv ?_
    dsimp only [D]
    rw [← hbi_eq, ← hbj_eq]
    field_simp [hbi_pos.ne', hbj_pos.ne']
    ring
  interval_cases ℓ
  · refine ⟨D * K, by
      have hK_pos : 0 < K := mul_pos (by positivity) (laplaceProdP_pos y)
      exact (mul_pos hD_pos hK_pos).le, ?_⟩
    have hEq : (fun u : ℝ ↦
        expRemainderFk 0 (Function.update (Function.update x i (x i - u)) j (x j + u))) =ᶠ[𝓝 s]
        fun u : ℝ ↦
          1 - laplaceProdP (Function.update (Function.update x i (x i - u)) j (x j + u)) :=
      Filter.Eventually.of_forall (fun u ↦ expRemainderFk_zero_eq _)
    exact ((hdP.const_sub 1).congr_of_eventuallyEq hEq).congr_deriv (by ring)
  · have hK_lt : K < 1 := by
      dsimp only [K]
      have hfrac : (1 + b i + b j) / ((1 + b i) * (1 + b j)) < 1 := by
        rw [div_lt_one (mul_pos h1i_pos h1j_pos)]
        nlinarith
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (laplaceProdP_le_one y)) hfrac
    refine ⟨D * (1 - K), mul_nonneg hD_pos.le (by linarith), ?_⟩
    have hEq : (fun u : ℝ ↦
        expRemainderFk 1 (Function.update (Function.update x i (x i - u)) j (x j + u))) =ᶠ[𝓝 s]
        fun u : ℝ ↦
          laplaceProdP (Function.update (Function.update x i (x i - u)) j (x j + u)) - 1 +
            lowMomentMp 1 (Function.update (Function.update x i (x i - u)) j (x j + u)) :=
      Filter.Eventually.of_forall (fun u ↦ expRemainderFk_one_eq _)
    exact (((hdP.sub_const 1).fun_add hdM1).congr_of_eventuallyEq hEq).congr_deriv (by ring)
  · have hB2_pos : 0 < K - 1 + lowMomentMp 1 y := by
      rw [lowMomentMp_one y]
      dsimp only [K]
      rw [laplaceProdP_def, Finset.prod_inv_distrib]
      have hprod_pos : 0 < ∏ k : Fin n, (1 + b k) :=
        Finset.prod_pos (fun k _ ↦ by linarith [hb_pos k])
      have hcl := claim_laplace_bracket_gt hb_pos hij
      change 0 < (1 + b i + b j) / ((1 + b i) * (1 + b j)) * (∏ k : Fin n, (1 + b k))⁻¹ - 1 +
        ∑ k : Fin n, b k
      have h1 : 1 - ∑ k : Fin n, b k <
          (1 + b i + b j) / ((1 + b i) * (1 + b j)) * (∏ k : Fin n, (1 + b k))⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hprod_pos]
        exact hcl
      linarith
    refine ⟨D * (K - 1 + lowMomentMp 1 y), (mul_pos hD_pos hB2_pos).le, ?_⟩
    have hEq : (fun u : ℝ ↦
        expRemainderFk 2 (Function.update (Function.update x i (x i - u)) j (x j + u))) =ᶠ[𝓝 s]
        fun u : ℝ ↦
          -laplaceProdP (Function.update (Function.update x i (x i - u)) j (x j + u)) + 1 -
            lowMomentMp 1 (Function.update (Function.update x i (x i - u)) j (x j + u)) +
            (1 / 2) * lowMomentMp 2
              (Function.update (Function.update x i (x i - u)) j (x j + u)) :=
      Filter.Eventually.of_forall (fun u ↦ expRemainderFk_two_eq _)
    exact (((((hdP.neg.add_const 1).fun_sub hdM1).fun_add
      (hdM2.const_mul (1 / 2)))).congr_of_eventuallyEq hEq).congr_deriv (by ring)
  · have hB3_pos : 0 < (1 / 2) * lowMomentMp 2 y - b i * b j - lowMomentMp 1 y + 1 - K := by
      rw [lowMomentMp_two_eq_poly hy_nn, lowMomentMp_one y]
      have hy_sq : ∑ k : Fin n, y k = ∑ k : Fin n, (b k) ^ 2 :=
        Finset.sum_congr rfl (fun k _ ↦ (Real.sq_sqrt (hy_nn k)).symm)
      rw [hy_sq]
      dsimp only [K]
      rw [laplaceProdP_def]
      have h3 := bracket_three_pos hb_pos hij
      linarith
    refine ⟨D * ((1 / 2) * lowMomentMp 2 y - b i * b j - lowMomentMp 1 y + 1 - K),
      (mul_pos hD_pos hB3_pos).le, ?_⟩
    have hEq : (fun u : ℝ ↦
        expRemainderFk 3 (Function.update (Function.update x i (x i - u)) j (x j + u))) =ᶠ[𝓝 s]
        fun u : ℝ ↦
          laplaceProdP (Function.update (Function.update x i (x i - u)) j (x j + u)) - 1 +
            lowMomentMp 1 (Function.update (Function.update x i (x i - u)) j (x j + u)) -
            (1 / 2) * lowMomentMp 2
              (Function.update (Function.update x i (x i - u)) j (x j + u)) +
            (1 / 6) * lowMomentMp 3
              (Function.update (Function.update x i (x i - u)) j (x j + u)) :=
      Filter.Eventually.of_forall (fun u ↦ expRemainderFk_three_eq _)
    exact (((((hdP.sub_const 1).fun_add hdM1).fun_sub (hdM2.const_mul (1 / 2))).fun_add
      (hdM3.const_mul (1 / 6))).congr_of_eventuallyEq hEq).congr_deriv (by ring)

/-- Schur-convexity of the Laplace transform product `P(x) = ∏ (1 + √(x_j))⁻¹` on `ℝ_+^n`. -/
theorem isSchurConvexOn_laplaceProdP {n : ℕ} :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (laplaceProdP (n := n)) := by
  rw [TauCeti.isSchurConvexOn_iff]
  intro x hx y hy hxy
  have hF0 := (TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_expRemainderFk (n := n) (ℓ := 0)
    (by omega))) hx hy hxy
  rw [expRemainderFk_zero_eq x, expRemainderFk_zero_eq y] at hF0
  linarith

/-- **Disproof of the literal "Schur-convex" statement of Lemma 14 (`exps-moments.tex:605`)**:
for every `n ≥ 2` and `ℓ ≤ 3`, `F_ℓ` is NOT Schur-convex on `{x : Fin n → ℝ | ∀ k, 0 ≤ x k}`. -/
theorem not_isSchurConvexOn_expRemainderFk {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ 3) :
    ¬ TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (expRemainderFk (n := n) ℓ) := by
  intro hconv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congr_arg Fin.val h; norm_num [i0, i1] at this
  let x : Fin n → ℝ := fun k ↦ if k = i0 then 16 else if k = i1 then 9 else 0
  let y : Fin n → ℝ := fun k ↦ if k = i0 then 25 else 0
  have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hxy : TauCeti.MajorizedBy x y := by
    have heq : x = (1 - (9 / 25 : ℝ)) • y + (9 / 25 : ℝ) • (y ∘ Equiv.swap i0 i1) := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      by_cases hk0 : k = i0
      · subst hk0; simp [x, y, h01.symm]; norm_num
      · by_cases hk1 : k = i1
        · subst hk1; simp [x, y, h01.symm]
        · simp [x, y, hk0, hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    rw [heq]
    exact TauCeti.majorizedBy_convex_swap y i0 i1 (by norm_num)
  have hle : expRemainderFk ℓ x ≤ expRemainderFk ℓ y :=
    (TauCeti.isSchurConvexOn_iff.mp hconv) hx_nn hy_nn hxy
  have hsqrt_x : ∀ k, Real.sqrt (x k) = if k = i0 then 4 else if k = i1 then 3 else 0 := by
    intro k
    dsimp only [x]
    split_ifs
    · rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · exact Real.sqrt_zero
  have hsqrt_y : ∀ k, Real.sqrt (y k) = if k = i0 then 5 else 0 := by
    intro k
    dsimp only [y]
    split_ifs
    · rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · exact Real.sqrt_zero
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  have hPx : laplaceProdP x = 1 / 20 := by
    rw [laplaceProdP_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1_mem]
    have hrest : (∏ k ∈ (Finset.univ.erase i0).erase i1, (1 + Real.sqrt (x k))⁻¹) = 1 :=
      Finset.prod_eq_one (fun k hk ↦ by
        have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hsqrt_x k, hk0, hk1])
    rw [hrest, hsqrt_x i0, hsqrt_x i1]; simp [h01.symm]; norm_num
  have hPy : laplaceProdP y = 1 / 6 := by
    rw [laplaceProdP_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : (∏ k ∈ Finset.univ.erase i0, (1 + Real.sqrt (y k))⁻¹) = 1 :=
      Finset.prod_eq_one (fun k hk ↦ by
        simp [hsqrt_y k, (Finset.mem_erase.mp hk).1])
    rw [hrest, hsqrt_y i0]; simp; norm_num
  have hsum_x : (∑ k : Fin n, x k) = 25 := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) x hi1_mem]
    have hrest : (∑ k ∈ (Finset.univ.erase i0).erase i1, x k) = 0 :=
      Finset.sum_eq_zero (fun k hk ↦ by
        have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [x, hk0, hk1])
    rw [hrest]; simp [x, h01.symm]; norm_num
  have hsum_y : (∑ k : Fin n, y k) = 25 := by
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i0)]
    have hrest : (∑ k ∈ Finset.univ.erase i0, y k) = 0 :=
      Finset.sum_eq_zero (fun k hk ↦ by simp [y, (Finset.mem_erase.mp hk).1])
    rw [hrest]; simp [y]
  have hM1x : lowMomentMp 1 x = 7 := by
    rw [lowMomentMp_one x, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
    have hrest : (∑ k ∈ (Finset.univ.erase i0).erase i1, Real.sqrt (x k)) = 0 :=
      Finset.sum_eq_zero (fun k hk ↦ by
        have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hsqrt_x k, hk0, hk1])
    rw [hrest, hsqrt_x i0, hsqrt_x i1]; simp [h01.symm]; norm_num
  have hM1y : lowMomentMp 1 y = 5 := by
    rw [lowMomentMp_one y, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : (∑ k ∈ Finset.univ.erase i0, Real.sqrt (y k)) = 0 :=
      Finset.sum_eq_zero (fun k hk ↦ by simp [hsqrt_y k, (Finset.mem_erase.mp hk).1])
    rw [hrest, hsqrt_y i0]; simp
  have hM2x : lowMomentMp 2 x = 74 := by
    rw [lowMomentMp_two_eq_poly hx_nn, ← lowMomentMp_one x, hM1x, hsum_x]; norm_num
  have hM2y : lowMomentMp 2 y = 50 := by
    rw [lowMomentMp_two_eq_poly hy_nn, ← lowMomentMp_one y, hM1y, hsum_y]; norm_num
  have hM3x : lowMomentMp 3 x = 1050 := by
    rw [lowMomentMp_three_eq_poly hx_nn, ← lowMomentMp_one x, hM1x, hsum_x]
    have h3 : (∑ k : Fin n, (Real.sqrt (x k)) ^ 3) = 91 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
      have hrest : (∑ k ∈ (Finset.univ.erase i0).erase i1, (Real.sqrt (x k)) ^ 3) = 0 :=
        Finset.sum_eq_zero (fun k hk ↦ by
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hsqrt_x k, hk0, hk1])
      rw [hrest, hsqrt_x i0, hsqrt_x i1]; simp [h01.symm]; norm_num
    rw [h3]; norm_num
  have hM3y : lowMomentMp 3 y = 750 := by
    rw [lowMomentMp_three_eq_poly hy_nn, ← lowMomentMp_one y, hM1y, hsum_y]
    have h3 : (∑ k : Fin n, (Real.sqrt (y k)) ^ 3) = 125 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest : (∑ k ∈ Finset.univ.erase i0, (Real.sqrt (y k)) ^ 3) = 0 :=
        Finset.sum_eq_zero (fun k hk ↦ by simp [hsqrt_y k, (Finset.mem_erase.mp hk).1])
      rw [hrest, hsqrt_y i0]; simp; norm_num
    rw [h3]; norm_num
  interval_cases ℓ
  · rw [expRemainderFk_zero_eq x, expRemainderFk_zero_eq y, hPx, hPy] at hle; linarith
  · rw [expRemainderFk_one_eq x, expRemainderFk_one_eq y, hPx, hPy, hM1x, hM1y] at hle
    linarith
  · rw [expRemainderFk_two_eq x, expRemainderFk_two_eq y, hPx, hPy, hM1x, hM1y, hM2x,
      hM2y] at hle
    linarith
  · rw [expRemainderFk_three_eq x, expRemainderFk_three_eq y, hPx, hPy, hM1x, hM1y, hM2x,
      hM2y, hM3x, hM3y] at hle
    linarith

/-! ### 4. Theorem 5: regimes `(-1, 0)` and `[0, 4]` -/

/-- **Theorem 5 (negative-exponent regime, )**: for `-1 < p < 0`, `M_p` is
Schur-convex on `{x : Fin n → ℝ | ∀ k, 0 ≤ x k}`. -/
theorem isSchurConvexOn_lowMomentMp_neg {n : ℕ} {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p) := by
  rw [TauCeti.isSchurConvexOn_iff]
  intro x hx y hy hxy
  by_cases hne : ∃ j, 0 < x j
  · have hne_y : ∃ j, 0 < y j := by
      by_contra hno
      push Not at hno
      have hy0 : ∀ j, y j = 0 := fun j ↦ le_antisymm (hno j) (hy j)
      have hsum_y : ∑ j : Fin n, y j = 0 := Finset.sum_eq_zero (fun j _ ↦ hy0 j)
      have hsum_x : ∑ j : Fin n, x j = 0 := hxy.sum_eq.trans hsum_y
      rcases hne with ⟨j₀, hj₀⟩
      have hpos : 0 < ∑ j : Fin n, x j :=
        lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ j₀))
      linarith
    rw [lowMomentMp_neg_eq_integral_laplaceProdP hp1 hp0 hne,
      lowMomentMp_neg_eq_integral_laplaceProdP hp1 hp0 hne_y]
    have hG_inv : 0 < (Real.Gamma (-p))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
    refine mul_le_mul_of_nonneg_left ?_ hG_inv.le
    refine setIntegral_mono_on (integrableOn_rpow_mul_laplaceProdP hp1 hp0 hne)
      (integrableOn_rpow_mul_laplaceProdP hp1 hp0 hne_y) measurableSet_Ioi (fun t ht ↦ ?_)
    have hsmul : TauCeti.MajorizedBy (fun j ↦ t ^ 2 * x j) (fun j ↦ t ^ 2 * y j) :=
      hxy.smul (t ^ 2)
    have hP_le := (TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_laplaceProdP (n := n)))
      (fun j ↦ mul_nonneg (sq_nonneg t) (hx j)) (fun j ↦ mul_nonneg (sq_nonneg t) (hy j)) hsmul
    exact mul_le_mul_of_nonneg_left hP_le (rpow_nonneg ht.le _)
  · push Not at hne
    have hx0 : ∀ j, x j = 0 := fun j ↦ le_antisymm (hne j) (hx j)
    have hsum_y : ∑ j : Fin n, y j = 0 :=
      hxy.sum_eq.symm.trans (Finset.sum_eq_zero (fun j _ ↦ hx0 j))
    have hy0 : ∀ j, y j = 0 := fun j ↦ by
      have hle : y j ≤ ∑ k : Fin n, y k :=
        Finset.single_le_sum (fun k _ ↦ hy k) (Finset.mem_univ j)
      linarith [hy j]
    have heq : x = y := funext (fun j ↦ by rw [hx0 j, hy0 j])
    rw [heq]

private theorem isSchurConcaveOn_lowMomentMp_open {n k : ℕ} (hk : k ≤ 3) {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ j, 0 ≤ x j} (lowMomentMp p) := by
  rw [TauCeti.isSchurConcaveOn_iff]
  intro x hx y hy hxy
  rw [lowMomentMp_eq_integral_expRemainderFk hkp hpk x,
    lowMomentMp_eq_integral_expRemainderFk hkp hpk y]
  have hC_inv : 0 < (integralConstCp k p)⁻¹ := inv_pos.mpr (integralConstCp_pos hkp hpk)
  refine mul_le_mul_of_nonneg_left ?_ hC_inv.le
  refine setIntegral_mono_on (integrableOn_expRemainderFk_mul_rpow hkp hpk y)
    (integrableOn_expRemainderFk_mul_rpow hkp hpk x) measurableSet_Ioi (fun t ht ↦ ?_)
  have hsmul : TauCeti.MajorizedBy (fun j ↦ t ^ 2 * x j) (fun j ↦ t ^ 2 * y j) :=
    hxy.smul (t ^ 2)
  have hF_le := (TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_expRemainderFk (n := n) hk))
    (fun j ↦ mul_nonneg (sq_nonneg t) (hx j)) (fun j ↦ mul_nonneg (sq_nonneg t) (hy j)) hsmul
  exact mul_le_mul_of_nonneg_right hF_le (rpow_nonneg ht.le _)

/-- **Theorem 5 (nonnegative-exponent regime, )**: for `0 ≤ p ≤ 4`, `M_p` is
Schur-concave on `{x : Fin n → ℝ | ∀ k, 0 ≤ x k}`. -/
theorem isSchurConcaveOn_lowMomentMp {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp4 : p ≤ 4) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · have hconst : lowMomentMp (n := n) 0 = fun _ ↦ 1 := funext lowMomentMp_zero_exponent
    rw [hconst]
    exact TauCeti.isSchurConcaveOn_const _ 1
  · have hinterval : ∃ k : ℕ, k ≤ 3 ∧ (k : ℝ) < p ∧ p ≤ (k : ℝ) + 1 := by
      by_cases h1 : p ≤ 1
      · exact ⟨0, by omega, by simpa using hp_pos, by simpa using h1⟩
      · by_cases h2 : p ≤ 2
        · exact ⟨1, by omega, by push_cast; linarith, by push_cast; linarith⟩
        · by_cases h3 : p ≤ 3
          · exact ⟨2, by omega, by push_cast; linarith, by push_cast; linarith⟩
          · exact ⟨3, by omega, by push_cast; linarith, by push_cast; linarith⟩
    rcases hinterval with ⟨k, hk, hkp, hpk⟩
    rcases hpk.eq_or_lt with rfl | hlt
    · rw [TauCeti.isSchurConcaveOn_iff]
      intro x hx y hy hxy
      let seq : ℕ → ℝ := fun m ↦ ((k : ℝ) + 1) - 1 / ((m : ℝ) + 2)
      have hseq_tendsto : Tendsto seq atTop (𝓝 ((k : ℝ) + 1)) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
          have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h3 := h2.comp (tendsto_add_atTop_nat 1)
          refine h3.congr (fun m ↦ ?_)
          dsimp only [Function.comp_apply]
          push_cast; ring_nf
        simpa only [sub_zero] using tendsto_const_nhds.sub h1
      have hseq_pos : ∀ m : ℕ, 0 < seq m := fun m ↦ by
        dsimp only [seq]
        have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk1_mem : ((k : ℝ) + 1) ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
      have hMx : Tendsto (fun m ↦ lowMomentMp (seq m) x) atTop (𝓝 (lowMomentMp ((k : ℝ) + 1) x)) :=
        ((continuousOn_lowMomentMp_exponent_Ioi hx) ((k : ℝ) + 1) hk1_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
            (Filter.Eventually.of_forall hseq_pos))
      have hMy : Tendsto (fun m ↦ lowMomentMp (seq m) y) atTop (𝓝 (lowMomentMp ((k : ℝ) + 1) y)) :=
        ((continuousOn_lowMomentMp_exponent_Ioi hy) ((k : ℝ) + 1) hk1_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
            (Filter.Eventually.of_forall hseq_pos))
      refine le_of_tendsto_of_tendsto hMy hMx (Filter.Eventually.of_forall (fun m ↦ ?_))
      have h1 : (k : ℝ) < seq m := by
        dsimp only [seq]
        have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      have h2 : seq m < (k : ℝ) + 1 := by
        dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
      exact (TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_lowMomentMp_open hk h1 h2))
        hx hy hxy
    · exact isSchurConcaveOn_lowMomentMp_open hk hkp hlt

end Papers.arxiv_2602_03058

end
