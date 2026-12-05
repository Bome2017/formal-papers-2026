module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_17186.Defs
public import Papers.arxiv_2605_17186.Models
public import Papers.arxiv_2605_17186.MultitypeClosure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Nat.Choose.Basic

/-!
# Multi-Type Finite-Window Closure, Cyclic BDI Verification, and Complexity Scaling

Formalizes the multivariate finite-window truncation closure (`sec:scalar_multitype`), cyclic
birth-death-immigration (`cyclicBDIMultitype`, `app:bdi_multitype`) verification, and multi-type /
Kronecker–Strang complexity scaling bounds (`prop:complexity`, `app:proof_complexity`) from
`arXiv:2605.17186`.
-/

public section

namespace Papers.arxiv_2605_17186

/-! ### 3. Finite-Window Closure, Truncation Invariance, and Cyclic BDI Verification -/

section WindowAndCyclicBDI

private lemma finsupp_single_add_tsub {K : ℕ} {m n : Fin K →₀ ℕ} {i : Fin K}
    (h1 : 1 ≤ n i) (h2 : n ≤ Finsupp.single i 1 + m) :
    Finsupp.single i 1 + m - n + (n - Finsupp.single i 1) = m := by
  ext k; have hk := h2 k; by_cases hik : k = i
  · subst hik; simp at hk ⊢; omega
  · simp [hik] at hk ⊢; omega

private lemma finsupp_le_add_single_iff {K : ℕ} {m n : Fin K →₀ ℕ} {i : Fin K}
    (h1 : 1 ≤ n i) : n ≤ m + Finsupp.single i 1 ↔ n - Finsupp.single i 1 ≤ m := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ <;> have hk := h k <;> by_cases hik : k = i
  · subst hik; simp at hk ⊢; omega
  · simp [hik] at hk ⊢; omega
  · subst hik; simp at hk ⊢; omega
  · simp [hik] at hk ⊢; omega

private lemma finsupp_add_sub_single_eq_sub {K : ℕ} {m n : Fin K →₀ ℕ} {i : Fin K}
    (h1 : 1 ≤ n i) : m + Finsupp.single i 1 - n = m - (n - Finsupp.single i 1) := by
  ext k; by_cases hik : k = i
  · subst hik; simp; omega
  · simp [hik]

/-- Componentwise box `{0, ..., N}^K` as a `Finset (Fin K →₀ ℕ)`. -/
noncomputable def multitypeWindow (K N : ℕ) : Finset (Fin K →₀ ℕ) :=
  ((Finset.univ : Finset (Fin K)).pi fun _ ↦ Finset.range (N + 1)).image
    fun f ↦ Finsupp.equivFunOnFinite.symm fun i ↦ f i (Finset.mem_univ i)

/-- Membership criterion for `multitypeWindow K N`. -/
theorem mem_multitypeWindow_iff {K N : ℕ} {m : Fin K →₀ ℕ} :
    m ∈ multitypeWindow K N ↔ ∀ i : Fin K, m i ≤ N := by
  classical
  simp only [multitypeWindow, Finset.mem_image, Finset.mem_pi, Finset.mem_univ,
    Finset.mem_range, forall_true_left]
  exact ⟨fun ⟨f, hf, hfeq⟩ i ↦ hfeq ▸ Nat.lt_succ_iff.mp (hf i),
    fun hm ↦ ⟨fun i _ ↦ m i, fun i ↦ Nat.lt_succ_of_le (hm i), by ext i; simp⟩⟩

/-- `multitypeWindow K N` is a lower set in the componentwise order on `Fin K →₀ ℕ`. -/
theorem multitypeWindow_isLowerSet (K N : ℕ) :
    IsLowerSet (multitypeWindow K N : Set (Fin K →₀ ℕ)) := fun _ _ hnm hm ↦
  mem_multitypeWindow_iff.mpr fun i ↦ (hnm i).trans (mem_multitypeWindow_iff.mp hm i)

/-- Joint dimension `|(multitypeWindow K N)| = (N + 1) ^ K`. -/
theorem card_multitypeWindow (K N : ℕ) : (multitypeWindow K N).card = (N + 1) ^ K := by
  classical
  rw [multitypeWindow, Finset.card_image_of_injective _ (fun f g h ↦ by
    ext i hi; simpa using congrArg (fun x : Fin K →₀ ℕ ↦ x i) h)]
  simp [Finset.card_pi]

/-- Coordinatewise dependency of `[z^k](f * g)` on multi-indices `m ≤ k`. -/
theorem coeff_mvPowerSeries_mul_congr_of_le {K : ℕ} {f₁ f₂ g₁ g₂ : MvPowerSeries (Fin K) ℝ}
    {k : Fin K →₀ ℕ} (hf : ∀ m ≤ k, MvPowerSeries.coeff m f₁ = MvPowerSeries.coeff m f₂)
    (hg : ∀ m ≤ k, MvPowerSeries.coeff m g₁ = MvPowerSeries.coeff m g₂) :
    MvPowerSeries.coeff k (f₁ * g₁) = MvPowerSeries.coeff k (f₂ * g₂) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hf p.1 (hp ▸ le_self_add), hg p.2 (hp ▸ le_add_self)]

/-- Coordinatewise dependency of powers in `MvPowerSeries (Fin K) ℝ`. -/
theorem coeff_mvPowerSeries_pow_congr_of_le {K : ℕ} {f₁ f₂ : MvPowerSeries (Fin K) ℝ}
    {k : Fin K →₀ ℕ} (hf : ∀ m ≤ k, MvPowerSeries.coeff m f₁ = MvPowerSeries.coeff m f₂)
    (d : ℕ) : MvPowerSeries.coeff k (f₁ ^ d) = MvPowerSeries.coeff k (f₂ ^ d) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mvPowerSeries_mul_congr_of_le (fun m hm ↦ ih fun n hn ↦ hf n (hn.trans hm)) hf

/-- Multivariate window truncation invariance (`L263`) on `multitypeWindow K N`. -/
theorem truncFinset_multitypeWindow_mul {K N : ℕ} (f g : MvPowerSeries (Fin K) ℝ) :
    MvPowerSeries.truncFinset ℝ (multitypeWindow K N)
      ((MvPowerSeries.truncFinset ℝ (multitypeWindow K N) f : MvPowerSeries (Fin K) ℝ) *
        (MvPowerSeries.truncFinset ℝ (multitypeWindow K N) g : MvPowerSeries (Fin K) ℝ)) =
      MvPowerSeries.truncFinset ℝ (multitypeWindow K N) (f * g) := by
  ext k; by_cases hk : k ∈ multitypeWindow K N
  · rw [MvPowerSeries.coeff_truncFinset_of_mem _ hk, MvPowerSeries.coeff_truncFinset_of_mem _ hk,
      ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe,
      MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul
        (multitypeWindow_isLowerSet K N) f g hk]
  · rw [MvPowerSeries.coeff_truncFinset_eq_zero _ hk, MvPowerSeries.coeff_truncFinset_eq_zero _ hk]

/-- Multi-index coefficient ODE right-hand side `[z^n] A_i(Φ(z))` for type `i`. -/
noncomputable def multitypeCoeffRhsPhi {K : ℕ} (G : MultitypeLinearRate K) (i : Fin K)
    (n : Fin K →₀ ℕ) (φ : Fin K → (Fin K →₀ ℕ) → ℝ) : ℝ :=
  MvPowerSeries.coeff n (MvPolynomial.eval₂ (MvPowerSeries.C (σ := Fin K) (R := ℝ))
    (fun j ↦ (show MvPowerSeries (Fin K) ℝ from φ j)) (G.polyA i))

/-- Definitional expansion of `multitypeCoeffRhsPhi`. -/
theorem multitypeCoeffRhsPhi_def {K : ℕ} (G : MultitypeLinearRate K) (i : Fin K)
    (n : Fin K →₀ ℕ) (φ : Fin K → (Fin K →₀ ℕ) → ℝ) :
    multitypeCoeffRhsPhi G i n φ = MvPowerSeries.coeff n
      (MvPolynomial.eval₂ (MvPowerSeries.C (σ := Fin K) (R := ℝ))
        (fun j ↦ (show MvPowerSeries (Fin K) ℝ from φ j)) (G.polyA i)) := (rfl)

/-- Multi-index multiplier ODE right-hand side `[z^n] (B(Φ(z)) K(z))`. -/
noncomputable def multitypeCoeffRhsKappa {K : ℕ} (G : MultitypeLinearRate K)
    (n : Fin K →₀ ℕ) (φ : Fin K → (Fin K →₀ ℕ) → ℝ) (κ : (Fin K →₀ ℕ) → ℝ) : ℝ :=
  MvPowerSeries.coeff n (MvPolynomial.eval₂ (MvPowerSeries.C (σ := Fin K) (R := ℝ))
    (fun j ↦ (show MvPowerSeries (Fin K) ℝ from φ j)) G.polyB *
    (show MvPowerSeries (Fin K) ℝ from κ))

/-- Definitional expansion of `multitypeCoeffRhsKappa`. -/
theorem multitypeCoeffRhsKappa_def {K : ℕ} (G : MultitypeLinearRate K)
    (n : Fin K →₀ ℕ) (φ : Fin K → (Fin K →₀ ℕ) → ℝ) (κ : (Fin K →₀ ℕ) → ℝ) :
    multitypeCoeffRhsKappa G n φ κ = MvPowerSeries.coeff n
      (MvPolynomial.eval₂ (MvPowerSeries.C (σ := Fin K) (R := ℝ))
        (fun j ↦ (show MvPowerSeries (Fin K) ℝ from φ j)) G.polyB *
        (show MvPowerSeries (Fin K) ℝ from κ)) := (rfl)

private lemma coeff_eval₂_congr_of_le {K : ℕ} (P : MvPolynomial (Fin K) ℝ)
    {φ₁ φ₂ : Fin K → MvPowerSeries (Fin K) ℝ} {n : Fin K →₀ ℕ}
    (h : ∀ j : Fin K, ∀ m ≤ n, MvPowerSeries.coeff m (φ₁ j) = MvPowerSeries.coeff m (φ₂ j)) :
    MvPowerSeries.coeff n (MvPolynomial.eval₂ (MvPowerSeries.C (σ := Fin K) (R := ℝ)) φ₁ P) =
      MvPowerSeries.coeff n
        (MvPolynomial.eval₂ (MvPowerSeries.C (σ := Fin K) (R := ℝ)) φ₂ P) := by
  classical
  induction P using MvPolynomial.induction_on generalizing n with
  | C a => simp
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, map_add]; rw [hp h, hq h]
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact coeff_mvPowerSeries_mul_congr_of_le
      (fun m hm ↦ hp fun l k hk ↦ h l k (hk.trans hm)) (h j)

/-- Lower-triangular dependency of `multitypeCoeffRhsPhi G i n φ` on `{φ j k | k ≤ n}`. -/
theorem multitypeCoeffRhsPhi_congr {K : ℕ} (G : MultitypeLinearRate K) (i : Fin K)
    {n : Fin K →₀ ℕ} {φ₁ φ₂ : Fin K → (Fin K →₀ ℕ) → ℝ}
    (h : ∀ j : Fin K, ∀ m ≤ n, φ₁ j m = φ₂ j m) :
    multitypeCoeffRhsPhi G i n φ₁ = multitypeCoeffRhsPhi G i n φ₂ :=
  coeff_eval₂_congr_of_le (G.polyA i) h

/-- Lower-triangular dependency of `multitypeCoeffRhsKappa G n φ κ` on `{φ j k, κ k | k ≤ n}`. -/
theorem multitypeCoeffRhsKappa_congr {K : ℕ} (G : MultitypeLinearRate K)
    {n : Fin K →₀ ℕ} {φ₁ φ₂ : Fin K → (Fin K →₀ ℕ) → ℝ} {κ₁ κ₂ : (Fin K →₀ ℕ) → ℝ}
    (hφ : ∀ j : Fin K, ∀ m ≤ n, φ₁ j m = φ₂ j m) (hκ : ∀ m ≤ n, κ₁ m = κ₂ m) :
    multitypeCoeffRhsKappa G n φ₁ κ₁ = multitypeCoeffRhsKappa G n φ₂ κ₂ :=
  coeff_mvPowerSeries_mul_congr_of_le (fun _ hm ↦
    coeff_eval₂_congr_of_le G.polyB fun j k hk ↦ hφ j k (hk.trans hm)) hκ

/-- Conservative Markov linear-rate condition on a `K`-type hierarchy `G`. -/
def IsMarkovMultitypeLinearRate {K : ℕ} (G : MultitypeLinearRate K) : Prop :=
  (∀ i : Fin K, (∀ d : Fin K →₀ ℕ, d ≠ Finsupp.single i 1 → 0 ≤ (G.polyA i).coeff d) ∧
    (G.polyA i).eval 1 = 0) ∧
  (∀ d : Fin K →₀ ℕ, d ≠ 0 → 0 ≤ G.polyB.coeff d) ∧ G.polyB.eval 1 = 0

/-- Definitional expansion of `IsMarkovMultitypeLinearRate`. -/
theorem isMarkovMultitypeLinearRate_def {K : ℕ} (G : MultitypeLinearRate K) :
    IsMarkovMultitypeLinearRate G =
      ((∀ i : Fin K, (∀ d : Fin K →₀ ℕ, d ≠ Finsupp.single i 1 → 0 ≤ (G.polyA i).coeff d) ∧
        (G.polyA i).eval 1 = 0) ∧
       (∀ d : Fin K →₀ ℕ, d ≠ 0 → 0 ≤ G.polyB.coeff d) ∧ G.polyB.eval 1 = 0) := (rfl)

/-- Characterization of `IsMarkovMultitypeLinearRate`. -/
@[simp, grind =] theorem isMarkovMultitypeLinearRate_iff {K : ℕ} (G : MultitypeLinearRate K) :
    IsMarkovMultitypeLinearRate G ↔
      (∀ i : Fin K, (∀ d : Fin K →₀ ℕ, d ≠ Finsupp.single i 1 → 0 ≤ (G.polyA i).coeff d) ∧
        (G.polyA i).eval 1 = 0) ∧
      (∀ d : Fin K →₀ ℕ, d ≠ 0 → 0 ≤ G.polyB.coeff d) ∧ G.polyB.eval 1 = 0 := (Iff.rfl)

/-- Under `IsMarkovMultitypeLinearRate G`, all off-diagonal entries `L_{m, n}` are nonnegative. -/
theorem isNonnegOffDiag_of_isMarkovMultitypeLinearRate {K : ℕ} {G : MultitypeLinearRate K}
    (hM : IsMarkovMultitypeLinearRate G) {m n : Fin K →₀ ℕ} (hne : m ≠ n) :
    0 ≤ multitypeLinearRateOp G m n := by
  rw [multitypeLinearRateOp_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) ?_
  · split_ifs with h
    · have hne_single : m + Finsupp.single i 1 - n ≠ Finsupp.single i 1 := fun heq ↦ by
        have hadd := congrArg (· + n) heq
        rw [tsub_add_cancel_of_le h.2, add_comm (Finsupp.single i 1) n] at hadd
        exact hne (add_right_cancel hadd)
      exact mul_nonneg (Nat.cast_nonneg _) ((hM.1 i).1 _ hne_single)
    · exact le_rfl
  · split_ifs with h
    · refine hM.2.1 (m - n) fun heq ↦ hne (le_antisymm ?_ h)
      intro k; have hk := congr($heq k)
      simp only [Finsupp.tsub_apply, Finsupp.coe_zero, Pi.zero_apply] at hk; omega
    · exact le_rfl

private lemma sum_window_shift_coeff {K M : ℕ} (P : MvPolynomial (Fin K) ℝ) (a : Fin K →₀ ℕ)
    (ha : ∀ d ∈ P.support, a + d ∈ multitypeWindow K M) :
    (∑ m ∈ multitypeWindow K M, if a ≤ m then P.coeff (m - a) else 0) = P.eval 1 := by
  classical
  have hsub : P.support.image (a + ·) ⊆ multitypeWindow K M := fun m hm ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm; exact ha d hd
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro m _ hnot; split_ifs with ham
    · by_contra hne; exact hnot (Finset.mem_image.mpr
        ⟨m - a, MvPolynomial.mem_support_iff.mpr hne, add_tsub_cancel_of_le ham⟩)
    · rfl
  · rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ add_left_cancel h), MvPolynomial.eval_eq]
    exact Finset.sum_congr rfl fun d _ ↦ by simp

/-- Under `IsMarkovMultitypeLinearRate G`, every column of `multitypeLinearRateOp G` has finite
support inside a box `multitypeWindow K M` and zero column sum. -/
theorem isConservativeColumnSum_of_isMarkovMultitypeLinearRate {K : ℕ}
    {G : MultitypeLinearRate K} (hM : IsMarkovMultitypeLinearRate G) (n : Fin K →₀ ℕ) :
    ∃ M : ℕ, (∀ m, m ∉ multitypeWindow K M → multitypeLinearRateOp G m n = 0) ∧
      ∑ m ∈ multitypeWindow K M, multitypeLinearRateOp G m n = 0 := by
  let degSum : (Fin K →₀ ℕ) → ℕ := fun d ↦ ∑ j : Fin K, d j
  let M : ℕ := degSum n + G.polyB.support.sup degSum + ∑ i : Fin K, (G.polyA i).support.sup degSum
  have hbox (a : Fin K →₀ ℕ) (ha : ∀ j, a j ≤ n j) {P : MvPolynomial (Fin K) ℝ}
      (hP : P.support.sup degSum ≤ M - degSum n) :
      ∀ d ∈ P.support, a + d ∈ multitypeWindow K M := fun d hd ↦
    mem_multitypeWindow_iff.mpr fun j ↦ by
      have h1 := Finset.single_le_sum (fun k _ ↦ Nat.zero_le (n k)) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (fun k _ ↦ Nat.zero_le (d k)) (Finset.mem_univ j)
      have h3 := Finset.le_sup (f := degSum) hd; have h4 := ha j
      have h5 : P.support.sup degSum + degSum n ≤ M := Nat.add_le_of_le_sub (by dsimp [M]; omega) hP
      simp only [Finsupp.add_apply]; dsimp [degSum] at h1 h2 h3 h5; omega
  have hB_mem := hbox (P := G.polyB) n (fun _ ↦ le_rfl) (by dsimp [M]; omega)
  have hA_mem (i : Fin K) := hbox (P := G.polyA i) (n - Finsupp.single i 1)
    (fun j ↦ by simp only [Finsupp.tsub_apply]; omega)
    (Nat.le_trans (Finset.single_le_sum (fun l _ ↦ Nat.zero_le ((G.polyA l).support.sup degSum))
      (Finset.mem_univ i)) (by dsimp [M]; omega))
  refine ⟨M, fun m hm ↦ ?_, ?_⟩
  · rw [mem_multitypeWindow_iff] at hm; push Not at hm; rcases hm with ⟨j, hj⟩
    rw [multitypeLinearRateOp_def]
    have hB0 : (if n ≤ m then G.polyB.coeff (m - n) else 0) = 0 := by
      split_ifs with hnm
      · by_contra hne
        have hm' := (mem_multitypeWindow_iff.mp (hB_mem _ (MvPolynomial.mem_support_iff.mpr hne))) j
        rw [Finsupp.add_apply, Finsupp.tsub_apply, add_tsub_cancel_of_le (hnm j)] at hm'; omega
      · rfl
    have hA0 (i : Fin K) : (if 1 ≤ n i ∧ n ≤ m + Finsupp.single i 1 then
        (n i : ℝ) * (G.polyA i).coeff (m + Finsupp.single i 1 - n) else 0) = 0 := by
      split_ifs with h
      · by_contra hne
        have hm' := (mem_multitypeWindow_iff.mp
          (hA_mem i _ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))) j
        have h2' : n ≤ Finsupp.single i 1 + m := by
          have hr := h.2; rwa [add_comm] at hr
        have hm_eq : (n - Finsupp.single i 1) + (m + Finsupp.single i 1 - n) = m := by
          rw [add_comm, show m + Finsupp.single i 1 = Finsupp.single i 1 + m from add_comm _ _]
          exact finsupp_single_add_tsub h.1 h2'
        rw [hm_eq] at hm'; omega
      · rfl
    simp [hA0, hB0]
  · simp_rw [multitypeLinearRateOp_def, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    have hsumB : (∑ m ∈ multitypeWindow K M, if n ≤ m then G.polyB.coeff (m - n) else 0) = 0 := by
      rw [sum_window_shift_coeff G.polyB n hB_mem, hM.2.2]
    have hsumA (i : Fin K) : (∑ m ∈ multitypeWindow K M,
        if 1 ≤ n i ∧ n ≤ m + Finsupp.single i 1 then
          (n i : ℝ) * (G.polyA i).coeff (m + Finsupp.single i 1 - n) else 0) = 0 := by
      by_cases hni : 1 ≤ n i
      · have hcongr : (∑ m ∈ multitypeWindow K M,
            if 1 ≤ n i ∧ n ≤ m + Finsupp.single i 1 then
              (n i : ℝ) * (G.polyA i).coeff (m + Finsupp.single i 1 - n) else 0) =
            (n i : ℝ) * ∑ m ∈ multitypeWindow K M, if n - Finsupp.single i 1 ≤ m then
                (G.polyA i).coeff (m - (n - Finsupp.single i 1)) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [hni, true_and, finsupp_le_add_single_iff, finsupp_add_sub_single_eq_sub hni]
          split_ifs <;> ring
        rw [hcongr, sum_window_shift_coeff (G.polyA i) (n - Finsupp.single i 1) (hA_mem i),
          (hM.1 i).2, mul_zero]
      · exact Finset.sum_eq_zero fun m _ ↦ by simp [hni]
    simp [hsumA, hsumB]

/-- Evaluation at `1` vanishes for every `polyA i` of `cyclicBDIMultitype`. -/
@[grind =] theorem cyclicBDIMultitype_polyA_eval_one {K : ℕ} (hK : 0 < K)
    (lam mu alpha nu : Fin K → ℝ) (i : Fin K) :
    ((cyclicBDIMultitype hK lam mu alpha nu).polyA i).eval 1 = 0 := by
  rw [cyclicBDIMultitype_polyA]
  simp [MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_mul]; ring

/-- Evaluation at `1` vanishes for `polyB` of `cyclicBDIMultitype`. -/
@[grind =] theorem cyclicBDIMultitype_polyB_eval_one {K : ℕ} (hK : 0 < K)
    (lam mu alpha nu : Fin K → ℝ) :
    (cyclicBDIMultitype hK lam mu alpha nu).polyB.eval 1 = 0 := by
  rw [cyclicBDIMultitype_polyB]; simp [MvPolynomial.eval_mul, MvPolynomial.eval_sub]

/-- `cyclicBDIMultitype` satisfies `IsMarkovMultitypeLinearRate` whenever rates are
nonnegative. -/
theorem isMarkovMultitypeLinearRate_cyclicBDI {K : ℕ} (hK : 0 < K)
    {lam mu alpha nu : Fin K → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i)
    (halpha : ∀ i, 0 ≤ alpha i) (hnu : ∀ i, 0 ≤ nu i) :
    IsMarkovMultitypeLinearRate (cyclicBDIMultitype hK lam mu alpha nu) := by
  rw [isMarkovMultitypeLinearRate_iff]
  refine ⟨fun i ↦ ⟨fun d hd ↦ ?_, cyclicBDIMultitype_polyA_eval_one hK lam mu alpha nu i⟩,
    fun d hd ↦ ?_, cyclicBDIMultitype_polyB_eval_one hK lam mu alpha nu⟩
  · rw [cyclicBDIMultitype_polyA]
    let j : Fin K := ⟨((i : ℕ) + 1) % K, Nat.mod_lt _ hK⟩
    have hexpr : MvPolynomial.C (mu i) -
        MvPolynomial.C (lam i + mu i + alpha i) * MvPolynomial.X i +
        MvPolynomial.C (lam i) * MvPolynomial.X i ^ 2 +
        MvPolynomial.C (alpha i) * MvPolynomial.X i * MvPolynomial.X j =
        MvPolynomial.monomial 0 (mu i) -
          MvPolynomial.monomial (Finsupp.single i 1) (lam i + mu i + alpha i) +
          MvPolynomial.monomial (Finsupp.single i 2) (lam i) +
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) (alpha i) := by
      simp only [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_pow, zero_add, mul_one, one_pow, Finsupp.smul_single, smul_eq_mul]
    rw [hexpr, ← MvPolynomial.lcoeff_apply]
    simp only [map_add, map_sub, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    have h1 := hmu i; have h2 := hlam i; have h3 := halpha i
    split_ifs <;> first | exact absurd ‹Finsupp.single i 1 = d›.symm hd | linarith
  · rw [cyclicBDIMultitype_polyB, MvPolynomial.coeff_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hexpr : MvPolynomial.C (nu i) * (MvPolynomial.X i - 1) =
        MvPolynomial.monomial (Finsupp.single i 1) (nu i) - MvPolynomial.monomial 0 (nu i) := by
      rw [mul_sub, mul_one, MvPolynomial.C_apply, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
    rw [hexpr, ← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> first | exact absurd ‹0 = d›.symm hd | linarith [hnu i]

/-- `cyclicBDIMultitype` has nonnegative off-diagonal transition rates. -/
theorem nonnegOffDiag_cyclicBDI {K : ℕ} (hK : 0 < K) {lam mu alpha nu : Fin K → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (halpha : ∀ i, 0 ≤ alpha i)
    (hnu : ∀ i, 0 ≤ nu i) {m n : Fin K →₀ ℕ} (hne : m ≠ n) :
    0 ≤ multitypeLinearRateOp (cyclicBDIMultitype hK lam mu alpha nu) m n :=
  isNonnegOffDiag_of_isMarkovMultitypeLinearRate
    (isMarkovMultitypeLinearRate_cyclicBDI hK hlam hmu halpha hnu) hne

/-- `cyclicBDIMultitype` has finitely supported columns with zero column sum. -/
theorem conservativeColumnSum_cyclicBDI {K : ℕ} (hK : 0 < K) {lam mu alpha nu : Fin K → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (halpha : ∀ i, 0 ≤ alpha i)
    (hnu : ∀ i, 0 ≤ nu i) (n : Fin K →₀ ℕ) :
    ∃ M : ℕ, (∀ m, m ∉ multitypeWindow K M →
        multitypeLinearRateOp (cyclicBDIMultitype hK lam mu alpha nu) m n = 0) ∧
      ∑ m ∈ multitypeWindow K M,
        multitypeLinearRateOp (cyclicBDIMultitype hK lam mu alpha nu) m n = 0 :=
  isConservativeColumnSum_of_isMarkovMultitypeLinearRate
    (isMarkovMultitypeLinearRate_cyclicBDI hK hlam hmu halpha hnu) n

end WindowAndCyclicBDI

/-! ### 4. Multi-Type and Kronecker–Strang Complexity Scaling (`prop:complexity`) -/

section ComplexityBounds

private lemma two_mul_sum_range_add_one (N : ℕ) :
    2 * ∑ k ∈ Finset.range (N + 1), (k + 1) = (N + 1) * (N + 2) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Exact multivariate Cauchy-product multiply-add operation count (`app:proof_complexity` L810):
`∑_{k ∈ [0, N]^K} ∏_i (k_i + 1) = ((N + 1)(N + 2)/2)^K`. -/
theorem cauchyProductOpCount_piFinset (N K : ℕ) :
    ∑ k ∈ (Fintype.piFinset fun _ : Fin K ↦ Finset.range (N + 1)),
      ∏ i : Fin K, (k i + 1) = ((N + 1) * (N + 2) / 2) ^ K := by
  have hsum : ∑ k ∈ Finset.range (N + 1), (k + 1) = (N + 1) * (N + 2) / 2 :=
    (Nat.div_eq_of_eq_mul_right (by omega : 0 < 2) (two_mul_sum_range_add_one N).symm).symm
  rw [← Finset.sum_pow' (Finset.range (N + 1)) (fun a ↦ a + 1) K, hsum]

/-- Exact multivariate Cauchy-product multiply-add count over `multitypeWindow K N`. -/
theorem cauchyProductOpCount_multitypeWindow (N K : ℕ) :
    ∑ m ∈ multitypeWindow K N, ∏ i : Fin K, (m i + 1) = ((N + 1) * (N + 2) / 2) ^ K := by
  classical
  have h1 : (∑ m ∈ multitypeWindow K N, ∏ i : Fin K, (m i + 1)) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin K ↦ Finset.range (N + 1)), ∏ i : Fin K, (k i + 1) :=
    Finset.sum_bij' (fun m _ i ↦ m i) (fun k _ ↦ Finsupp.equivFunOnFinite.symm k)
      (fun _ hm ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_multitypeWindow_iff.mp hm) i)))
      (fun _ hk ↦ mem_multitypeWindow_iff.mpr fun i ↦ by
        simpa [Nat.lt_succ_iff] using Fintype.mem_piFinset.mp hk i)
      (fun _ _ ↦ by ext i; simp) (fun _ _ ↦ by ext i; simp) (fun _ _ ↦ by simp)
  exact h1.trans (cauchyProductOpCount_piFinset N K)

/-- Real-valued exact identity for `((N + 1) * (N + 2) / 2 : ℕ) ^ K`. -/
theorem natCast_cauchyProductOpCount (N K : ℕ) :
    ((((N + 1) * (N + 2) / 2 : ℕ) : ℝ) ^ K) = (((N + 1 : ℝ) * (N + 2)) / 2) ^ K := by
  congr 1
  have hdiv : 2 ∣ (N + 1) * (N + 2) := by
    rcases Nat.even_or_odd (N + 1) with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
      [exact dvd_mul_of_dvd_left ⟨r, by omega⟩ _; exact dvd_mul_of_dvd_right ⟨r + 1, by omega⟩ _]
  exact_mod_cast (Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0))

/-- Dense Padé scaling-and-squaring flop model `D^3 = (N + 1)^{3K}`. -/
def denseExpmFlops (N K : ℕ) : ℕ := (N + 1) ^ (3 * K)
/-- Definitional expansion of `denseExpmFlops`. -/
theorem denseExpmFlops_def (N K : ℕ) : denseExpmFlops N K = (N + 1) ^ (3 * K) := (rfl)

/-- Dense matrix-exponential storage model `D^2 = (N + 1)^{2K}`. -/
def denseExpmMemory (N K : ℕ) : ℕ := (N + 1) ^ (2 * K)
/-- Definitional expansion of `denseExpmMemory`. -/
theorem denseExpmMemory_def (N K : ℕ) : denseExpmMemory N K = (N + 1) ^ (2 * K) := (rfl)

/-- Multi-type closure exact flop count `S * K * ((N + 1)(N + 2)/2)^K`. -/
def multitypeClosureFlops (S N K : ℕ) : ℕ := S * K * ((N + 1) * (N + 2) / 2) ^ K
/-- Definitional expansion of `multitypeClosureFlops`. -/
theorem multitypeClosureFlops_def (S N K : ℕ) :
    multitypeClosureFlops S N K = S * K * ((N + 1) * (N + 2) / 2) ^ K := (rfl)

/-- Multi-type closure coefficient storage `K * (N + 1)^K`. -/
def multitypeClosureMemory (N K : ℕ) : ℕ := K * (N + 1) ^ K
/-- Definitional expansion of `multitypeClosureMemory`. -/
theorem multitypeClosureMemory_def (N K : ℕ) :
    multitypeClosureMemory N K = K * (N + 1) ^ K := (rfl)

/-- Kronecker–Strang flop model `K_s * K * (N + 1)^{K + 1}` over `K_s` splitting steps. -/
def kroneckerStrangFlops (Ks N K : ℕ) : ℕ := Ks * K * (N + 1) ^ (K + 1)
/-- Definitional expansion of `kroneckerStrangFlops`. -/
theorem kroneckerStrangFlops_def (Ks N K : ℕ) :
    kroneckerStrangFlops Ks N K = Ks * K * (N + 1) ^ (K + 1) := (rfl)

/-- Kronecker–Strang state storage `K * (N + 1)^K`. -/
def kroneckerStrangMemory (N K : ℕ) : ℕ := K * (N + 1) ^ K
/-- Definitional expansion of `kroneckerStrangMemory`. -/
theorem kroneckerStrangMemory_def (N K : ℕ) :
    kroneckerStrangMemory N K = K * (N + 1) ^ K := (rfl)

/-- Asymptotic flop ratio (`eq:multitype_complexity_ratio`):
`denseExpmFlops N K / (S * K * (N + 1)^{2K}) = (N + 1)^K / (S * K)`. -/
theorem denseExpmFlops_div_asymptoticClosureFlops {S : ℕ} (N : ℕ) {K : ℕ}
    (hS : S ≠ 0) (hK : K ≠ 0) :
    (denseExpmFlops N K : ℝ) / ((S * K * (N + 1) ^ (2 * K) : ℕ) : ℝ) =
      ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ) := by
  rw [denseExpmFlops_def]
  have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  have h3 : (N + 1 : ℝ) ^ (3 * K) = (N + 1 : ℝ) ^ K * (N + 1 : ℝ) ^ (2 * K) := by
    rw [← pow_add, show K + 2 * K = 3 * K by omega]
  push_cast; rw [h3]; field_simp

/-- Two-sided `Θ(S K (N + 1)^{2K})` envelope on the exact Cauchy-product flop count. -/
theorem multitypeClosureFlops_twoSided (S N K : ℕ) :
    ((S * K * (N + 1) ^ (2 * K) : ℕ) : ℝ) / (2 : ℝ) ^ K ≤ (multitypeClosureFlops S N K : ℝ) ∧
      (multitypeClosureFlops S N K : ℝ) ≤ ((S * K * (N + 1) ^ (2 * K) : ℕ) : ℝ) := by
  rw [multitypeClosureFlops_def]; push_cast; rw [natCast_cauchyProductOpCount]
  have h2K : (N + 1 : ℝ) ^ (2 * K) = ((N + 1 : ℝ) ^ 2) ^ K := by rw [← pow_mul, mul_comm]
  have hN : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hlow : (N + 1 : ℝ) ^ (2 * K) / (2 : ℝ) ^ K ≤ (((N + 1 : ℝ) * (N + 2)) / 2) ^ K := by
    rw [div_pow, h2K]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith) K) (by positivity)
  have hup : (((N + 1 : ℝ) * (N + 2)) / 2) ^ K ≤ (N + 1 : ℝ) ^ (2 * K) := by
    rw [h2K]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) K
  have hSK : (0 : ℝ) ≤ (S : ℝ) * (K : ℝ) := by positivity
  exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlow hSK,
    mul_le_mul_of_nonneg_left hup hSK⟩

/-- Exact Cauchy-product flop ratio identity (`app:proof_complexity`). -/
theorem denseExpmFlops_div_multitypeClosureFlops_eq {S : ℕ} (N : ℕ) {K : ℕ}
    (hS : S ≠ 0) (hK : K ≠ 0) :
    (denseExpmFlops N K : ℝ) / (multitypeClosureFlops S N K : ℝ) =
      (2 : ℝ) ^ K * ((N + 1) ^ (2 * K) : ℝ) / (((S * K : ℕ) : ℝ) * ((N + 2 : ℝ) ^ K)) := by
  rw [denseExpmFlops_def, multitypeClosureFlops_def]; push_cast
  rw [natCast_cauchyProductOpCount, div_pow, mul_pow]
  have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hN2 : (N + 2 : ℝ) ≠ 0 := by positivity
  have h3 : (N + 1 : ℝ) ^ (3 * K) = (N + 1 : ℝ) ^ K * (N + 1 : ℝ) ^ (2 * K) := by
    rw [← pow_add, show K + 2 * K = 3 * K by omega]
  rw [h3]; field_simp

/-- Lower and upper scaling bounds on the exact Cauchy-product flop ratio. -/
theorem denseExpmFlops_div_multitypeClosureFlops_bounds {S : ℕ} (N : ℕ) {K : ℕ}
    (hS : S ≠ 0) (hK : K ≠ 0) :
    (2 : ℝ) ^ K * ((N + 1) ^ K : ℝ) / (((S * K : ℕ) : ℝ) * ((N + 2 : ℝ) ^ K)) ≤
        (denseExpmFlops N K : ℝ) / (multitypeClosureFlops S N K : ℝ) ∧
      ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ) ≤
        (denseExpmFlops N K : ℝ) / (multitypeClosureFlops S N K : ℝ) ∧
      (denseExpmFlops N K : ℝ) / (multitypeClosureFlops S N K : ℝ) ≤
        (2 : ℝ) ^ K * ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ) := by
  rw [denseExpmFlops_div_multitypeClosureFlops_eq N hS hK]
  have hSK : (0 : ℝ) < ((S * K : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hS) (Nat.pos_of_ne_zero hK))
  have hN1K : (1 : ℝ) ≤ ((N + 1 : ℝ) ^ K) := by exact_mod_cast Nat.one_le_pow K (N + 1) (by omega)
  have h2K : ((N + 1 : ℝ) ^ (2 * K)) = ((N + 1 : ℝ) ^ K) * ((N + 1 : ℝ) ^ K) := by
    rw [← pow_add, show K + K = 2 * K by omega]
  have hN12 : (N + 2 : ℝ) ^ K ≤ (2 : ℝ) ^ K * ((N + 1 : ℝ) ^ K) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]) K
  have hN1_le_2 : ((N + 1 : ℝ) ^ K) ≤ (N + 2 : ℝ) ^ K :=
    pow_le_pow_left₀ (by positivity) (by linarith) K
  refine ⟨?_, ?_, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [h2K]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hN1K)
      (by positivity)
  · rw [div_le_div_iff₀ hSK (by positivity)]; push_cast; rw [h2K]
    calc (N + 1 : ℝ) ^ K * ((S : ℝ) * (K : ℝ) * (N + 2 : ℝ) ^ K)
        = ((S : ℝ) * (K : ℝ) * (N + 1 : ℝ) ^ K) * (N + 2 : ℝ) ^ K := by ring
      _ ≤ ((S : ℝ) * (K : ℝ) * (N + 1 : ℝ) ^ K) * ((2 : ℝ) ^ K * (N + 1 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_left hN12 (by positivity)
      _ = (2 : ℝ) ^ K * ((N + 1 : ℝ) ^ K * (N + 1 : ℝ) ^ K) * ((S : ℝ) * (K : ℝ)) := by ring
  · rw [div_le_div_iff₀ (by positivity) hSK]; push_cast; rw [h2K]
    calc (2 : ℝ) ^ K * ((N + 1 : ℝ) ^ K * (N + 1 : ℝ) ^ K) * ((S : ℝ) * (K : ℝ))
        = ((2 : ℝ) ^ K * (N + 1 : ℝ) ^ K * ((S : ℝ) * (K : ℝ))) * (N + 1 : ℝ) ^ K := by ring
      _ ≤ ((2 : ℝ) ^ K * (N + 1 : ℝ) ^ K * ((S : ℝ) * (K : ℝ))) * (N + 2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left hN1_le_2 (by positivity)
      _ = (2 : ℝ) ^ K * (N + 1 : ℝ) ^ K * ((S : ℝ) * (K : ℝ) * (N + 2 : ℝ) ^ K) := by ring

/-- Memory ratio `denseExpmMemory N K / multitypeClosureMemory N K = (N + 1)^K / K`. -/
theorem denseExpmMemory_div_multitypeClosureMemory (N : ℕ) {K : ℕ} (hK : K ≠ 0) :
    (denseExpmMemory N K : ℝ) / (multitypeClosureMemory N K : ℝ) =
      ((N + 1) ^ K : ℝ) / (K : ℝ) := by
  rw [denseExpmMemory_def, multitypeClosureMemory_def]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (N + 1 : ℝ) ^ (2 * K) = (N + 1 : ℝ) ^ K * (N + 1 : ℝ) ^ K := by
    rw [← pow_add, show K + K = 2 * K by omega]
  push_cast; rw [h2]; field_simp

/-- Kronecker–Strang flop ratio (`eq:kronstrang_complexity_ratio`, L464). -/
theorem denseExpmFlops_div_kroneckerStrangFlops {Ks : ℕ} (N : ℕ) {K : ℕ}
    (hKs : Ks ≠ 0) (hK : 1 ≤ K) :
    (denseExpmFlops N K : ℝ) / (kroneckerStrangFlops Ks N K : ℝ) =
      ((N + 1) ^ (2 * K - 1) : ℝ) / ((Ks * K : ℕ) : ℝ) := by
  rw [denseExpmFlops_def, kroneckerStrangFlops_def]
  have hKs' : (Ks : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKs
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  have h3 : (N + 1 : ℝ) ^ (3 * K) = (N + 1 : ℝ) ^ (2 * K - 1) * (N + 1 : ℝ) ^ (K + 1) := by
    rw [← pow_add, show (2 * K - 1) + (K + 1) = 3 * K by omega]
  push_cast; rw [h3]; field_simp

/-- Kronecker–Strang memory ratio
`denseExpmMemory N K / kroneckerStrangMemory N K = (N + 1)^K / K`. -/
theorem denseExpmMemory_div_kroneckerStrangMemory (N : ℕ) {K : ℕ} (hK : K ≠ 0) :
    (denseExpmMemory N K : ℝ) / (kroneckerStrangMemory N K : ℝ) =
      ((N + 1) ^ K : ℝ) / (K : ℝ) :=
  denseExpmMemory_div_multitypeClosureMemory N hK

/-- Paper benchmark (`prop:complexity`, L275): at `K = 4, N = 10`, memory ratio exceeds `3660`. -/
theorem memory_ratio_K4_N10 :
    (3660 : ℝ) < (denseExpmMemory 10 4 : ℝ) / (multitypeClosureMemory 10 4 : ℝ) := by
  rw [denseExpmMemory_div_multitypeClosureMemory 10 (by decide)]; norm_num

/-- Paper benchmark (`prop:complexity`, L275): at `K = 7, N = 4`, memory ratio exceeds `11160`. -/
theorem memory_ratio_K7_N4 :
    (11160 : ℝ) < (denseExpmMemory 4 7 : ℝ) / (multitypeClosureMemory 4 7 : ℝ) := by
  rw [denseExpmMemory_div_multitypeClosureMemory 4 (by decide)]; norm_num

/-- Paper benchmark (`app:proof_complexity`, L820): at `K = 8, N = 4` and `1 ≤ S ≤ 120`, the
asymptotic flop advantage exceeds `400`. -/
theorem asymptoticFlopRatio_K8_N4 {S : ℕ} (hS1 : 1 ≤ S) (hS2 : S ≤ 120) :
    (400 : ℝ) < (denseExpmFlops 4 8 : ℝ) / ((S * 8 * (4 + 1) ^ (2 * 8) : ℕ) : ℝ) := by
  rw [denseExpmFlops_div_asymptoticClosureFlops 4 (by omega) (by decide)]
  have hSpos : (0 : ℝ) < ((S * 8 : ℕ) : ℝ) := by positivity
  have hSle : ((S * 8 : ℕ) : ℝ) ≤ 960 := by exact_mod_cast (show S * 8 ≤ 960 by omega)
  rw [lt_div_iff₀ hSpos]; norm_num at hSle ⊢; nlinarith

private lemma sq_le_two_pow_succ (K : ℕ) : K ^ 2 ≤ 2 ^ (K + 1) := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    rcases K with _ | _ | _ | _ | K
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hprev := ih (K + 3) (by omega)
      have hcalc : (K + 4) ^ 2 ≤ 2 * (K + 3) ^ 2 := by zify; nlinarith [Int.natCast_nonneg K]
      calc (K + 4) ^ 2 ≤ 2 * (K + 3) ^ 2 := hcalc
        _ ≤ 2 * 2 ^ (K + 3 + 1) := Nat.mul_le_mul_left 2 hprev
        _ = 2 ^ (K + 4 + 1) := by ring

/-- Exponential dominance of `(N + 1)^K / (S * K)` as `K → ∞` (`1 ≤ N`, `1 ≤ S`). -/
theorem tendsto_asymptoticRatio_K {N S : ℕ} (hN : 1 ≤ N) (hS : 1 ≤ S) :
    Filter.Tendsto (fun K : ℕ ↦ ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  have hbound : ∀ᶠ K : ℕ in Filter.atTop,
      (K : ℝ) / (2 * (S : ℝ)) ≤ ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hpow : (2 : ℝ) ^ K ≤ ((N + 1 : ℕ) : ℝ) ^ K := by
      exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ N + 1) K
    have hsq : ((K : ℕ) : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ K := by
      exact_mod_cast (by simpa [pow_succ, mul_comm] using sq_le_two_pow_succ K : K ^ 2 ≤ 2 * 2 ^ K)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast at hpow ⊢; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact Filter.tendsto_atTop_mono' Filter.atTop hbound <| by
    simpa [div_eq_mul_inv] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (by positivity : (0 : ℝ) < (2 * (S : ℝ))⁻¹)

/-- Polynomial growth of `(N + 1)^K / (S * K)` as `N → ∞` (`1 ≤ K`, `1 ≤ S`). -/
theorem tendsto_asymptoticRatio_N {K S : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Filter.Tendsto (fun N : ℕ ↦ ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  have hbound : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) / ((S * K : ℕ) : ℝ) ≤
      ((N + 1) ^ K : ℝ) / ((S * K : ℕ) : ℝ) := fun N ↦
    div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_self_pow (by omega : K ≠ 0) (N + 1)) (by positivity)
  exact Filter.tendsto_atTop_mono hbound <| by
    simpa [div_eq_mul_inv] using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const
      (by positivity : (0 : ℝ) < (((S * K : ℕ) : ℝ))⁻¹)

end ComplexityBounds

end Papers.arxiv_2605_17186

end
