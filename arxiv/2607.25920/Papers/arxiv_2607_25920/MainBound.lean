module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25920.Defs
public import Papers.arxiv_2607_25920.LowerBound
public import Papers.arxiv_2607_25920.NiceExtensions
public import Papers.arxiv_2607_25920.NiceCount
public import Papers.arxiv_2607_25920.ForcedBad

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Asymptotic Bound for $\lambda^*(d, j 2^k)$

This module combines the Fourier-support lower bound, nice subspace count, forced-bad flat lower
bound on nice extension families, and total affine-flat factorization to prove the
finite-dimension upper bound on $\lambda^*(d + a, d, j 2^k)$, the main upper and two-sided
asymptotic theorems for $\lambda^*(d, j 2^k)$ with $O(2^{-3k/2})$ error, and the
$(1 + o(1)) 2^{-k}$ corollary for $1 - \lambda^*(d, j 2^k)$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_25920.prop_finite`: finite-dimension upper bound on
  $\lambda^*(d + a, d, j 2^k)$ for $2 \le a \le k$ and odd $j > 0$.
- `Papers.arxiv_2607_25920.thm_main_upper`: asymptotic upper bound
  $\lambda^*(d, j 2^k) \le 1 - (1 - 2^{-(d - k)}) 2^{-k} + C 2^{-3k/2}$ for $k \ge K_0$.
- `Papers.arxiv_2607_25920.thm_main`: two-sided asymptotic bound
  $|\lambda^*(d, j 2^k) - (1 - (1 - 2^{-(d - k)}) 2^{-k})| \le C 2^{-3k/2}$ for $k \ge K_0$.
- `Papers.arxiv_2607_25920.thm_main_asymptotic_one_sub`: corollary showing
  $1 - \lambda^*(d, j 2^k) = (1 + o(1)) 2^{-k}$ as $k, d - k \to \infty$.
- `Papers.arxiv_2607_25920.prop_finite_witness`: non-vacuity check instantiating `prop_finite`
  at $(d, k, j, a) = (3, 2, 1, 2)$.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 1 (`L129-L142`): Theorem `\label{thm:main}` and the $(1 + o(1)) 2^{-k}$ corollary.
  - Section 3 (`L304-L313`): Proposition `\label{prop:finite}`.
  - Section 3 (`L450-L498`): proof of Proposition `\label{prop:finite}` and Theorem
    `\label{thm:main}` via extension-family disjointness, `claim:forced-bad`, `eq:nice-count`,
    and `eq:all-flats`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

/-! ### Part 1: Finite-Dimension Algebraic Helpers -/

section FiniteHelpers

private lemma finite_affineSubspace (n : ℕ) :
    Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ AffineSubspace.coe_injective

private lemma finite_submodule_dual (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finite (Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :=
  have : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  Finite.of_injective _ SetLike.coe_injective

private lemma k_le_d_of_mul_pow_le {d k j : ℕ} (hj_pos : 0 < j) (hjd : j * 2 ^ k ≤ 2 ^ d) :
    k ≤ d := by
  have hpow : 2 ^ k ≤ 2 ^ d := by
    calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
      _ ≤ j * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hj_pos
      _ ≤ 2 ^ d := hjd
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

private lemma two_zpow_nonneg_le_one {z : ℤ} (hz : z ≤ 0) :
    0 ≤ (2 : ℝ) ^ z ∧ (2 : ℝ) ^ z ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz

private lemma one_sub_two_zpow_mem_Icc {z : ℤ} (hz : z ≤ 0) :
    0 ≤ 1 - (2 : ℝ) ^ z ∧ 1 - (2 : ℝ) ^ z ≤ 1 := by
  have hb := two_zpow_nonneg_le_one hz
  exact ⟨by linarith, by linarith⟩

private lemma prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hax := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ (hs_mem i hi).1
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul hax.2 (ih hs_mem) hs0 zero_le_one
      _ = 1 := one_mul 1

private lemma prod_one_sub_two_zpow_mem_Icc {a k : ℕ} (hak : a ≤ k) :
    0 ≤ ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) ∧
      ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun i hi ↦ ?_, prod_le_one_of_mem_Icc _ _ fun i hi ↦ ?_⟩
  · have hi_le : i ≤ a - 1 := (Finset.mem_Icc.mp hi).2
    exact (one_sub_two_zpow_mem_Icc (by omega)).1
  · have hi_le : i ≤ a - 1 := (Finset.mem_Icc.mp hi).2
    exact one_sub_two_zpow_mem_Icc (by omega)

private lemma nice_num_factor_eq {d k a : ℕ} (hkd : k < d) (ha1 : 1 ≤ a) :
    ((2 : ℝ) ^ (d - k) - 1) *
        (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1))) =
      (2 : ℝ) ^ ((d - k : ℕ) : ℤ) * (2 : ℝ) ^ (((a - 1) * (d + 1) : ℕ) : ℤ) *
        (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
        ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
  have hfirst : (2 : ℝ) ^ (d - k) - 1 =
      (2 : ℝ) ^ ((d - k : ℕ) : ℤ) * (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) := by
    rw [mul_sub, mul_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
      zpow_natCast]
  have hprod :
      (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1))) =
        (2 : ℝ) ^ (((a - 1) * (d + 1) : ℕ) : ℤ) *
          ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
    have hterm : ∀ i ∈ Finset.Icc 1 (a - 1),
        (2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1) =
          (2 : ℝ) ^ (d + 1) * (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
      intro i _
      rw [mul_sub, mul_one, ← zpow_natCast (2 : ℝ) (d + 1),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((d + 1 : ℕ) : ℤ) + ((i : ℤ) - (k : ℤ)) = ((d - k + i + 1 : ℕ) : ℤ) := by
        zify [hkd.le]
        ring
      rw [hexp, zpow_natCast, zpow_natCast]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show a - 1 + 1 - 1 = a - 1 by omega, ← pow_mul, mul_comm (d + 1) (a - 1), zpow_natCast]
  rw [hfirst, hprod]
  ring

private lemma nice_den_factor_eq {a : ℕ} (ha1 : 1 ≤ a) :
    (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i)) =
      (2 : ℝ) ^ ((a * (a - 1) : ℕ) : ℤ) *
        ∏ j ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
  have hterm : ∀ i ∈ Finset.Icc 1 (a - 1),
      (2 : ℝ) ^ a - (2 : ℝ) ^ i = (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (-((a - i : ℕ) : ℤ))) := by
    intro i hi
    have hi_le : i ≤ a := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    rw [mul_sub, mul_one, ← zpow_natCast (2 : ℝ) a, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (a : ℤ) + -((a - i : ℕ) : ℤ) = (i : ℤ) := by
      zify [hi_le]
      ring
    rw [hexp, zpow_natCast, zpow_natCast]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    show a - 1 + 1 - 1 = a - 1 by omega, ← pow_mul, zpow_natCast]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ a - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc] at hi ⊢
    omega
  · simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · simp only [Finset.mem_Icc] at hj
    exact ⟨a - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma prod_Icc_one_sub_two_zpow_pos (m : ℕ) :
    0 < ∏ j ∈ Finset.Icc 1 m, (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
  refine Finset.prod_pos fun j hj ↦ sub_pos.mpr ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)

private lemma prod_aff_num_pos_le_one (d a : ℕ) :
    0 < ∏ i ∈ Finset.range a, (1 - (2 : ℝ) ^ ((i : ℤ) - ((d + a : ℕ) : ℤ))) ∧
      ∏ i ∈ Finset.range a, (1 - (2 : ℝ) ^ ((i : ℤ) - ((d + a : ℕ) : ℤ))) ≤ 1 := by
  refine ⟨Finset.prod_pos fun i hi ↦ sub_pos.mpr ?_, prod_le_one_of_mem_Icc _ _ fun i hi ↦ ?_⟩
  · have hia : i < a := Finset.mem_range.mp hi
    exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  · have hia : i < a := Finset.mem_range.mp hi
    exact one_sub_two_zpow_mem_Icc (by omega)

private lemma two_zpow_prop_finite_mul {d k a : ℕ} (hkd : k ≤ d) (ha1 : 1 ≤ a) :
    (2 : ℝ) ^ ((d - k : ℕ) : ℤ) * (2 : ℝ) ^ (((a - 1) * (d + 1) : ℕ) : ℤ) *
        (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ) =
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ ((a * (a - 1) : ℕ) : ℤ) *
        (2 : ℝ) ^ ((a * (d + 1) : ℕ) : ℤ) := by
  have ha_sq : a ≤ a ^ 2 := by nlinarith
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  zify [hkd, ha1, ha_sq]
  ring

end FiniteHelpers

/-! ### Part 2: Finite-Dimension Upper Bound (`prop_finite`) -/

section PropFinite

/-- Finite-dimension upper bound on $\lambda^*(n, d, s)$ for $n = d + a$: whenever $s = j 2^k
\le 2^d$ with $j > 0$ odd and $2 \le a \le k$,
$\lambda^*(d + a, d, j 2^k) \le 1 - 2^{-k} (1 - 2^{-(d-k)}) (1 - 2^{-a})
\prod_{i=1}^{a-1} (1 - 2^{i-k})$. -/
theorem prop_finite {d k j a : ℕ} (hj_pos : 0 < j) (hj_odd : Odd j) (hjd : j * 2 ^ k ≤ 2 ^ d)
    (ha2 : 2 ≤ a) (hak : a ≤ k) :
    lambdaStar (d + a) d (j * 2 ^ k) ≤
      1 - (2 : ℝ) ^ (-(k : ℤ)) * (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
        (1 - (2 : ℝ) ^ (-(a : ℤ))) *
        ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
  classical
  have hkd : k ≤ d := k_le_d_of_mul_pow_le hj_pos hjd
  have hk2 : 2 ≤ k := ha2.trans hak
  have ha1 : 1 ≤ a := by omega
  rcases eq_or_lt_of_le hkd with rfl | hkd_lt
  · simp [lambdaStar_le_one]
  · obtain ⟨A, hA⟩ := exists_lambdaStarA_eq_lambdaStar (d + a) d (j * 2 ^ k)
    rw [← hA]
    set target : ℝ := (2 : ℝ) ^ (-(k : ℤ)) * (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
      (1 - (2 : ℝ) ^ (-(a : ℤ))) *
      ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ)))
    suffices hrho_ge : target ≤ 1 - lambdaStarA (d + a) d (j * 2 ^ k) A by linarith
    by_cases hbig : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 - lambdaStarA (d + a) d (j * 2 ^ k) A
    · have h1 := one_sub_two_zpow_mem_Icc (by omega : -((d - k : ℕ) : ℤ) ≤ 0)
      have h2 := one_sub_two_zpow_mem_Icc (by omega : -(a : ℤ) ≤ 0)
      have h3 := prod_one_sub_two_zpow_mem_Icc hak
      have hprod12 : (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ≤ 1 := by
        nlinarith
      have hprod12_nonneg :
          0 ≤ (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (1 - (2 : ℝ) ^ (-(a : ℤ))) :=
        mul_nonneg h1.1 h2.1
      have hprod123 :
          (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (1 - (2 : ℝ) ^ (-(a : ℤ))) *
            ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) ≤ 1 := by
        nlinarith
      have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      have htarget_le : target ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
        dsimp only [target]
        calc (2 : ℝ) ^ (-(k : ℤ)) * (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
              (1 - (2 : ℝ) ^ (-(a : ℤ))) *
              ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ)))
            = (2 : ℝ) ^ (-(k : ℤ)) * ((1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
                (1 - (2 : ℝ) ^ (-(a : ℤ))) *
                ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ)))) := by ring
          _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * 1 := mul_le_mul_of_nonneg_left hprod123 h2k_nonneg
          _ = (2 : ℝ) ^ (-(k : ℤ)) := mul_one _
      exact htarget_le.trans hbig
    · push Not at hbig
      let n : ℕ := d + a
      let s : ℕ := j * 2 ^ k
      have hdn1 : d + 1 ≤ n := by omega
      have hdn : d ≤ n := by omega
      have ha_d1 : a ≤ d + 1 := by omega
      obtain ⟨W₀, hW₀aff, hW₀rho⟩ := exists_affSet_rhoFlat_le hdn1 A
      obtain ⟨x₀, hx₀⟩ := (mem_affSet_iff.mp hW₀aff).1
      have htrans := translate_to_linear_subspace (s := s) A hW₀aff hx₀
      let e := AffineEquiv.vaddConst (ZMod 2) (-x₀)
      let W : Submodule (ZMod 2) (Fin n → ZMod 2) := W₀.direction
      let A' : Set (Fin n → ZMod 2) := e '' A
      have hWdim : Module.finrank (ZMod 2) W = d + 1 := htrans.1
      have hlam_eq : lambdaStarA n d s A' = lambdaStarA n d s A := htrans.2.2.1
      have hrho_eq : rhoFlat n d s A' W.toAffineSubspace = rhoFlat n d s A W₀ := htrans.2.2.2
      have hrho_lt : rhoFlat n d s A' W.toAffineSubspace < (2 : ℝ) ^ (-(k : ℤ)) := by
        linarith
      have hfs := fourierSupp_card_bounds hWdim rfl hj_pos hj_odd hk2 hkd hrho_lt
      let S : Set W := {w : W | (w : Fin n → ZMod 2) ∈ A'}
      let T : Set (Module.Dual (ZMod 2) W) := fourierSupp (S.indicator (fun _ ↦ (1 : ℝ)))
      have h0T : (0 : Module.Dual (ZMod 2) W) ∈ T := hfs.2.1
      have hTlo : 2 ^ (d - k) ≤ T.ncard := hfs.2.2.1
      have hThi : T.ncard ≤ 2 ^ (d + 1 - k) := hfs.2.2.2
      have hnice_cnt := ncard_isNiceSubspace_ge_real ha2 hak hkd hWdim h0T hTlo hThi
      have hfin_aff : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
        finite_affineSubspace n
      have hfin_dual : Finite (Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :=
        finite_submodule_dual n W
      let 𝒩 : Set (Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) := {L | IsNiceSubspace a T L}
      let Bad : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
        {Q ∈ affSet n d | ((Q : Set (Fin n → ZMod 2)) ∩ A').ncard ≠ s}
      let BadL : Submodule (ZMod 2) (Module.Dual (ZMod 2) W) →
          Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
        fun L ↦ {Q ∈ extFamily W d L | ((Q : Set (Fin n → ZMod 2)) ∩ A').ncard ≠ s}
      let 𝒩fin : Finset (Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :=
        (Set.toFinite 𝒩).toFinset
      let Badfin : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
        (Set.toFinite Bad).toFinset
      let BadLfin : Submodule (ZMod 2) (Module.Dual (ZMod 2) W) →
          Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
        fun L ↦ (Set.toFinite (BadL L)).toFinset
      have hdisj : (𝒩fin : Set (Submodule (ZMod 2) (Module.Dual (ZMod 2) W))).PairwiseDisjoint
          BadLfin := by
        intro L₁ _ L₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro Q hQ₁ hQ₂
        rw [Set.Finite.mem_toFinset] at hQ₁ hQ₂
        exact hne (extFamily_disjoint hQ₁.1 hQ₂.1)
      have hsub : 𝒩fin.biUnion BadLfin ⊆ Badfin := by
        intro Q hQ
        rw [Finset.mem_biUnion] at hQ
        obtain ⟨L, _, hQL⟩ := hQ
        rw [Set.Finite.mem_toFinset] at hQL ⊢
        exact ⟨(mem_extFamily_iff.mp hQL.1).1, hQL.2⟩
      have hterm : ∀ L ∈ 𝒩fin, 2 ^ (a ^ 2 - a + 1) ≤ (BadLfin L).card := by
        intro L hL
        have hLnice : IsNiceSubspace a T L := (Set.Finite.mem_toFinset _).mp hL
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite (BadL L))]
        exact forced_bad_of_isNiceSubspace ha2 ha_d1 rfl hWdim A' hLnice
      have hBad_nat : 𝒩.ncard * 2 ^ (a ^ 2 - a + 1) ≤ Bad.ncard := by
        calc 𝒩.ncard * 2 ^ (a ^ 2 - a + 1)
            = 𝒩fin.card * 2 ^ (a ^ 2 - a + 1) := by
                rw [Set.ncard_eq_toFinset_card _ (Set.toFinite 𝒩)]
          _ = ∑ _L ∈ 𝒩fin, 2 ^ (a ^ 2 - a + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ L ∈ 𝒩fin, (BadLfin L).card := Finset.sum_le_sum hterm
          _ = (𝒩fin.biUnion BadLfin).card := (Finset.card_biUnion hdisj).symm
          _ ≤ Badfin.card := Finset.card_le_card hsub
          _ = Bad.ncard := (Set.ncard_eq_toFinset_card _ (Set.toFinite Bad)).symm
      have hBad_real : (𝒩.ncard : ℝ) * (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ) ≤ (Bad.ncard : ℝ) := by
        have hcast : (𝒩.ncard : ℝ) * (2 : ℝ) ^ (a ^ 2 - a + 1) ≤ (Bad.ncard : ℝ) := by
          exact_mod_cast hBad_nat
        rwa [← zpow_natCast (2 : ℝ) (a ^ 2 - a + 1)] at hcast
      have hfrac : 1 - lambdaStarA n d s A = (Bad.ncard : ℝ) / ((affSet n d).ncard : ℝ) := by
        rw [← hlam_eq]
        exact one_sub_lambdaStarA_eq_bad_frac hdn A'
      have haff_pos : (0 : ℝ) < ((affSet n d).ncard : ℝ) := by
        exact_mod_cast ncard_affSet_pos hdn
      have hN_mul :
          ((2 : ℝ) ^ (d - k) - 1) *
              (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1))) /
              (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i)) *
              (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ) ≤
            (Bad.ncard : ℝ) := by
        have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ) := by positivity
        exact (mul_le_mul_of_nonneg_right hnice_cnt hpos2).trans hBad_real
      have hdiv_le :
          ((2 : ℝ) ^ (d - k) - 1) *
              (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1))) /
              (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i)) *
              (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ) / ((affSet n d).ncard : ℝ) ≤
            1 - lambdaStarA n d s A := by
        rw [hfrac]
        exact div_le_div_of_nonneg_right hN_mul haff_pos.le
      set P_num : ℝ := ∏ i ∈ Finset.range a, (1 - (2 : ℝ) ^ ((i : ℤ) - ((d + a : ℕ) : ℤ)))
      set P_den_tail : ℝ := ∏ j ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ (-(j : ℤ)))
      have hP_num_bds := prod_aff_num_pos_le_one d a
      have hP_den_tail_pos : 0 < P_den_tail := prod_Icc_one_sub_two_zpow_pos (a - 1)
      have haff_eq : ((affSet n d).ncard : ℝ) =
          (2 : ℝ) ^ ((a * (d + 1) : ℕ) : ℤ) * P_num /
            (P_den_tail * (1 - (2 : ℝ) ^ (-(a : ℤ)))) := by
        have hfac := ncard_affSet_eq_two_pow_mul_prod d a
        have hsplit : ∏ i ∈ Finset.Icc 1 a, (1 - (2 : ℝ) ^ (-(i : ℤ))) =
            P_den_tail * (1 - (2 : ℝ) ^ (-(a : ℤ))) := by
          conv_lhs => rw [← Nat.sub_add_cancel ha1]
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ (a - 1) + 1), Nat.sub_add_cancel ha1]
        change ((affSet (d + a) d).ncard : ℝ) = _
        rw [hfac, hsplit, zpow_natCast]
      have hden_a_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(a : ℤ)) :=
        sub_pos.mpr (zpow_lt_one_of_neg₀ (by norm_num) (by omega))
      have halg :
          ((2 : ℝ) ^ (d - k) - 1) *
              (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ (d + 1) - (2 : ℝ) ^ (d - k + i + 1))) /
              (∏ i ∈ Finset.Icc 1 (a - 1), ((2 : ℝ) ^ a - (2 : ℝ) ^ i)) *
              (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ) / ((affSet n d).ncard : ℝ) =
            target / P_num := by
        rw [nice_num_factor_eq hkd_lt ha1, nice_den_factor_eq ha1, haff_eq]
        have hP1 : (∏ j ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ (-(j : ℤ)))) ≠ 0 :=
          hP_den_tail_pos.ne'
        have hP2 : P_num ≠ 0 := hP_num_bds.1.ne'
        have h2a : (2 : ℝ) ^ ((a * (a - 1) : ℕ) : ℤ) ≠ 0 := by positivity
        have h2ad : (2 : ℝ) ^ ((a * (d + 1) : ℕ) : ℤ) ≠ 0 := by positivity
        have hda : (1 - (2 : ℝ) ^ (-(a : ℤ))) ≠ 0 := hden_a_pos.ne'
        have hpow_mul := two_zpow_prop_finite_mul hkd ha1
        dsimp only [target, P_den_tail]
        field_simp [hP1, hP2, h2a, h2ad, hda]
        calc (2 : ℝ) ^ ((d - k : ℕ) : ℤ) * (2 : ℝ) ^ (((a - 1) * (d + 1) : ℕ) : ℤ) *
                (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
                (∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ)))) *
                (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ)
            = ((2 : ℝ) ^ ((d - k : ℕ) : ℤ) * (2 : ℝ) ^ (((a - 1) * (d + 1) : ℕ) : ℤ) *
                  (2 : ℝ) ^ ((a ^ 2 - a + 1 : ℕ) : ℤ)) *
                (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
                ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by ring
          _ = ((2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ ((a * (a - 1) : ℕ) : ℤ) *
                  (2 : ℝ) ^ ((a * (d + 1) : ℕ) : ℤ)) *
                (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
                ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
              rw [hpow_mul]
          _ = _ := by ring
      have htarget_nonneg : 0 ≤ target := by
        have h1 := (one_sub_two_zpow_mem_Icc (by omega : -((d - k : ℕ) : ℤ) ≤ 0)).1
        have h2 := (one_sub_two_zpow_mem_Icc (by omega : -(a : ℤ) ≤ 0)).1
        have h3 := (prod_one_sub_two_zpow_mem_Icc hak).1
        have h2k : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg h2k h1) h2) h3
      have htarget_le_div : target ≤ target / P_num := by
        rw [le_div_iff₀ hP_num_bds.1]
        exact mul_le_of_le_one_right htarget_nonneg hP_num_bds.2
      exact htarget_le_div.trans (halg ▸ hdiv_le)

end PropFinite

/-! ### Part 3: Main Asymptotic Theorems (`thm_main_upper`, `thm_main`, Corollary) -/

section MainAsymptotic

private lemma sum_two_pow_Icc_le (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hpow : (2 : ℝ) ^ (m + 1 + 1) = (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 1) := by ring
    linarith

private lemma two_zpow_neg_a_le_rpow {k a : ℕ} (hk2a : k ≤ 2 * a + 1) :
    (2 : ℝ) ^ (-(a : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  have hexp : -(a : ℝ) ≤ (1 : ℝ) + -(k : ℝ) / 2 := by
    have hkR : (k : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hk2a
    linarith
  calc (2 : ℝ) ^ (-(a : ℤ))
      = (2 : ℝ) ^ (-(a : ℝ)) := by
          rw [← Real.rpow_intCast]
          simp
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) + -(k : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
          Real.rpow_add (by norm_num) _ _
    _ = 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by norm_num

private lemma two_zpow_a_sub_k_le_rpow {k a : ℕ} (h2a : 2 * a ≤ k) :
    (2 : ℝ) ^ ((a : ℤ) - (k : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  have hexp : (a : ℝ) - (k : ℝ) ≤ -(k : ℝ) / 2 := by
    have hkR : 2 * (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2a
    linarith
  calc (2 : ℝ) ^ ((a : ℤ) - (k : ℤ))
      = (2 : ℝ) ^ ((a : ℝ) - (k : ℝ)) := by
          rw [← Real.rpow_intCast]
          simp
    _ ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private lemma prod_tail_ge_one_sub_three_rpow {k a : ℕ} (ha2 : 2 ≤ a) (h2a : 2 * a ≤ k)
    (hk2a : k ≤ 2 * a + 1) :
    1 - 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
      (1 - (2 : ℝ) ^ (-(a : ℤ))) *
        ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
  have hak : a ≤ k := by omega
  have ha1 : 1 ≤ a := by omega
  set S : ℝ := ∑ i ∈ Finset.Icc 1 (a - 1), (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))
  have hprod_ge : 1 - S ≤ ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) := by
    refine prod_one_sub_ge_one_sub_sum _ _ fun i hi ↦ ?_
    have hi_le : i ≤ a - 1 := (Finset.mem_Icc.mp hi).2
    exact two_zpow_nonneg_le_one (by omega)
  have hS_eq : S = (2 : ℝ) ^ (-(k : ℤ)) * ∑ i ∈ Finset.Icc 1 (a - 1), (2 : ℝ) ^ i := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast (2 : ℝ) i, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_eq_sub]
  have hS_le : S ≤ (2 : ℝ) ^ ((a : ℤ) - (k : ℤ)) := by
    rw [hS_eq]
    have hsum_le : ∑ i ∈ Finset.Icc 1 (a - 1), (2 : ℝ) ^ i ≤ (2 : ℝ) ^ a := by
      simpa [Nat.sub_add_cancel ha1] using sum_two_pow_Icc_le (a - 1)
    have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    calc (2 : ℝ) ^ (-(k : ℤ)) * ∑ i ∈ Finset.Icc 1 (a - 1), (2 : ℝ) ^ i
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ a := mul_le_mul_of_nonneg_left hsum_le h2k_nonneg
      _ = (2 : ℝ) ^ ((a : ℤ) - (k : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) a, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_eq_sub]
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have ha_bds := one_sub_two_zpow_mem_Icc (by omega : -(a : ℤ) ≤ 0)
  have ha_le : (2 : ℝ) ^ (-(a : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
    two_zpow_neg_a_le_rpow hk2a
  have hS_rpow : S ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) :=
    hS_le.trans (two_zpow_a_sub_k_le_rpow h2a)
  have h2a_nonneg : 0 ≤ (2 : ℝ) ^ (-(a : ℤ)) := by positivity
  have hmul1 : 1 - (2 : ℝ) ^ (-(a : ℤ)) - S ≤ (1 - (2 : ℝ) ^ (-(a : ℤ))) * (1 - S) := by
    have hxy : 0 ≤ (2 : ℝ) ^ (-(a : ℤ)) * S := mul_nonneg h2a_nonneg hS_nonneg
    linarith [show (1 - (2 : ℝ) ^ (-(a : ℤ))) * (1 - S) =
      1 - (2 : ℝ) ^ (-(a : ℤ)) - S + (2 : ℝ) ^ (-(a : ℤ)) * S by ring]
  have hmul2 : (1 - (2 : ℝ) ^ (-(a : ℤ))) * (1 - S) ≤
      (1 - (2 : ℝ) ^ (-(a : ℤ))) *
        ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ))) :=
    mul_le_mul_of_nonneg_left hprod_ge ha_bds.1
  linarith [hmul1, hmul2]

private lemma two_zpow_mul_rpow_half (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) = (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := by
  rw [show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) by rw [← Real.rpow_intCast]; simp,
    ← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- Main asymptotic upper bound: there exist absolute constants $K_0 \in \mathbb{N}$ and $C > 0$
such that for all $d, k, j \in \mathbb{N}$ with $K_0 \le k$, $0 < j$, $j$ odd, and
$j 2^k \le 2^d$,
$\lambda^*(d, j 2^k) \le 1 - (1 - 2^{-(d-k)}) 2^{-k} + C 2^{-3k/2}$. -/
theorem thm_main_upper :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ d k j : ℕ, K₀ ≤ k → 0 < j → Odd j → j * 2 ^ k ≤ 2 ^ d →
      lambdaStarLimit d (j * 2 ^ k) ≤
        1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) +
          C * (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := by
  refine ⟨4, 3, by norm_num, fun d k j hk4 hj_pos hj_odd hjd ↦ ?_⟩
  let a : ℕ := k / 2
  have ha2 : 2 ≤ a := by omega
  have hak : a ≤ k := by omega
  have h2a : 2 * a ≤ k := by omega
  have hk2a : k ≤ 2 * a + 1 := by omega
  have hlim : lambdaStarLimit d (j * 2 ^ k) ≤ lambdaStar (d + a) d (j * 2 ^ k) :=
    lambdaStarLimit_le (Nat.le_add_right d a)
  have hfin := prop_finite hj_pos hj_odd hjd ha2 hak
  have htail := prod_tail_ge_one_sub_three_rpow ha2 h2a hk2a
  have hc_bds := one_sub_two_zpow_mem_Icc (by omega : -((d - k : ℕ) : ℤ) ≤ 0)
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  set c : ℝ := (2 : ℝ) ^ (-(k : ℤ)) * (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)))
  have hc_nonneg : 0 ≤ c := mul_nonneg h2k_nonneg hc_bds.1
  have hc_le : c ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    dsimp only [c]
    calc (2 : ℝ) ^ (-(k : ℤ)) * (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)))
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * 1 := mul_le_mul_of_nonneg_left hc_bds.2 h2k_nonneg
      _ = (2 : ℝ) ^ (-(k : ℤ)) := mul_one _
  have hmul_tail :
      c * (1 - 3 * (2 : ℝ) ^ (-(k : ℝ) / 2)) ≤
        c * ((1 - (2 : ℝ) ^ (-(a : ℤ))) *
          ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ)))) :=
    mul_le_mul_of_nonneg_left htail hc_nonneg
  have hrpow_nonneg : 0 ≤ 3 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
  have hmul_err :
      c * (3 * (2 : ℝ) ^ (-(k : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(k : ℤ)) * (3 * (2 : ℝ) ^ (-(k : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_right hc_le hrpow_nonneg
  have herr_eq : (2 : ℝ) ^ (-(k : ℤ)) * (3 * (2 : ℝ) ^ (-(k : ℝ) / 2)) =
      3 * (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := by
    rw [mul_left_comm, two_zpow_mul_rpow_half k]
  have hc_comm : c = (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) :=
    mul_comm _ _
  have hfin' :
      lambdaStar (d + a) d (j * 2 ^ k) ≤
        1 - c * ((1 - (2 : ℝ) ^ (-(a : ℤ))) *
          ∏ i ∈ Finset.Icc 1 (a - 1), (1 - (2 : ℝ) ^ ((i : ℤ) - (k : ℤ)))) := by
    linarith [hfin]
  linarith [hlim, hfin', hmul_tail, hmul_err, herr_eq, hc_comm]

/-- Main two-sided asymptotic theorem: there exist absolute constants $K_0 \in \mathbb{N}$ and
$C > 0$ such that for all $d, k, j \in \mathbb{N}$ with $K_0 \le k$, $0 < j$, $j$ odd, and
$j 2^k \le 2^d$,
$|\lambda^*(d, j 2^k) - (1 - (1 - 2^{-(d-k)}) 2^{-k})| \le C 2^{-3k/2}$. -/
theorem thm_main :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ d k j : ℕ, K₀ ≤ k → 0 < j → Odd j → j * 2 ^ k ≤ 2 ^ d →
      |lambdaStarLimit d (j * 2 ^ k) -
          (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))| ≤
        C * (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := by
  obtain ⟨K₀, C, hC, hupper⟩ := thm_main_upper
  refine ⟨K₀, C, hC, fun d k j hk hj_pos hj_odd hjd ↦ ?_⟩
  have hkd : k ≤ d := k_le_d_of_mul_pow_le hj_pos hjd
  have hlo := prop_lower hkd hjd
  have hhi := hupper d k j hk hj_pos hj_odd hjd
  have herr_nonneg : 0 ≤ C * (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) := by positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Corollary of the main asymptotic bound: as $k \to \infty$ and $d - k \to \infty$,
$1 - \lambda^*(d, j 2^k) = (1 + o(1)) 2^{-k}$. -/
theorem thm_main_asymptotic_one_sub :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ d k j : ℕ, N ≤ k → N ≤ d - k → 0 < j → Odd j →
      j * 2 ^ k ≤ 2 ^ d →
      |(1 - lambdaStarLimit d (j * 2 ^ k)) - (2 : ℝ) ^ (-(k : ℤ))| ≤
        ε * (2 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨K₀, C, hC, hmain⟩ := thm_main
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 / ε) (2 * C / ε))
  have hM_lt_pow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h2M_inv : (2 : ℝ) ^ (-(M : ℤ)) ≤ ε / 2 := by
    have h1 : 2 / ε < (2 : ℝ) ^ M := (le_max_left _ _).trans_lt (hM.trans hM_lt_pow)
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_iff₀ h2M_pos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hC2M : C * (2 : ℝ) ^ (-(M : ℤ)) ≤ ε / 2 := by
    have h1 : 2 * C / ε < (2 : ℝ) ^ M := (le_max_right _ _).trans_lt (hM.trans hM_lt_pow)
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ h2M_pos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  refine ⟨max K₀ (2 * M), fun d k j hkN hdkN hj_pos hj_odd hjd ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans hkN
  have hk2M : 2 * M ≤ k := (le_max_right _ _).trans hkN
  have hMdk : M ≤ d - k := ((Nat.le_mul_of_pos_left M (by norm_num : 0 < 2)).trans
    (le_max_right K₀ (2 * M))).trans hdkN
  have h2dk : (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) ≤ ε / 2 := by
    have hle : (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(M : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hle.trans h2M_inv
  have h2k_half : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
    have hexp : -(k : ℝ) / 2 ≤ -(M : ℝ) := by
      have hkR : 2 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2M
      linarith
    calc (2 : ℝ) ^ (-(k : ℝ) / 2)
        ≤ (2 : ℝ) ^ (-(M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (-(M : ℤ)) := by rw [← Real.rpow_intCast]; simp
  have hCerr : C * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left h2k_half hC.le).trans hC2M
  have htri :
      |(1 - lambdaStarLimit d (j * 2 ^ k)) - (2 : ℝ) ^ (-(k : ℤ))| ≤
        |lambdaStarLimit d (j * 2 ^ k) -
            (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))| +
          (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
    have heq :
        (1 - lambdaStarLimit d (j * 2 ^ k)) - (2 : ℝ) ^ (-(k : ℤ)) =
          -(lambdaStarLimit d (j * 2 ^ k) -
              (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))) -
            (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by ring
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    calc |(1 - lambdaStarLimit d (j * 2 ^ k)) - (2 : ℝ) ^ (-(k : ℤ))|
        = |-(lambdaStarLimit d (j * 2 ^ k) -
              (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))) +
            -((2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)))| := by
              rw [heq, sub_eq_add_neg]
      _ ≤ |-(lambdaStarLimit d (j * 2 ^ k) -
              (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ))))| +
            |-((2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)))| := abs_add_le _ _
      _ = |lambdaStarLimit d (j * 2 ^ k) -
              (1 - (1 - (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)))| +
            (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
              rw [abs_neg, abs_neg, abs_of_nonneg hnonneg]
  have hmain_b := hmain d k j hkK₀ hj_pos hj_odd hjd
  have hrpow_split :
      (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) = (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← two_zpow_mul_rpow_half k, mul_comm]
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  calc |(1 - lambdaStarLimit d (j * 2 ^ k)) - (2 : ℝ) ^ (-(k : ℤ))|
      ≤ C * (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) +
          (2 : ℝ) ^ (-((d - k : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) :=
        htri.trans (add_le_add hmain_b le_rfl)
    _ = (C * (2 : ℝ) ^ (-(k : ℝ) / 2) + (2 : ℝ) ^ (-((d - k : ℕ) : ℤ))) *
          (2 : ℝ) ^ (-(k : ℤ)) := by rw [hrpow_split]; ring
    _ ≤ (ε / 2 + ε / 2) * (2 : ℝ) ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_right (add_le_add hCerr h2dk) h2k_nonneg
    _ = ε * (2 : ℝ) ^ (-(k : ℤ)) := by ring

end MainAsymptotic

/-! ### Part 4: Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness instantiating `prop_finite` at $d = 3, k = 2, j = 1, a = 2$ ($n = 5$,
$s = 4$): $\lambda^*(5, 3, 4) \le 61 / 64$. -/
theorem prop_finite_witness : lambdaStar 5 3 4 ≤ (61 : ℝ) / 64 := by
  have h := prop_finite (d := 3) (k := 2) (j := 1) (a := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [Finset.Icc_self] at h
  exact h

end NonVacuity

end Papers.arxiv_2607_25920
