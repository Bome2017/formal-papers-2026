module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2603_26932.RectangularRankZeta

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infinite-Product Limit Interchange and Euler-Product Evaluations

This module formalizes the analytic limit-and-infinite-product interchange machinery and exact
Euler-product evaluations from Section 4.3, Section 4.4, and Appendix B.2 of Nikita Lvov and
Alexander Van Werde, *On the satisfaction frequency of spectral characterization conditions*
(`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

* `hasProd_subtype_ne`, `multipliable_subtype_ne`, `mul_tprod_subtype_ne`,
  `tprod_subtype_ne_eq_div`: factoring out a single nonzero index from a convergent infinite
  product.
* `linearMonicIrredPoly`: the linear monic irreducible polynomial `X - C a` in `MonicIrredPoly F`.
* `tendsto_tprod_monicIrredPoly`, `tendsto_tprod_monicIrredPoly_ne_linear`,
  `tendsto_tprod_add_sum_monicIrredPoly`: limit-and-product interchange over
  `MonicIrredPoly (ZMod p)` for a fixed prime `p`.
* `exists_uniform_prime_tprod_bounds`, `exists_uniform_prime_tprod_add_sum_bounds`,
  `tendsto_tprod_primes_of_uniform_rel_bounds`: uniform-in-`p` relative error bounds and
  multi-prime infinite-product limit interchange over arbitrary subsets `PSet : Set Nat.Primes`.
* `tprod_monicIrredPoly_tprod_one_sub_pow`, `tprod_walkSymPieceLimit`,
  `tprod_add_sum_walkSymPieceLimit`, `tprod_discPieceLimit1`, `sum_discPieceLimit2`,
  `tprod_add_sum_discPieceLimit`, `tprod_walkUnsymPieceLimit`,
  `tprod_add_sum_walkUnsymPieceLimit`: exact Euler-product evaluations for the symmetric walk,
  discriminant, and unsymmetric walk limiting densities.

## Source correspondence

* Section 4.3 (`eq:AncientVine`, `eq:FastFog`, `eq:KnownFace`, `eq:HugeLog`, `eq:SpikyPug`,
  `eq:SnappyDen`, `eq:MadForce`): `tendsto_tprod_monicIrredPoly`,
  `tendsto_tprod_add_sum_monicIrredPoly`, `exists_uniform_prime_tprod_add_sum_bounds`,
  `tendsto_tprod_primes_of_uniform_rel_bounds`, `tprod_walkSymPieceLimit`,
  `tprod_add_sum_walkSymPieceLimit`.
* Section 4.4 (`eq:StormyCity`, `eq:FuzzyGut`, `eq:CheekyBoy`, `eq:UnripePug`):
  `tprod_discPieceLimit1`, `sum_discPieceLimit2`, `tprod_add_sum_discPieceLimit`.
* Appendix B.2 (`eq:SlowWisp2`): `tprod_walkUnsymPieceLimit`,
  `tprod_add_sum_walkUnsymPieceLimit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Topology Polynomial
open Filter

/-! ### Part 1: Elementary multiplicative perturbation bounds and single-factor removal -/

private lemma exp_le_one_add_two_mul {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    Real.exp s ≤ 1 + 2 * s := by
  have h1s : 1 / 2 ≤ 1 - s := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have hexp_neg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hinv : Real.exp s ≤ (1 - s)⁻¹ := by
    rw [← inv_inv (Real.exp s), ← Real.exp_neg]
    exact inv_anti₀ h1s_pos hexp_neg
  have hfrac : (1 - s)⁻¹ ≤ 1 + 2 * s := by
    rw [inv_eq_one_div, div_le_iff₀ h1s_pos]
    nlinarith
  exact hinv.trans hfrac

private lemma prod_perturbation_bounds {ι : Type*} (F : Finset ι) (u r : ι → ℝ)
    (hr0 : ∀ i ∈ F, 0 ≤ r i) (hr1 : ∀ i ∈ F, r i ≤ 1)
    (hu : ∀ i ∈ F, |u i - 1| ≤ r i) :
    1 - (∑ i ∈ F, r i) ≤ (∏ i ∈ F, u i) ∧
      (∏ i ∈ F, u i) ≤ Real.exp (∑ i ∈ F, r i) := by
  have hlow : ∀ i ∈ F, 1 - r i ≤ u i := fun i hi ↦ by linarith [(abs_le.mp (hu i hi)).1]
  have hhigh : ∀ i ∈ F, u i ≤ 1 + r i := fun i hi ↦ by linarith [(abs_le.mp (hu i hi)).2]
  have hnonneg : ∀ i ∈ F, 0 ≤ 1 - r i := fun i hi ↦ sub_nonneg.mpr (hr1 i hi)
  have h1 : 1 - (∑ i ∈ F, r i) ≤ ∏ i ∈ F, (1 - r i) :=
    (prod_one_sub_bounds F r hr0 hr1).2.2
  have h2 : (∏ i ∈ F, (1 - r i)) ≤ ∏ i ∈ F, u i :=
    Finset.prod_le_prod₀ hnonneg hlow
  have h3 : (∏ i ∈ F, u i) ≤ ∏ i ∈ F, (1 + r i) :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hnonneg i hi).trans (hlow i hi)) hhigh
  have h4 : (∏ i ∈ F, (1 + r i)) ≤ ∏ i ∈ F, Real.exp (r i) :=
    Finset.prod_le_prod₀ (fun i hi ↦ by linarith [hr0 i hi]) fun i _ ↦ by
      linarith [Real.add_one_le_exp (r i)]
  rw [← Real.exp_sum] at h4
  exact ⟨h1.trans h2, h3.trans h4⟩

private lemma multipliable_and_tprod_perturbation_bounds {ι : Type*} {u r : ι → ℝ}
    (hr_sum : Summable r) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hu : ∀ i, |u i - 1| ≤ r i) :
    Multipliable u ∧
      1 - (∑' i, r i) ≤ (∏' i, u i) ∧
      (∏' i, u i) ≤ Real.exp (∑' i, r i) := by
  have hnorm_sum : Summable (fun i ↦ ‖u i - 1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by rw [Real.norm_eq_abs]; exact hu i) hr_sum
  have hmult : Multipliable u :=
    (multipliable_one_add_of_summable hnorm_sum).congr fun i ↦ by ring
  have hS : ∀ F : Finset ι, (∑ i ∈ F, r i) ≤ ∑' i, r i :=
    fun F ↦ hr_sum.sum_le_tsum F (fun i _ ↦ hr0 i)
  have hlow : ∀ F : Finset ι, 1 - (∑' i, r i) ≤ ∏ i ∈ F, u i := fun F ↦
    (sub_le_sub_left (hS F) 1).trans
      (prod_perturbation_bounds F u r (fun i _ ↦ hr0 i) (fun i _ ↦ hr1 i) (fun i _ ↦ hu i)).1
  have hhigh : ∀ F : Finset ι, (∏ i ∈ F, u i) ≤ Real.exp (∑' i, r i) := fun F ↦
    (prod_perturbation_bounds F u r (fun i _ ↦ hr0 i) (fun i _ ↦ hr1 i)
      (fun i _ ↦ hu i)).2.trans (Real.exp_le_exp.mpr (hS F))
  exact ⟨hmult, ge_of_tendsto' hmult.hasProd hlow, le_of_tendsto' hmult.hasProd hhigh⟩

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Removing a single index `i₀` with `f i₀ ≠ 0` from a convergent infinite product `HasProd f a`
yields `HasProd` on `{ i : ι // i ≠ i₀ }` with value `a / f i₀`. -/
theorem hasProd_subtype_ne {ι : Type*} {f : ι → ℝ} {a : ℝ} (hf : HasProd f a) {i₀ : ι}
    (hi₀ : f i₀ ≠ 0) :
    HasProd (fun j : { i : ι // i ≠ i₀ } ↦ f j.1) (a / f i₀) := by
  classical
  let emb : { i : ι // i ≠ i₀ } ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let liftSet : Finset { i : ι // i ≠ i₀ } → Finset ι := fun S ↦ insert i₀ (S.map emb)
  have hlift_tendsto : Tendsto liftSet atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro T₀
    refine ⟨T₀.subtype (· ≠ i₀), fun S hS x hx ↦ ?_⟩
    by_cases hxi : x = i₀
    · subst hxi; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨⟨x, hxi⟩, hS (Finset.mem_subtype.mpr hx), rfl⟩)
  have hcomp : Tendsto (fun S : Finset { i : ι // i ≠ i₀ } ↦ f i₀ * ∏ j ∈ S, f j.1)
      atTop (𝓝 a) := by
    refine (hf.comp hlift_tendsto).congr' (Eventually.of_forall fun S ↦ ?_)
    have hnotmem : i₀ ∉ S.map emb := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨⟨y, hy⟩, _, hyeq⟩
      exact hy hyeq
    change (∏ x ∈ insert i₀ (S.map emb), f x) = f i₀ * ∏ j ∈ S, f j.1
    rw [Finset.prod_insert hnotmem, Finset.prod_map]; rfl
  have hdiv := hcomp.const_mul (f i₀)⁻¹
  rw [inv_mul_eq_div] at hdiv
  exact hdiv.congr' (Eventually.of_forall fun S ↦ inv_mul_cancel_left₀ hi₀ _)

/-- Removing a single index `i₀` with `f i₀ ≠ 0` preserves `Multipliable`. -/
theorem multipliable_subtype_ne {ι : Type*} {f : ι → ℝ} (hf : Multipliable f) {i₀ : ι}
    (hi₀ : f i₀ ≠ 0) :
    Multipliable (fun j : { i : ι // i ≠ i₀ } ↦ f j.1) :=
  (hasProd_subtype_ne hf.hasProd hi₀).multipliable

/-- Factoring out `f i₀` (`f i₀ ≠ 0`) from a multipliable real product `∏' i, f i`. -/
theorem mul_tprod_subtype_ne {ι : Type*} {f : ι → ℝ} (hf : Multipliable f) {i₀ : ι}
    (hi₀ : f i₀ ≠ 0) :
    f i₀ * (∏' j : { i : ι // i ≠ i₀ }, f j.1) = ∏' i : ι, f i := by
  rw [(hasProd_subtype_ne hf.hasProd hi₀).tprod_eq, mul_div_cancel₀ _ hi₀]

/-- Quotient form `(∏' j : { i // i ≠ i₀ }, f j.1) = (∏' i, f i) / f i₀` when `f i₀ ≠ 0`. -/
theorem tprod_subtype_ne_eq_div {ι : Type*} {f : ι → ℝ} (hf : Multipliable f) {i₀ : ι}
    (hi₀ : f i₀ ≠ 0) :
    (∏' j : { i : ι // i ≠ i₀ }, f j.1) = (∏' i : ι, f i) / f i₀ :=
  (hasProd_subtype_ne hf.hasProd hi₀).tprod_eq

/-- The linear monic irreducible polynomial `X - C a` in `MonicIrredPoly F` over a field `F`. -/
@[expose] noncomputable def linearMonicIrredPoly {F : Type*} [Field F] (a : F) :
    MonicIrredPoly F :=
  ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C a, Polynomial.irreducible_X_sub_C a⟩

@[simp]
theorem coe_linearMonicIrredPoly {F : Type*} [Field F] (a : F) :
    (linearMonicIrredPoly a).1 = Polynomial.X - Polynomial.C a :=
  rfl

theorem natDegree_linearMonicIrredPoly {F : Type*} [Field F] (a : F) :
    (linearMonicIrredPoly a).1.natDegree = 1 :=
  Polynomial.natDegree_X_sub_C a

/-! ### Part 2: Fixed-prime and uniform-in-prime infinite-product limit interchange -/

private lemma summable_and_tsum_monicIrred_pow_le (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun β : MonicIrredPoly (ZMod p) ↦ 1 / ((p : ℝ) ^ β.1.natDegree) ^ n) ∧
      (∑' β : MonicIrredPoly (ZMod p), 1 / ((p : ℝ) ^ β.1.natDegree) ^ n) ≤
        2 / (p : ℝ) ^ (n - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hs1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hfun : (fun β : MonicIrredPoly (ZMod p) ↦ 1 / ((p : ℝ) ^ β.1.natDegree) ^ n) =
      fun β : MonicIrredPoly (ZMod p) ↦
        1 / (Fintype.card (ZMod p) : ℝ) ^ ((β.1.natDegree : ℝ) * (n : ℝ)) := by
    ext β
    rw [ZMod.card p, ← pow_mul, ← Real.rpow_natCast (p : ℝ) (β.1.natDegree * n), Nat.cast_mul]
  have hsum : Summable (fun β : MonicIrredPoly (ZMod p) ↦
      1 / ((p : ℝ) ^ β.1.natDegree) ^ n) := by
    rw [hfun]; exact summable_monicIrredPoly_inv_rpow (ZMod p) hs1
  refine ⟨hsum, ?_⟩
  have hle := tsum_monicIrredPoly_inv_rpow_le (ZMod p) hs1
  rw [← hfun, ZMod.card p] at hle
  have hexp : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hexp, Real.rpow_natCast] at hle
  have hp_pow : (2 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by positivity) hp2 1
      _ ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hinv_half : 1 / (p : ℝ) ^ (n - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hp_pow
  have hden : 1 / 2 ≤ 1 - 1 / (p : ℝ) ^ (n - 1) := by linarith
  calc (∑' β : MonicIrredPoly (ZMod p), 1 / ((p : ℝ) ^ β.1.natDegree) ^ n)
      ≤ (1 / (p : ℝ) ^ (n - 1)) / (1 - 1 / (p : ℝ) ^ (n - 1)) := hle
    _ ≤ (1 / (p : ℝ) ^ (n - 1)) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 / (p : ℝ) ^ (n - 1) := by ring

private lemma nat_le_prime_pow_succ {p M : ℕ} (hp2 : (2 : ℝ) ≤ (p : ℝ)) :
    (M : ℝ) ≤ (p : ℝ) ^ (M + 1) := by
  have h2pow : M < 2 ^ (M + 1) := lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
  calc (M : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast h2pow.le
    _ ≤ (p : ℝ) ^ (M + 1) := pow_le_pow_left₀ (by positivity) hp2 _

/-- Fixed-prime limit-and-infinite-product interchange over `MonicIrredPoly (ZMod p)`: if
`0 < c₁ ≤ P_inf β`, `Multipliable P_inf`, and `|P n β - P_inf β| ≤ C / (p ^ deg β) ^ n` for all
`n ≥ N₀`, then `∏' β, P n β → ∏' β, P_inf β` as `n → ∞`. -/
theorem tendsto_tprod_monicIrredPoly (p : ℕ) [Fact p.Prime]
    {P : ℕ → MonicIrredPoly (ZMod p) → ℝ} {P_inf : MonicIrredPoly (ZMod p) → ℝ}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hP_inf_ge : ∀ β, c₁ ≤ P_inf β) (hmult : Multipliable P_inf)
    {N₀ : ℕ} {C : ℝ} (hC : 0 < C)
    (herr : ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ β, |P n β - P_inf β| ≤ C / ((p : ℝ) ^ β.1.natDegree) ^ n) :
    Tendsto (fun n ↦ ∏' β : MonicIrredPoly (ZMod p), P n β) atTop
      (𝓝 (∏' β : MonicIrredPoly (ZMod p), P_inf β)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set K : ℝ := C / c₁
  have hK_pos : 0 < K := div_pos hC hc₁
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 * K)
  let N₁ : ℕ := max (max N₀ 2) (M₁ + 2)
  have hP_pos : ∀ β, 0 < P_inf β := fun β ↦ hc₁.trans_le (hP_inf_ge β)
  let u : ℕ → MonicIrredPoly (ZMod p) → ℝ := fun n β ↦ P n β / P_inf β
  let S : ℕ → ℝ := fun n ↦ (2 * K) / (p : ℝ) ^ (n - 1)
  have hstep : ∀ ⦃n : ℕ⦄, N₁ ≤ n →
      1 - S n ≤ (∏' β, u n β) ∧ (∏' β, u n β) ≤ Real.exp (S n) ∧
        (∏' β, P n β) = (∏' β, u n β) * (∏' β, P_inf β) := fun n hn ↦ by
    have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnM : M₁ + 2 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hsum_pow, htsum_pow⟩ := summable_and_tsum_monicIrred_pow_le p hn2
    let r : MonicIrredPoly (ZMod p) → ℝ := fun β ↦ K * (1 / ((p : ℝ) ^ β.1.natDegree) ^ n)
    have hr_sum : Summable r := hsum_pow.mul_left K
    have htsum_r : (∑' β, r β) ≤ S n := by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left htsum_pow hK_pos.le).trans_eq (by simp [S]; ring)
    have hSn_le1 : S n ≤ 1 := by
      have hpow_ge : (2 * K) ≤ (p : ℝ) ^ (n - 1) :=
        hM₁.le.trans ((nat_le_prime_pow_succ hp2).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))
      exact div_le_one_of_le₀ hpow_ge (by positivity)
    have hr1 : ∀ β, r β ≤ 1 := fun β ↦
      (hr_sum.le_tsum β (fun _ _ ↦ by dsimp [r]; positivity)).trans (htsum_r.trans hSn_le1)
    have hu_err : ∀ β, |u n β - 1| ≤ r β := fun β ↦ by
      have hne : P_inf β ≠ 0 := (hP_pos β).ne'
      have heq : u n β - 1 = (P n β - P_inf β) / P_inf β := by simp [u, sub_div, hne]
      rw [heq, abs_div, abs_of_pos (hP_pos β)]
      calc |P n β - P_inf β| / P_inf β
          ≤ (C / ((p : ℝ) ^ β.1.natDegree) ^ n) / c₁ :=
            div_le_div₀ (by positivity) (herr hn0 β) hc₁ (hP_inf_ge β)
        _ = r β := by simp [r, K]; ring
    obtain ⟨hu_mult, hlow, hhigh⟩ := multipliable_and_tprod_perturbation_bounds hr_sum
      (fun _ ↦ by positivity) hr1 hu_err
    have hprod := (hu_mult.hasProd.mul hmult.hasProd).tprod_eq
    have hpoint : (fun β ↦ u n β * P_inf β) = P n := by
      ext β; exact div_mul_cancel₀ (P n β) (hP_pos β).ne'
    rw [hpoint] at hprod
    exact ⟨by linarith, hhigh.trans (Real.exp_le_exp.mpr htsum_r), hprod⟩
  have hS_tendsto : Tendsto S atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ (2 * K) * (1 / (p : ℝ)) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hp_pos).mpr (by linarith : (1 : ℝ) < p))).const_mul (2 * K)
    refine (ht.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp [S, div_eq_mul_inv]
  have hu_tendsto : Tendsto (fun n ↦ ∏' β, u n β) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hS_tendsto)
      (by simpa using (Real.continuous_exp.tendsto 0).comp hS_tendsto) ?_ ?_
    · filter_upwards [eventually_ge_atTop N₁] with n hn; exact (hstep hn).1
    · filter_upwards [eventually_ge_atTop N₁] with n hn; exact (hstep hn).2.1
  have hmul := hu_tendsto.mul_const (∏' β, P_inf β)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop N₁] with n hn
  exact (hstep hn).2.2.symm

/-- Fixed-prime limit interchange for `∏_{β ≠ X - C a} P n β` over `MonicIrredPoly (ZMod p)`. -/
theorem tendsto_tprod_monicIrredPoly_ne_linear (p : ℕ) [Fact p.Prime] (a : ZMod p)
    {P : ℕ → MonicIrredPoly (ZMod p) → ℝ} {P_inf : MonicIrredPoly (ZMod p) → ℝ}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hP_inf_ge : ∀ β, c₁ ≤ P_inf β) (hmult : Multipliable P_inf)
    {N₀ : ℕ} {C : ℝ} (hC : 0 < C)
    (herr : ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ β, |P n β - P_inf β| ≤ C / ((p : ℝ) ^ β.1.natDegree) ^ n) :
    Tendsto
      (fun n ↦ ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        P n β.1)
      atTop
      (𝓝 (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        P_inf β.1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let P' : ℕ → MonicIrredPoly (ZMod p) → ℝ := fun n β ↦
    if β.1 = Polynomial.X - Polynomial.C a then P_inf β else P n β
  have herr' : ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ β, |P' n β - P_inf β| ≤
      C / ((p : ℝ) ^ β.1.natDegree) ^ n := fun n hn β ↦ by
    dsimp only [P']
    split_ifs
    · rw [sub_self, abs_zero]; positivity
    · exact herr hn β
  have ht_all := tendsto_tprod_monicIrredPoly p hc₁ hP_inf_ge hmult hC herr'
  let β₀ : MonicIrredPoly (ZMod p) := linearMonicIrredPoly a
  have hβ₀_ne : P_inf β₀ ≠ 0 := (hc₁.trans_le (hP_inf_ge β₀)).ne'
  let eSub : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
      { β : MonicIrredPoly (ZMod p) // β ≠ β₀ } :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [β₀, Subtype.ext_iff]
  have hdiv := ht_all.div_const (P_inf β₀)
  rw [← tprod_subtype_ne_eq_div hmult hβ₀_ne,
    ← eSub.tprod_eq (fun β : { β // β ≠ β₀ } ↦ P_inf β.1)] at hdiv
  refine hdiv.congr' ?_
  set K : ℝ := C / c₁
  obtain ⟨M₁, _⟩ := exists_nat_gt (2 * K)
  let N₁ : ℕ := max (max N₀ 2) (M₁ + 2)
  filter_upwards [eventually_ge_atTop N₁] with n hn
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  obtain ⟨hsum_pow, _⟩ := summable_and_tsum_monicIrred_pow_le p hn2
  have hnorm_sum : Summable (fun β ↦ ‖P' n β / P_inf β - 1‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun β ↦ ?_) (hsum_pow.mul_left K)
    rw [Real.norm_eq_abs]
    have hpos : 0 < P_inf β := hc₁.trans_le (hP_inf_ge β)
    have heq : P' n β / P_inf β - 1 = (P' n β - P_inf β) / P_inf β := by
      rw [sub_div, div_self hpos.ne']
    rw [heq, abs_div, abs_of_pos hpos]
    calc |P' n β - P_inf β| / P_inf β
        ≤ (C / ((p : ℝ) ^ β.1.natDegree) ^ n) / c₁ :=
          div_le_div₀ (by positivity) (herr' hn0 β) hc₁ (hP_inf_ge β)
      _ = K * (1 / ((p : ℝ) ^ β.1.natDegree) ^ n) := by simp [K]; ring
  have hu_mult : Multipliable (fun β ↦ P' n β / P_inf β) :=
    (multipliable_one_add_of_summable hnorm_sum).congr fun β ↦ by ring
  have hP'_mult : Multipliable (P' n) :=
    (hu_mult.hasProd.mul hmult.hasProd).multipliable.congr fun β ↦
      div_mul_cancel₀ (P' n β) (hc₁.trans_le (hP_inf_ge β)).ne'
  have hP'_β₀ : P' n β₀ = P_inf β₀ := by simp [P', β₀]
  have hsub := tprod_subtype_ne_eq_div hP'_mult (i₀ := β₀) (hP'_β₀.symm ▸ hβ₀_ne)
  rw [hP'_β₀, ← eSub.tprod_eq (fun β : { β // β ≠ β₀ } ↦ P' n β.1)] at hsub
  have hP'_on_sub :
      (fun β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a } ↦
        P' n (eSub β).1) = fun β ↦ P n β.1 := by
    ext β; simp [P', eSub, β.2]
  rw [hP'_on_sub] at hsub
  exact hsub.symm

/-- Fixed-prime limit-and-product interchange for the combined `(W1) + (W2)` / `(D1) + (D2)`
expression `(∏' β, P n β) + ∑ a : ZMod p, Q n a * ∏'_{β ≠ X - C a} P n β.1`. -/
theorem tendsto_tprod_add_sum_monicIrredPoly (p : ℕ) [Fact p.Prime]
    {P : ℕ → MonicIrredPoly (ZMod p) → ℝ} {P_inf : MonicIrredPoly (ZMod p) → ℝ}
    {Q : ℕ → ZMod p → ℝ} {Q_inf : ZMod p → ℝ}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hP_inf_ge : ∀ β, c₁ ≤ P_inf β) (hmult : Multipliable P_inf)
    {N₀ : ℕ} {C : ℝ} (hC : 0 < C)
    (herrP : ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ β, |P n β - P_inf β| ≤ C / ((p : ℝ) ^ β.1.natDegree) ^ n)
    (herrQ : ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ a, |Q n a - Q_inf a| ≤ C / (p : ℝ) ^ n) :
    Tendsto
      (fun n ↦ (∏' β : MonicIrredPoly (ZMod p), P n β) +
        ∑ a : ZMod p, Q n a *
          ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            P n β.1)
      atTop
      (𝓝 ((∏' β : MonicIrredPoly (ZMod p), P_inf β) +
        ∑ a : ZMod p, Q_inf a *
          ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            P_inf β.1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hQ_tendsto : ∀ a : ZMod p, Tendsto (fun n ↦ Q n a) atTop (𝓝 (Q_inf a)) := fun a ↦ by
    have ht0 : Tendsto (fun n : ℕ ↦ C * (1 / (p : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hp_pos).mpr (by linarith : (1 : ℝ) < p))).const_mul C
    rw [Metric.tendsto_atTop] at ht0 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := ht0 ε hε
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := herrQ (le_of_max_le_left hn) a
    have h2 := hN₁ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_pow,
      ← div_eq_mul_one_div] at h2
    exact lt_of_le_of_lt h1 h2
  refine (tendsto_tprod_monicIrredPoly p hc₁ hP_inf_ge hmult hC herrP).add ?_
  refine tendsto_sum_finset Finset.univ fun a _ ↦ ?_
  exact (hQ_tendsto a).mul
    (tendsto_tprod_monicIrredPoly_ne_linear p a hc₁ hP_inf_ge hmult hC herrP)

/-- Uniform-in-prime relative error bound (`eq:HugeLog` and `eq:SnappyDen`): there exists `c₇ : ℕ`
depending only on `(c₁, C, N₀)` such that for every prime `p` and every `n > c₇ + 1`,
`(1 - 1 / p ^ (n - c₇)) * ∏' β, P_inf β ≤ ∏' β, P n β ≤ (1 + 1 / p ^ (n - c₇)) * ∏' β, P_inf β`.
-/
theorem exists_uniform_prime_tprod_bounds {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) (N₀ : ℕ) :
    ∃ c₇ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
      {P : ℕ → MonicIrredPoly (ZMod p) → ℝ} {P_inf : MonicIrredPoly (ZMod p) → ℝ},
      (∀ β, c₁ ≤ P_inf β) → Multipliable P_inf →
      (∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ β, |P n β - P_inf β| ≤ C / ((p : ℝ) ^ β.1.natDegree) ^ n) →
      ∀ ⦃n : ℕ⦄, c₇ + 1 < n →
        (1 - 1 / (p : ℝ) ^ (n - c₇)) * (∏' β, P_inf β) ≤ (∏' β, P n β) ∧
          (∏' β, P n β) ≤ (1 + 1 / (p : ℝ) ^ (n - c₇)) * (∏' β, P_inf β) := by
  set K : ℝ := C / c₁
  have hK_pos : 0 < K := div_pos hC hc₁
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (4 * K)
  refine ⟨max N₀ (M₁ + 2), fun p _ {P P_inf} hP_inf_ge hmult herr n hn ↦ ?_⟩
  let c₇ : ℕ := max N₀ (M₁ + 2)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ (M₁ + 2)) (by omega : c₇ ≤ n)
  have hnM : M₁ + 2 ≤ c₇ := le_max_right N₀ (M₁ + 2)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hsum_pow, htsum_pow⟩ := summable_and_tsum_monicIrred_pow_le p hn2
  let r : MonicIrredPoly (ZMod p) → ℝ := fun β ↦ K * (1 / ((p : ℝ) ^ β.1.natDegree) ^ n)
  have hr_sum : Summable r := hsum_pow.mul_left K
  have h4K_le : 4 * K ≤ (p : ℝ) ^ (M₁ + 1) :=
    hM₁.le.trans (nat_le_prime_pow_succ hp2)
  have h2S_le : (4 * K) / (p : ℝ) ^ (n - 1) ≤ 1 / (p : ℝ) ^ (n - c₇) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 4 * K * (p : ℝ) ^ (n - c₇)
        ≤ (p : ℝ) ^ (M₁ + 1) * (p : ℝ) ^ (n - c₇) :=
          mul_le_mul_of_nonneg_right h4K_le (by positivity)
      _ = (p : ℝ) ^ (M₁ + 1 + (n - c₇)) := (pow_add _ _ _).symm
      _ ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have htsum_r : 2 * (∑' β, r β) ≤ 1 / (p : ℝ) ^ (n - c₇) := by
    rw [tsum_mul_left]
    calc 2 * (K * ∑' (β : MonicIrredPoly (ZMod p)), 1 / ((p : ℝ) ^ β.1.natDegree) ^ n)
        ≤ 2 * (K * (2 / (p : ℝ) ^ (n - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_pow hK_pos.le) (by norm_num)
      _ = (4 * K) / (p : ℝ) ^ (n - 1) := by ring
      _ ≤ 1 / (p : ℝ) ^ (n - c₇) := h2S_le
  have hinv_quarter : 1 / (p : ℝ) ^ (n - c₇) ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ ≤ (p : ℝ) ^ (n - c₇) := pow_le_pow_right₀ (by linarith) (by omega)
  have htsum_half : (∑' β, r β) ≤ 1 / 2 := by linarith
  have hr1 : ∀ β, r β ≤ 1 := fun β ↦
    (hr_sum.le_tsum β (fun _ _ ↦ by dsimp [r]; positivity)).trans (by linarith)
  let u : MonicIrredPoly (ZMod p) → ℝ := fun β ↦ P n β / P_inf β
  have hu_err : ∀ β, |u β - 1| ≤ r β := fun β ↦ by
    have hpos : 0 < P_inf β := hc₁.trans_le (hP_inf_ge β)
    have heq : u β - 1 = (P n β - P_inf β) / P_inf β := by simp [u, sub_div, hpos.ne']
    rw [heq, abs_div, abs_of_pos hpos]
    calc |P n β - P_inf β| / P_inf β
        ≤ (C / ((p : ℝ) ^ β.1.natDegree) ^ n) / c₁ :=
          div_le_div₀ (by positivity) (herr hn0 β) hc₁ (hP_inf_ge β)
      _ = r β := by simp [r, K]; ring
  obtain ⟨hu_mult, hlow, hhigh⟩ := multipliable_and_tprod_perturbation_bounds hr_sum
    (fun _ ↦ by positivity) hr1 hu_err
  have hu_low : 1 - 1 / (p : ℝ) ^ (n - c₇) ≤ ∏' β, u β := by
    have : 0 ≤ ∑' β, r β := tsum_nonneg fun _ ↦ by positivity
    linarith
  have hu_high : (∏' β, u β) ≤ 1 + 1 / (p : ℝ) ^ (n - c₇) := by
    have hexp := exp_le_one_add_two_mul (tsum_nonneg fun _ ↦ by positivity) htsum_half
    linarith [hhigh.trans hexp]
  have hP_tprod_nonneg : 0 ≤ ∏' β, P_inf β :=
    ge_of_tendsto' hmult.hasProd fun F ↦
      Finset.prod_nonneg fun β _ ↦ (hc₁.trans_le (hP_inf_ge β)).le
  have hprod : (∏' β, P n β) = (∏' β, u β) * (∏' β, P_inf β) := by
    have h := (hu_mult.hasProd.mul hmult.hasProd).tprod_eq
    have hpt : (fun β ↦ u β * P_inf β) = P n := by
      ext β; exact div_mul_cancel₀ (P n β) (hc₁.trans_le (hP_inf_ge β)).ne'
    rwa [hpt] at h
  rw [hprod]
  exact ⟨mul_le_mul_of_nonneg_right hu_low hP_tprod_nonneg,
    mul_le_mul_of_nonneg_right hu_high hP_tprod_nonneg⟩

/-- Uniform-in-prime relative error bound (`eq:SpikyPug`, `eq:SnappyDen`, `eq:MadForce`) for the
combined sum-of-products `(∏' β, P n β) + ∑ a : ZMod p, Q n a * ∏'_{β ≠ X - C a} P n β.1`. -/
theorem exists_uniform_prime_tprod_add_sum_bounds {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C)
    (d₀ N₀ : ℕ) :
    ∃ c₇ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
      {P : ℕ → MonicIrredPoly (ZMod p) → ℝ} {P_inf : MonicIrredPoly (ZMod p) → ℝ}
      {Q : ℕ → ZMod p → ℝ} {Q_inf : ZMod p → ℝ},
      (∀ β, c₁ ≤ P_inf β) → Multipliable P_inf → (∀ a, 0 ≤ Q_inf a) →
      (∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ β, |P n β - P_inf β| ≤ C / ((p : ℝ) ^ β.1.natDegree) ^ n) →
      (∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ a, |Q n a - Q_inf a| ≤ (C / (p : ℝ) ^ (n - d₀)) * Q_inf a) →
      ∀ ⦃n : ℕ⦄, c₇ + 1 < n →
        let W_n := (∏' β, P n β) + ∑ a : ZMod p, Q n a *
          ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            P n β.1
        let W_inf := (∏' β, P_inf β) + ∑ a : ZMod p, Q_inf a *
          ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
            P_inf β.1
        (1 - 1 / (p : ℝ) ^ (n - c₇)) * W_inf ≤ W_n ∧
          W_n ≤ (1 + 1 / (p : ℝ) ^ (n - c₇)) * W_inf := by
  set K : ℝ := C / c₁ + C
  have hK_pos : 0 < K := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (12 * K)
  let c₇ : ℕ := max N₀ (max (d₀ + M₁ + 2) (M₁ + 3))
  refine ⟨c₇, fun p _ {P P_inf Q Q_inf} hP_inf_ge hmult hQ_nonneg herrP herrQ n hn ↦ ?_⟩
  dsimp only
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (by omega : c₇ ≤ n)
  have hdM : d₀ + M₁ + 2 ≤ c₇ := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : M₁ + 3 ≤ c₇ := (le_max_right _ _).trans (le_max_right _ _)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hsum_pow, htsum_pow⟩ := summable_and_tsum_monicIrred_pow_le p hn2
  have h12K_le : 12 * K ≤ (p : ℝ) ^ (M₁ + 1) :=
    hM₁.le.trans (nat_le_prime_pow_succ hp2)
  let δ : ℝ := 1 / (p : ℝ) ^ (n - c₇)
  have hδ_pos : 0 < δ := by positivity
  have hδ_quarter : δ ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ ≤ (p : ℝ) ^ (n - c₇) := pow_le_pow_right₀ (by linarith) (by omega)
  let rP : MonicIrredPoly (ZMod p) → ℝ := fun β ↦ (C / c₁) * (1 / ((p : ℝ) ^ β.1.natDegree) ^ n)
  have hrP_sum : Summable rP := hsum_pow.mul_left (C / c₁)
  have h2rP_le : 2 * (∑' β, rP β) ≤ δ / 3 := by
    rw [tsum_mul_left]
    have h1 : 2 * ((C / c₁) * (∑' (β : MonicIrredPoly (ZMod p)),
        1 / ((p : ℝ) ^ β.1.natDegree) ^ n)) ≤ (4 * K) / (p : ℝ) ^ (n - 1) := by
      have hCc : C / c₁ ≤ K := by simp [K]; linarith
      have ht_nonneg : 0 ≤ ∑' (β : MonicIrredPoly (ZMod p)),
          1 / ((p : ℝ) ^ β.1.natDegree) ^ n := tsum_nonneg fun _ ↦ by positivity
      calc 2 * ((C / c₁) * (∑' (β : MonicIrredPoly (ZMod p)), 1 / ((p : ℝ) ^ β.1.natDegree) ^ n))
          ≤ 2 * (K * (2 / (p : ℝ) ^ (n - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hCc htsum_pow ht_nonneg hK_pos.le) (by norm_num)
        _ = (4 * K) / (p : ℝ) ^ (n - 1) := by ring
    refine h1.trans ?_
    change (4 * K) / (p : ℝ) ^ (n - 1) ≤ (1 / (p : ℝ) ^ (n - c₇)) / 3
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 4 * K * ((p : ℝ) ^ (n - c₇) * 3)
        = (12 * K) * (p : ℝ) ^ (n - c₇) := by ring
      _ ≤ (p : ℝ) ^ (M₁ + 1) * (p : ℝ) ^ (n - c₇) :=
          mul_le_mul_of_nonneg_right h12K_le (by positivity)
      _ = (p : ℝ) ^ (M₁ + 1 + (n - c₇)) := (pow_add _ _ _).symm
      _ ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hrP_half : (∑' β, rP β) ≤ 1 / 2 := by linarith
  have hrP1 : ∀ β, rP β ≤ 1 := fun β ↦
    (hrP_sum.le_tsum β (fun _ _ ↦ by dsimp [rP]; positivity)).trans (by linarith)
  let u : MonicIrredPoly (ZMod p) → ℝ := fun β ↦ P n β / P_inf β
  have hu_err : ∀ β, |u β - 1| ≤ rP β := fun β ↦ by
    have hpos : 0 < P_inf β := hc₁.trans_le (hP_inf_ge β)
    have heq : u β - 1 = (P n β - P_inf β) / P_inf β := by simp [u, sub_div, hpos.ne']
    rw [heq, abs_div, abs_of_pos hpos]
    calc |P n β - P_inf β| / P_inf β
        ≤ (C / ((p : ℝ) ^ β.1.natDegree) ^ n) / c₁ :=
          div_le_div₀ (by positivity) (herrP hn0 β) hc₁ (hP_inf_ge β)
      _ = rP β := by simp [rP]; ring
  obtain ⟨hu_mult, hu_low0, hu_high0⟩ := multipliable_and_tprod_perturbation_bounds hrP_sum
    (fun _ ↦ by positivity) hrP1 hu_err
  have hP_tprod_nonneg : 0 ≤ ∏' β, P_inf β :=
    ge_of_tendsto' hmult.hasProd fun F ↦
      Finset.prod_nonneg fun β _ ↦ (hc₁.trans_le (hP_inf_ge β)).le
  have hP_prod_eq : (∏' β, P n β) = (∏' β, u β) * (∏' β, P_inf β) := by
    have h := (hu_mult.hasProd.mul hmult.hasProd).tprod_eq
    have hpt : (fun β ↦ u β * P_inf β) = P n := by
      ext β; exact div_mul_cancel₀ (P n β) (hc₁.trans_le (hP_inf_ge β)).ne'
    rwa [hpt] at h
  have hrP_nonneg : 0 ≤ ∑' β, rP β := tsum_nonneg fun _ ↦ by positivity
  have hexp_rP := exp_le_one_add_two_mul hrP_nonneg hrP_half
  have hmain_low : (1 - δ) * (∏' β, P_inf β) ≤ ∏' β, P n β := by
    rw [hP_prod_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) hP_tprod_nonneg
  have hmain_high : (∏' β, P n β) ≤ (1 + δ) * (∏' β, P_inf β) := by
    rw [hP_prod_eq]
    exact mul_le_mul_of_nonneg_right (by linarith [hu_high0.trans hexp_rP]) hP_tprod_nonneg
  have hQ_rel_le : C / (p : ℝ) ^ (n - d₀) ≤ δ / 3 := by
    change C / (p : ℝ) ^ (n - d₀) ≤ (1 / (p : ℝ) ^ (n - c₇)) / 3
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc C * ((p : ℝ) ^ (n - c₇) * 3)
        = (3 * C) * (p : ℝ) ^ (n - c₇) := by ring
      _ ≤ (12 * K) * (p : ℝ) ^ (n - c₇) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [K]; have : 0 ≤ C / c₁ := by positivity
          linarith
      _ ≤ (p : ℝ) ^ (M₁ + 1) * (p : ℝ) ^ (n - c₇) :=
          mul_le_mul_of_nonneg_right h12K_le (by positivity)
      _ = (p : ℝ) ^ (M₁ + 1 + (n - c₇)) := (pow_add _ _ _).symm
      _ ≤ (p : ℝ) ^ (n - d₀) := pow_le_pow_right₀ (by linarith) (by omega)
  have hterm_bounds : ∀ a : ZMod p,
      let T_n := Q n a *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }), P n β.1
      let T_inf := Q_inf a *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }), P_inf β.1
      (1 - δ) * T_inf ≤ T_n ∧ T_n ≤ (1 + δ) * T_inf := fun a ↦ by
    dsimp only
    let SubA := { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }
    let rA : SubA → ℝ := fun β ↦ rP β.1
    have hrA_sum : Summable rA := hrP_sum.comp_injective Subtype.val_injective
    have htsum_rA : (∑' β : SubA, rA β) ≤ ∑' β, rP β :=
      Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ ↦ by dsimp [rP]; positivity) (fun _ ↦ le_rfl) hrA_sum hrP_sum
    obtain ⟨huA_mult, huA_low0, huA_high0⟩ := multipliable_and_tprod_perturbation_bounds hrA_sum
      (fun _ ↦ by positivity) (fun β ↦ hrP1 β.1) (fun β ↦ hu_err β.1)
    have hrA_nonneg : 0 ≤ ∑' β : SubA, rA β := tsum_nonneg fun _ ↦ by positivity
    have huA_low : 1 - δ / 3 ≤ ∏' β : SubA, u β.1 := by linarith
    have huA_high : (∏' β : SubA, u β.1) ≤ 1 + δ / 3 := by
      have hexpA := exp_le_one_add_two_mul hrA_nonneg (htsum_rA.trans hrP_half)
      linarith [huA_high0.trans hexpA]
    let β₀ : MonicIrredPoly (ZMod p) := linearMonicIrredPoly a
    let eSub : SubA ≃ { β : MonicIrredPoly (ZMod p) // β ≠ β₀ } :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [β₀, Subtype.ext_iff]
    have hPA_mult : Multipliable (fun β : SubA ↦ P_inf β.1) :=
      (eSub.multipliable_iff.mpr
        (multipliable_subtype_ne hmult (hc₁.trans_le (hP_inf_ge β₀)).ne'))
    have hPA_nonneg : 0 ≤ ∏' β : SubA, P_inf β.1 :=
      ge_of_tendsto' hPA_mult.hasProd fun F ↦
        Finset.prod_nonneg fun β _ ↦ (hc₁.trans_le (hP_inf_ge β.1)).le
    have hPA_eq : (∏' β : SubA, P n β.1) = (∏' β : SubA, u β.1) * (∏' β : SubA, P_inf β.1) := by
      have h := (huA_mult.hasProd.mul hPA_mult.hasProd).tprod_eq
      have hpt : (fun β : SubA ↦ u β.1 * P_inf β.1) = fun β : SubA ↦ P n β.1 := by
        ext β; exact div_mul_cancel₀ (P n β.1) (hc₁.trans_le (hP_inf_ge β.1)).ne'
      rwa [hpt] at h
    have hQa_err := herrQ hn0 a
    have hQa_low : (1 - δ / 3) * Q_inf a ≤ Q n a := by
      have h1 := (abs_le.mp hQa_err).1
      have h2 := mul_le_mul_of_nonneg_right hQ_rel_le (hQ_nonneg a)
      linarith
    have hQa_high : Q n a ≤ (1 + δ / 3) * Q_inf a := by
      have h1 := (abs_le.mp hQa_err).2
      have h2 := mul_le_mul_of_nonneg_right hQ_rel_le (hQ_nonneg a)
      linarith
    rw [hPA_eq]
    have hQa_nonneg : 0 ≤ (1 - δ / 3) * Q_inf a :=
      mul_nonneg (by linarith) (hQ_nonneg a)
    have huA_nonneg : 0 ≤ 1 - δ / 3 := by linarith
    refine ⟨?_, ?_⟩
    · have hm : ((1 - δ / 3) * Q_inf a) * ((1 - δ / 3) * (∏' β : SubA, P_inf β.1)) ≤
          Q n a * ((∏' β : SubA, u β.1) * (∏' β : SubA, P_inf β.1)) :=
        mul_le_mul hQa_low (mul_le_mul_of_nonneg_right huA_low hPA_nonneg)
          (mul_nonneg huA_nonneg hPA_nonneg) (hQa_nonneg.trans hQa_low)
      have hsq : 1 - δ ≤ (1 - δ / 3) * (1 - δ / 3) := by nlinarith
      have hprod_nonneg : 0 ≤ Q_inf a * (∏' β : SubA, P_inf β.1) :=
        mul_nonneg (hQ_nonneg a) hPA_nonneg
      calc (1 - δ) * (Q_inf a * ∏' β : SubA, P_inf β.1)
          ≤ ((1 - δ / 3) * (1 - δ / 3)) * (Q_inf a * ∏' β : SubA, P_inf β.1) :=
            mul_le_mul_of_nonneg_right hsq hprod_nonneg
        _ = ((1 - δ / 3) * Q_inf a) * ((1 - δ / 3) * ∏' β : SubA, P_inf β.1) := by ring
        _ ≤ Q n a * ((∏' β : SubA, u β.1) * ∏' β : SubA, P_inf β.1) := hm
    · have hm : Q n a * ((∏' β : SubA, u β.1) * (∏' β : SubA, P_inf β.1)) ≤
          ((1 + δ / 3) * Q_inf a) * ((1 + δ / 3) * (∏' β : SubA, P_inf β.1)) :=
        mul_le_mul hQa_high (mul_le_mul_of_nonneg_right huA_high hPA_nonneg)
          (mul_nonneg (huA_nonneg.trans huA_low) hPA_nonneg)
          (mul_nonneg (by linarith) (hQ_nonneg a))
      have hsq : (1 + δ / 3) * (1 + δ / 3) ≤ 1 + δ := by nlinarith [hδ_quarter]
      have hprod_nonneg : 0 ≤ Q_inf a * (∏' β : SubA, P_inf β.1) :=
        mul_nonneg (hQ_nonneg a) hPA_nonneg
      calc Q n a * ((∏' β : SubA, u β.1) * ∏' β : SubA, P_inf β.1)
          ≤ ((1 + δ / 3) * Q_inf a) * ((1 + δ / 3) * ∏' β : SubA, P_inf β.1) := hm
        _ = ((1 + δ / 3) * (1 + δ / 3)) * (Q_inf a * ∏' β : SubA, P_inf β.1) := by ring
        _ ≤ (1 + δ) * (Q_inf a * ∏' β : SubA, P_inf β.1) :=
            mul_le_mul_of_nonneg_right hsq hprod_nonneg
  have hsum_low : (1 - δ) * (∑ a : ZMod p, Q_inf a *
      ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        P_inf β.1) ≤
      ∑ a : ZMod p, Q n a *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          P n β.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ (hterm_bounds a).1
  have hsum_high : (∑ a : ZMod p, Q n a *
      ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        P n β.1) ≤
      (1 + δ) * (∑ a : ZMod p, Q_inf a *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          P_inf β.1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ (hterm_bounds a).2
  exact ⟨by linarith, by linarith⟩

/-- Uniform-over-primes multi-prime infinite-product limit interchange (`eq:MadForce`) over an
arbitrary set of primes `PSet : Set Nat.Primes`: if `0 < c₀ ≤ W_inf p`,
`Multipliable (fun p : PSet ↦ W_inf p.1)`, and
`(1 - 1 / p ^ (n - c₇)) * W_inf p ≤ W n p ≤ (1 + 1 / p ^ (n - c₇)) * W_inf p` for all `n > c₇ + 1`,
then `∏' p : PSet, W n p.1 → ∏' p : PSet, W_inf p.1` as `n → ∞`. -/
theorem tendsto_tprod_primes_of_uniform_rel_bounds (PSet : Set Nat.Primes)
    {W : ℕ → Nat.Primes → ℝ} {W_inf : Nat.Primes → ℝ}
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hW_inf_ge : ∀ p : PSet, c₀ ≤ W_inf p.1)
    (hmult : Multipliable (fun p : PSet ↦ W_inf p.1)) (c₇ : ℕ)
    (hbound : ∀ ⦃n : ℕ⦄, c₇ + 1 < n → ∀ p : PSet,
      (1 - 1 / (p.1.1 : ℝ) ^ (n - c₇)) * W_inf p.1 ≤ W n p.1 ∧
        W n p.1 ≤ (1 + 1 / (p.1.1 : ℝ) ^ (n - c₇)) * W_inf p.1) :
    Tendsto (fun n ↦ ∏' p : PSet, W n p.1) atTop (𝓝 (∏' p : PSet, W_inf p.1)) := by
  have hinj : Function.Injective (fun p : PSet ↦ (p.1.1 : ℕ)) :=
    Nat.Primes.coe_nat_injective.comp Subtype.val_injective
  have hsum_sq : Summable (fun p : PSet ↦ 1 / (p.1.1 : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective hinj
  let C₂ : ℝ := ∑' p : PSet, 1 / (p.1.1 : ℝ) ^ 2
  have hsum_k : ∀ {k : ℕ}, 2 ≤ k → Summable (fun p : PSet ↦ 1 / (p.1.1 : ℝ) ^ k) ∧
      (∑' p : PSet, 1 / (p.1.1 : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ (k - 2) * C₂ := fun {k} hk ↦ by
    have hs : Summable (fun p : PSet ↦ 1 / (p.1.1 : ℝ) ^ k) :=
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k)).comp_injective hinj
    refine ⟨hs, ?_⟩
    have hpt : ∀ p : PSet, 1 / (p.1.1 : ℝ) ^ k ≤
        (1 / 2 : ℝ) ^ (k - 2) * (1 / (p.1.1 : ℝ) ^ 2) := fun p ↦ by
      have hp2 : (2 : ℝ) ≤ (p.1.1 : ℝ) := Nat.ofNat_le_cast.mpr p.1.2.two_le
      have hp_pos : (0 : ℝ) < (p.1.1 : ℝ) := by linarith
      rw [one_div_pow, one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (2 : ℝ) ^ (k - 2) * (p.1.1 : ℝ) ^ 2
          ≤ (p.1.1 : ℝ) ^ (k - 2) * (p.1.1 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp2 _) (by positivity)
        _ = (p.1.1 : ℝ) ^ (k - 2 + 2) := (pow_add _ _ _).symm
        _ = (p.1.1 : ℝ) ^ k := by congr 1; omega
    calc (∑' p : PSet, 1 / (p.1.1 : ℝ) ^ k)
        ≤ ∑' p : PSet, (1 / 2 : ℝ) ^ (k - 2) * (1 / (p.1.1 : ℝ) ^ 2) :=
          Summable.tsum_le_tsum hpt hs (hsum_sq.mul_left _)
      _ = (1 / 2 : ℝ) ^ (k - 2) * C₂ := tsum_mul_left
  let E : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n - c₇ - 2) * C₂
  let u : ℕ → PSet → ℝ := fun n p ↦ W n p.1 / W_inf p.1
  have hstep : ∀ ⦃n : ℕ⦄, c₇ + 1 < n →
      1 - E n ≤ (∏' p : PSet, u n p) ∧ (∏' p : PSet, u n p) ≤ Real.exp (E n) ∧
        (∏' p : PSet, W n p.1) = (∏' p : PSet, u n p) * (∏' p : PSet, W_inf p.1) := fun n hn ↦ by
    obtain ⟨hs, hts⟩ := hsum_k (k := n - c₇) (by omega)
    have hr1 : ∀ p : PSet, 1 / (p.1.1 : ℝ) ^ (n - c₇) ≤ 1 := fun p ↦ by
      have hp1 : (1 : ℝ) ≤ (p.1.1 : ℝ) := by exact_mod_cast p.1.2.one_lt.le
      have hp_pos : (0 : ℝ) < (p.1.1 : ℝ) := by linarith
      exact div_le_one_of_le₀ (one_le_pow₀ hp1) (by positivity)
    have hu_err : ∀ p : PSet, |u n p - 1| ≤ 1 / (p.1.1 : ℝ) ^ (n - c₇) := fun p ↦ by
      have hpos : 0 < W_inf p.1 := hc₀.trans_le (hW_inf_ge p)
      obtain ⟨hb1, hb2⟩ := hbound hn p
      rw [abs_le]
      exact ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hpos]; linarith,
        by rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith⟩
    obtain ⟨hu_mult, hlow, hhigh⟩ := multipliable_and_tprod_perturbation_bounds hs
      (fun _ ↦ by positivity) hr1 hu_err
    have hprod := (hu_mult.hasProd.mul hmult.hasProd).tprod_eq
    have hpt : (fun p : PSet ↦ u n p * W_inf p.1) = fun p : PSet ↦ W n p.1 := by
      ext p; exact div_mul_cancel₀ (W n p.1) (hc₀.trans_le (hW_inf_ge p)).ne'
    rw [hpt] at hprod
    have hE_eq : (1 / 2 : ℝ) ^ (n - c₇ - 2) * C₂ = E n := rfl
    exact ⟨by linarith, hhigh.trans (Real.exp_le_exp.mpr hts), hprod⟩
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * C₂) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const C₂
    exact ht.comp (tendsto_sub_atTop_nat (c₇ + 2))
  have hu_tendsto : Tendsto (fun n ↦ ∏' p : PSet, u n p) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hE_tendsto)
      (by simpa using (Real.continuous_exp.tendsto 0).comp hE_tendsto) ?_ ?_
    · filter_upwards [eventually_gt_atTop (c₇ + 1)] with n hn; exact (hstep hn).1
    · filter_upwards [eventually_gt_atTop (c₇ + 1)] with n hn; exact (hstep hn).2.1
  have hmul := hu_tendsto.mul_const (∏' p : PSet, W_inf p.1)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (c₇ + 1)] with n hn
  exact (hstep hn).2.2.symm

/-! ### Part 3: Exact Euler-product evaluations for walk and discriminant densities -/

private lemma one_fourth_le_tprod_inv_pow {q : ℝ} (hq : 2 ≤ q) {m : ℕ → ℕ}
    (hm : ∀ i, i + 2 ≤ m i) :
    Summable (fun i : ℕ ↦ 1 / q ^ m i) ∧
      (∑' i : ℕ, 1 / q ^ m i) ≤ 2 / q ^ 2 ∧
      1 / 4 ≤ (∏' i : ℕ, (1 - 1 / q ^ m i)) ∧
      (∏' i : ℕ, (1 - 1 / q ^ m i)) ≤ 1 := by
  have hr_lt : 1 / q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hdom : Summable (fun i : ℕ ↦ (1 / q ^ 2) * (1 / q) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have hpt : ∀ i : ℕ, 1 / q ^ m i ≤ (1 / q ^ 2) * (1 / q) ^ i := fun i ↦ by
    rw [one_div_pow, one_div_mul_one_div, ← pow_add, add_comm 2 i]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (hm i))
  have hsum : Summable (fun i : ℕ ↦ 1 / q ^ m i) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
  have hinv2 : (1 - 1 / q)⁻¹ ≤ 2 := by
    have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ 1 - 1 / q)
    simpa [one_div] using h
  have htsum : (∑' i : ℕ, 1 / q ^ m i) ≤ 2 / q ^ 2 := by
    calc (∑' i : ℕ, 1 / q ^ m i)
        ≤ ∑' i : ℕ, (1 / q ^ 2) * (1 / q) ^ i := Summable.tsum_le_tsum hpt hsum hdom
      _ = (1 / q ^ 2) * (1 - 1 / q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      _ ≤ (1 / q ^ 2) * 2 := mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = 2 / q ^ 2 := by ring
  obtain ⟨_, hle1, _⟩ := tprod_one_sub_bounds (a := fun i ↦ 1 / q ^ m i)
    (fun _ ↦ by positivity)
    (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hsum
  have hsplit := tprod_one_sub_eq_prod_range_mul_shift (a := fun i ↦ 1 / q ^ m i)
    (fun _ ↦ by positivity) hsum 1
  have hm0 : (4 : ℝ) ≤ q ^ m 0 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
      _ ≤ q ^ m 0 := pow_le_pow_right₀ (by linarith) (hm 0)
  have h0_ge : 3 / 4 ≤ 1 - 1 / q ^ m 0 := by
    have : 1 / q ^ m 0 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm0
    linarith
  have hdom_tail : Summable (fun j : ℕ ↦ (1 / q ^ 3) * (1 / q) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have hpt_tail : ∀ j : ℕ, 1 / q ^ m (j + 1) ≤ (1 / q ^ 3) * (1 / q) ^ j := fun j ↦ by
    rw [one_div_pow, one_div_mul_one_div, ← pow_add]
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) ?_)
    have := hm (j + 1); omega
  have hsum_tail : Summable (fun j : ℕ ↦ 1 / q ^ m (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hts_tail : (∑' j : ℕ, 1 / q ^ m (j + 1)) ≤ 1 / 4 := by
    have hq3 : (8 : ℝ) ≤ q ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ q ^ 3 := pow_le_pow_left₀ (by positivity) hq 3
    have hinv8 : 1 / q ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hq3
    calc (∑' j : ℕ, 1 / q ^ m (j + 1))
        ≤ ∑' j : ℕ, (1 / q ^ 3) * (1 / q) ^ j :=
          Summable.tsum_le_tsum hpt_tail hsum_tail hdom_tail
      _ = (1 / q ^ 3) * (1 - 1 / q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      _ ≤ (1 / 8) * 2 := mul_le_mul hinv8 hinv2 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  obtain ⟨_, _, htail_ge⟩ := tprod_one_sub_bounds (a := fun j ↦ 1 / q ^ m (j + 1))
    (fun _ ↦ by positivity)
    (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hsum_tail
  have hprod_ge : 1 / 4 ≤ (∏' i : ℕ, (1 - 1 / q ^ m i)) := by
    rw [hsplit, Finset.prod_range_one]
    have ht : 3 / 4 ≤ ∏' j : ℕ, (1 - 1 / q ^ m (j + 1)) := by linarith
    nlinarith
  exact ⟨hsum, htsum, hprod_ge, hle1⟩

/-- Iterated infinite-product Fubini identity over `MonicIrredPoly (ZMod p)` and `ℕ`: for any
exponent sequence `m : ℕ → ℕ` with `i + 2 ≤ m i`,
`∏' β : MonicIrredPoly (ZMod p), (∏' i : ℕ, (1 - 1 / (p ^ deg β) ^ m i))` equals
`∏' i : ℕ, (1 - 1 / p ^ (m i - 1))` and is `Multipliable`. -/
theorem multipliable_and_tprod_monicIrredPoly_tprod_one_sub_pow (p : ℕ) [Fact p.Prime]
    {m : ℕ → ℕ} (hm : ∀ i, i + 2 ≤ m i) :
    Multipliable (fun β : MonicIrredPoly (ZMod p) ↦
      ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m i)) ∧
      (∏' β : MonicIrredPoly (ZMod p),
        (∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m i))) =
        ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (m i - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq2 : ∀ β : MonicIrredPoly (ZMod p), 2 ≤ (p : ℝ) ^ β.1.natDegree := fun β ↦ by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by positivity) hp2 1
      _ ≤ (p : ℝ) ^ β.1.natDegree := pow_le_pow_right₀ (by linarith) β.2.2.natDegree_pos
  let G_inf : MonicIrredPoly (ZMod p) → ℝ := fun β ↦
    ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m i)
  let G : ℕ → MonicIrredPoly (ZMod p) → ℝ := fun N β ↦
    ∏ i ∈ Finset.range N, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m i)
  obtain ⟨hsum_deg2, _⟩ := summable_and_tsum_monicIrred_pow_le p (n := 2) (by norm_num)
  have hG_mult : Multipliable G_inf := by
    have hnorm : Summable (fun β ↦ ‖1 - G_inf β‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun β ↦ ?_) (hsum_deg2.mul_left 2)
      set q : ℝ := (p : ℝ) ^ β.1.natDegree
      have hq : 2 ≤ q := hq2 β
      obtain ⟨hsum_i, htsum_i, _, hle1⟩ := one_fourth_le_tprod_inv_pow hq hm
      obtain ⟨_, _, hge_sub⟩ := tprod_one_sub_bounds (a := fun i ↦ 1 / q ^ m i)
        (fun _ ↦ by positivity)
        (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hsum_i
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hle1)]
      have h1 : 1 - G_inf β ≤ 2 / q ^ 2 := by
        change 1 - (∏' i : ℕ, (1 - 1 / q ^ m i)) ≤ 2 / q ^ 2; linarith
      exact h1.trans_eq (by ring)
    exact (multipliable_one_sub_of_summable hnorm).congr fun β ↦ by ring
  refine ⟨hG_mult, ?_⟩
  have hG_ge : ∀ β, (1 / 4 : ℝ) ≤ G_inf β := fun β ↦
    (one_fourth_le_tprod_inv_pow (hq2 β) hm).2.2.1
  have herrG : ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ β,
      |G N β - G_inf β| ≤ 2 / ((p : ℝ) ^ β.1.natDegree) ^ N := fun N _ β ↦ by
    set q : ℝ := (p : ℝ) ^ β.1.natDegree
    have hq : 2 ≤ q := hq2 β
    obtain ⟨hsum_i, _, _, _⟩ := one_fourth_le_tprod_inv_pow hq hm
    have hsplit := tprod_one_sub_eq_prod_range_mul_shift
      (a := fun i ↦ 1 / q ^ m i) (fun _ ↦ by positivity) hsum_i N
    change |G N β - (∏' i : ℕ, (1 - 1 / q ^ m i))| ≤ 2 / q ^ N
    rw [hsplit]
    have hGN_bounds := prod_one_sub_bounds (Finset.range N) (fun i ↦ 1 / q ^ m i)
      (fun _ _ ↦ by positivity)
      (fun _ _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have hsum_tail : Summable (fun j : ℕ ↦ 1 / q ^ m (j + N)) :=
      (summable_nat_add_iff N).mpr hsum_i
    obtain ⟨_, htail1, htail_ge⟩ := tprod_one_sub_bounds
      (a := fun j ↦ 1 / q ^ m (j + N)) (fun _ ↦ by positivity)
      (fun _ ↦ div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)) hsum_tail
    have hr_lt : 1 / q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hdom_N : Summable (fun j : ℕ ↦ (1 / q ^ (N + 2)) * (1 / q) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
    have hpt_N : ∀ j : ℕ, 1 / q ^ m (j + N) ≤ (1 / q ^ (N + 2)) * (1 / q) ^ j := fun j ↦ by
      rw [one_div_pow, one_div_mul_one_div, ← pow_add]
      refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) ?_)
      have := hm (j + N); omega
    have hts_N : (∑' j : ℕ, 1 / q ^ m (j + N)) ≤ 2 / q ^ N := by
      have hinv2 : (1 - 1 / q)⁻¹ ≤ 2 := by
        have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ 1 - 1 / q)
        simpa [one_div] using h
      have hpow_le : 1 / q ^ (N + 2) ≤ 1 / q ^ N :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
      calc (∑' j : ℕ, 1 / q ^ m (j + N))
          ≤ ∑' j : ℕ, (1 / q ^ (N + 2)) * (1 / q) ^ j :=
            Summable.tsum_le_tsum hpt_N hsum_tail hdom_N
        _ = (1 / q ^ (N + 2)) * (1 - 1 / q)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
        _ ≤ (1 / q ^ N) * 2 := mul_le_mul hpow_le hinv2 (by positivity) (by positivity)
        _ = 2 / q ^ N := by ring
    set T := ∏' j : ℕ, (1 - 1 / q ^ m (j + N))
    have hdiff : G N β - G N β * T = G N β * (1 - T) := by ring
    rw [hdiff, abs_of_nonneg (mul_nonneg hGN_bounds.1 (sub_nonneg.mpr htail1))]
    calc G N β * (1 - T) ≤ 1 * (2 / q ^ N) :=
          mul_le_mul hGN_bounds.2.1 (by linarith) (sub_nonneg.mpr htail1) zero_le_one
      _ = 2 / q ^ N := one_mul _
  have ht_lhs := tendsto_tprod_monicIrredPoly p (by norm_num : (0 : ℝ) < 1 / 4) hG_ge hG_mult
    (by norm_num : (0 : ℝ) < 2) herrG
  have hGN_eval : ∀ N : ℕ, HasProd (G N) (∏ i ∈ Finset.range N, (1 - 1 / (p : ℝ) ^ (m i - 1))) := by
    intro N
    induction N with
    | zero =>
      change HasProd (fun _ : MonicIrredPoly (ZMod p) ↦ (1 : ℝ)) 1
      exact hasProd_one
    | succ N ih =>
      have hfactor : HasProd
          (fun β : MonicIrredPoly (ZMod p) ↦ 1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m N)
          (1 - 1 / (p : ℝ) ^ (m N - 1)) := by
        have hmN : 2 ≤ m N := by have := hm N; omega
        have heq : (fun β : MonicIrredPoly (ZMod p) ↦ 1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m N) =
            fun β : MonicIrredPoly (ZMod p) ↦ 1 - 1 / (p : ℝ) ^ (β.1.natDegree * m N) := by
          ext β; rw [pow_mul]
        rw [heq, ← tprod_monicIrredPoly_one_sub_pow p hmN]
        exact (multipliable_zetaEulerFactor_nat p hmN).hasProd
      have hmul := ih.mul hfactor
      rw [← Finset.prod_range_succ] at hmul
      have hfun : (fun β ↦ G N β * (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m N)) = G (N + 1) := by
        ext β; exact (Finset.prod_range_succ _ N).symm
      rwa [hfun] at hmul
  have hm_minus : Summable (fun i : ℕ ↦ 1 / (p : ℝ) ^ (m i - 1)) := by
    have hr_lt : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    have hdom : Summable (fun i : ℕ ↦ (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hdom
    rw [one_div_pow, one_div_mul_one_div, ← pow_succ']
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) ?_)
    have := hm i; omega
  have hmult_rhs : Multipliable (fun i : ℕ ↦ 1 - 1 / (p : ℝ) ^ (m i - 1)) :=
    multipliable_one_sub_of_nonneg (fun _ ↦ by positivity) hm_minus
  have ht_rhs : Tendsto (fun N ↦ ∏' β, G N β) atTop
      (𝓝 (∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (m i - 1)))) :=
    hmult_rhs.hasProd.tendsto_prod_nat.congr fun N ↦ ((hGN_eval N).tprod_eq).symm
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-- Iterated infinite-product Fubini identity over `MonicIrredPoly (ZMod p)` and `ℕ` (value form).
-/
theorem tprod_monicIrredPoly_tprod_one_sub_pow (p : ℕ) [Fact p.Prime] {m : ℕ → ℕ}
    (hm : ∀ i, i + 2 ≤ m i) :
    (∏' β : MonicIrredPoly (ZMod p),
      (∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ m i))) =
      ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (m i - 1)) :=
  (multipliable_and_tprod_monicIrredPoly_tprod_one_sub_pow p hm).2

/-- Limiting `(W1)` local piece probability `(1 - 1 / q^2) ∏'_{i ≥ 0} (1 - 1 / q ^ (2(i+1) + 1))`
for the symmetric walk-matrix model over `R_{p, β}` (`q = p ^ deg β`). -/
noncomputable def walkSymPieceLimit (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) : ℝ :=
  (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ 2) *
    ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ (2 * (i + 1) + 1))

/-- Unfolding identity for `walkSymPieceLimit`. -/
theorem walkSymPieceLimit_def (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) :
    walkSymPieceLimit p β =
      (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ 2) *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ (2 * (i + 1) + 1)) := by
  rfl

/-- Limiting `1`-dimensional cokernel probability `(1 / p^2) (1 - 1 / p^2)^2 ∏'_{i ≥ 0} ...` at a
linear factor `X - C a` for the symmetric walk-matrix model. -/
noncomputable def walkSymLinearLimit (p : ℕ) : ℝ :=
  (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) ^ 2 *
    ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (i + 1) + 1))

/-- Unfolding identity for `walkSymLinearLimit`. -/
theorem walkSymLinearLimit_def (p : ℕ) :
    walkSymLinearLimit p =
      (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) ^ 2 *
        ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (i + 1) + 1)) := by
  rfl

/-- Multipliability of `walkSymPieceLimit p` over `MonicIrredPoly (ZMod p)`. -/
theorem multipliable_walkSymPieceLimit (p : ℕ) [Fact p.Prime] :
    Multipliable (walkSymPieceLimit p) := by
  have hm1 : Multipliable (fun β : MonicIrredPoly (ZMod p) ↦
      1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ 2) := by
    refine (multipliable_zetaEulerFactor_nat p (m := 2) (by norm_num)).congr fun β ↦ ?_
    rw [pow_mul]
  have hm2 := (multipliable_and_tprod_monicIrredPoly_tprod_one_sub_pow p
    (m := fun i ↦ 2 * (i + 1) + 1) (fun i ↦ by omega)).1
  exact (hm1.hasProd.mul hm2.hasProd).multipliable

/-- Evaluation (`eq:FastFog`) of `∏' β, walkSymPieceLimit p β` as
`(1 - 1 / p) * ∏' i, (1 - 1 / p ^ (2 * (i + 1)))`. -/
theorem tprod_walkSymPieceLimit (p : ℕ) [Fact p.Prime] :
    (∏' β : MonicIrredPoly (ZMod p), walkSymPieceLimit p β) =
      (1 - 1 / (p : ℝ)) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (i + 1))) := by
  have hp1 : HasProd (fun β : MonicIrredPoly (ZMod p) ↦
      1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ 2) (1 - 1 / (p : ℝ)) := by
    have heq : (fun β : MonicIrredPoly (ZMod p) ↦ 1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ 2) =
        fun β ↦ 1 - 1 / (p : ℝ) ^ (β.1.natDegree * 2) := by ext β; rw [pow_mul]
    rw [heq]
    have hval := tprod_monicIrredPoly_one_sub_pow p (m := 2) (by norm_num)
    simp only [Nat.reduceSub, pow_one] at hval
    exact hval ▸ (multipliable_zetaEulerFactor_nat p (m := 2) (by norm_num)).hasProd
  obtain ⟨hm2, hval2⟩ := multipliable_and_tprod_monicIrredPoly_tprod_one_sub_pow p
    (m := fun i ↦ 2 * (i + 1) + 1) (fun i ↦ by omega)
  simp only [Nat.add_sub_cancel] at hval2
  exact (hp1.mul (hval2 ▸ hm2.hasProd)).tprod_eq

/-- Evaluation (`eq:KnownFace`) of `(∏' β, walkSymPieceLimit p β) + ∑_{a ∈ ZMod p} ...` as
`(1 - 1 / p^2 - 1 / p^3 + 1 / p^4) * ∏' k, (1 - 1 / p ^ (2 * (k + 1)))`. -/
theorem tprod_add_sum_walkSymPieceLimit (p : ℕ) [Fact p.Prime] :
    (∏' β : MonicIrredPoly (ZMod p), walkSymPieceLimit p β) +
      (∑ a : ZMod p, walkSymLinearLimit p *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          walkSymPieceLimit p β.1) =
      (1 - 1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
        ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hmult := multipliable_walkSymPieceLimit p
  have hterm : ∀ a : ZMod p, walkSymLinearLimit p *
      (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        walkSymPieceLimit p β.1) =
      (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) * (∏' β, walkSymPieceLimit p β) := fun a ↦ by
    let β₀ : MonicIrredPoly (ZMod p) := linearMonicIrredPoly a
    let eSub : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
        { β : MonicIrredPoly (ZMod p) // β ≠ β₀ } :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [β₀, Subtype.ext_iff]
    have hβ₀_val : walkSymPieceLimit p β₀ =
        (1 - 1 / (p : ℝ) ^ 2) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (i + 1) + 1)) := by
      simp [walkSymPieceLimit, β₀]
    have htail_ge := (one_fourth_le_tprod_inv_pow hp2
      (m := fun i ↦ 2 * (i + 1) + 1) (fun i ↦ by omega)).2.2.1
    have h1p2 : 3 / 4 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have hβ₀_pos : 0 < walkSymPieceLimit p β₀ := by rw [hβ₀_val]; nlinarith
    have hrel : walkSymLinearLimit p =
        (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) * walkSymPieceLimit p β₀ := by
      rw [walkSymLinearLimit, hβ₀_val]; ring
    have heq : (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          walkSymPieceLimit p β.1) = ∏' (β : { β // β ≠ β₀ }), walkSymPieceLimit p β.1 :=
      eSub.tprod_eq (fun β : { β // β ≠ β₀ } ↦ walkSymPieceLimit p β.1)
    rw [heq, hrel, mul_assoc, mul_tprod_subtype_ne hmult hβ₀_pos.ne']
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, tprod_walkSymPieceLimit p]
  have halg : (1 - 1 / (p : ℝ)) + (p : ℝ) *
      ((1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ))) =
      1 - 1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 := by
    field_simp [hp0]; ring
  rw [← halg]; ring

/-- Limiting `(D1)` local piece probability `(1 + 1 / q) ∏'_{i ≥ 0} (1 - 1 / q ^ (2i + 1))` for the
discriminant model over `R_{p, β}` (`q = p ^ deg β`). -/
noncomputable def discPieceLimit1 (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) : ℝ :=
  (1 + 1 / (p : ℝ) ^ β.1.natDegree) *
    ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ (2 * i + 1))

/-- Unfolding identity for `discPieceLimit1`. -/
theorem discPieceLimit1_def (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) :
    discPieceLimit1 p β =
      (1 + 1 / (p : ℝ) ^ β.1.natDegree) *
        ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ (2 * i + 1)) := by
  rfl

/-- Limiting `(D2)` local piece probability `(1 / p^2) (1 - 1 / p) ∏'_{i ≥ 0} (1 - 1 / p ^ (2i+1))`
at a linear factor `X - C a` for the discriminant model. -/
noncomputable def discPieceLimit2 (p : ℕ) : ℝ :=
  (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ)) *
    ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * i + 1))

/-- Unfolding identity for `discPieceLimit2`. -/
theorem discPieceLimit2_def (p : ℕ) :
    discPieceLimit2 p =
      (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ)) *
        ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * i + 1)) := by
  rfl

/-- Identity `discPieceLimit1 p β = walkSymPieceLimit p β` via `(1 + 1/q)(1 - 1/q) = 1 - 1/q^2`. -/
theorem discPieceLimit1_eq_walkSymPieceLimit (p : ℕ) [Fact p.Prime]
    (β : MonicIrredPoly (ZMod p)) :
    discPieceLimit1 p β = walkSymPieceLimit p β := by
  set q : ℝ := (p : ℝ) ^ β.1.natDegree
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hq : 2 ≤ q := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by positivity) hp2 1
      _ ≤ q := pow_le_pow_right₀ (by linarith) β.2.2.natDegree_pos
  have hsum : Summable (fun i : ℕ ↦ 1 / q ^ (2 * i + 1)) := by
    have hr_lt : 1 / q ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    have hgeom : Summable (fun i : ℕ ↦ (1 / q) * (1 / q ^ 2) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
    refine hgeom.congr fun i ↦ ?_
    rw [one_div_pow, one_div_mul_one_div, ← pow_mul, ← pow_succ']
  have hsplit := tprod_one_sub_eq_prod_range_mul_shift
    (a := fun i ↦ 1 / q ^ (2 * i + 1)) (fun _ ↦ by positivity) hsum 1
  rw [discPieceLimit1, walkSymPieceLimit]
  change (1 + 1 / q) * (∏' i : ℕ, (1 - 1 / q ^ (2 * i + 1))) =
    (1 - 1 / q ^ 2) * ∏' i : ℕ, (1 - 1 / q ^ (2 * (i + 1) + 1))
  rw [hsplit, Finset.prod_range_one]
  simp only [mul_zero, zero_add, pow_one]
  ring

/-- Multipliability of `discPieceLimit1 p` over `MonicIrredPoly (ZMod p)`. -/
theorem multipliable_discPieceLimit1 (p : ℕ) [Fact p.Prime] :
    Multipliable (discPieceLimit1 p) :=
  (multipliable_walkSymPieceLimit p).congr fun β ↦ (discPieceLimit1_eq_walkSymPieceLimit p β).symm

/-- Evaluation (`eq:CheekyBoy`, `eq:StormyCity`) of `∏' β, discPieceLimit1 p β` as
`(1 - 1 / p) * ∏' k, (1 - 1 / p ^ (2 * (k + 1)))`. -/
theorem tprod_discPieceLimit1 (p : ℕ) [Fact p.Prime] :
    (∏' β : MonicIrredPoly (ZMod p), discPieceLimit1 p β) =
      (1 - 1 / (p : ℝ)) * ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by
  simp_rw [discPieceLimit1_eq_walkSymPieceLimit p]
  exact tprod_walkSymPieceLimit p

/-- Evaluation (`eq:UnripePug`) of the `(D2)` limiting probability sum over `a : ZMod p`. -/
theorem sum_discPieceLimit2 (p : ℕ) [Fact p.Prime] :
    (∑ a : ZMod p, discPieceLimit2 p *
      ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        discPieceLimit1 p β.1) =
      ((1 / (p : ℝ)) * ((1 - 1 / (p : ℝ)) / (1 + 1 / (p : ℝ)))) *
        (∏' β : MonicIrredPoly (ZMod p), discPieceLimit1 p β) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p_pos : 0 < 1 + 1 / (p : ℝ) := by positivity
  have hmult := multipliable_discPieceLimit1 p
  have hterm : ∀ a : ZMod p, discPieceLimit2 p *
      (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        discPieceLimit1 p β.1) =
      ((1 / (p : ℝ) ^ 2) * ((1 - 1 / (p : ℝ)) / (1 + 1 / (p : ℝ)))) *
        (∏' β, discPieceLimit1 p β) := fun a ↦ by
    let β₀ : MonicIrredPoly (ZMod p) := linearMonicIrredPoly a
    let eSub : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
        { β : MonicIrredPoly (ZMod p) // β ≠ β₀ } :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [β₀, Subtype.ext_iff]
    have hβ₀_val : discPieceLimit1 p β₀ =
        (1 + 1 / (p : ℝ)) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (2 * i + 1)) := by
      simp [discPieceLimit1, β₀]
    have hβ₀_pos : 0 < discPieceLimit1 p β₀ := by
      rw [discPieceLimit1_eq_walkSymPieceLimit p β₀]
      have htail_ge := (one_fourth_le_tprod_inv_pow hp2
        (m := fun i ↦ 2 * (i + 1) + 1) (fun i ↦ by omega)).2.2.1
      have h1p2 : 3 / 4 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
        have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      simp only [walkSymPieceLimit, β₀, natDegree_linearMonicIrredPoly, pow_one]
      nlinarith
    have hrel : discPieceLimit2 p =
        ((1 / (p : ℝ) ^ 2) * ((1 - 1 / (p : ℝ)) / (1 + 1 / (p : ℝ)))) *
          discPieceLimit1 p β₀ := by
      rw [discPieceLimit2, hβ₀_val]
      field_simp [h1p_pos.ne']
    have heq : (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          discPieceLimit1 p β.1) = ∏' (β : { β // β ≠ β₀ }), discPieceLimit1 p β.1 :=
      eSub.tprod_eq (fun β : { β // β ≠ β₀ } ↦ discPieceLimit1 p β.1)
    rw [heq, hrel, mul_assoc, mul_tprod_subtype_ne hmult hβ₀_pos.ne']
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, ← mul_assoc]
  have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
  congr 1; field_simp [hp0]

/-- Evaluation (`eq:FuzzyGut`) of `(∏' β, discPieceLimit1 p β) + ∑_{a ∈ ZMod p} ...` as
`(1 - (1 / p^2) * ((3 * p - 1) / (p + 1))) * ∏' k, (1 - 1 / p ^ (2 * (k + 1)))`. -/
theorem tprod_add_sum_discPieceLimit (p : ℕ) [Fact p.Prime] :
    (∏' β : MonicIrredPoly (ZMod p), discPieceLimit1 p β) +
      (∑ a : ZMod p, discPieceLimit2 p *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          discPieceLimit1 p β.1) =
      (1 - (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1))) *
        ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by
  rw [sum_discPieceLimit2 p, tprod_discPieceLimit1 p]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h1p : (1 : ℝ) + 1 / (p : ℝ) ≠ 0 := by positivity
  have halg : (1 - 1 / (p : ℝ)) +
      ((1 / (p : ℝ)) * ((1 - 1 / (p : ℝ)) / (1 + 1 / (p : ℝ)))) * (1 - 1 / (p : ℝ)) =
      1 - (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1)) := by
    field_simp [hp0, hp1, h1p]; ring
  rw [← halg]; ring

/-- Limiting `(W1)` local piece probability `∏'_{i ≥ 0} (1 - 1 / q ^ (i + 2))` for the unsymmetric
walk-matrix model over `R_{p, β}` (`q = p ^ deg β`). -/
noncomputable def walkUnsymPieceLimit (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) : ℝ :=
  ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ (i + 2))

/-- Unfolding identity for `walkUnsymPieceLimit`. -/
theorem walkUnsymPieceLimit_def (p : ℕ) [Fact p.Prime] (β : MonicIrredPoly (ZMod p)) :
    walkUnsymPieceLimit p β =
      ∏' i : ℕ, (1 - 1 / ((p : ℝ) ^ β.1.natDegree) ^ (i + 2)) := by
  rfl

/-- Limiting `1`-dimensional cokernel probability `(1 / p^2) ∏'_{i ≥ 0} (1 - 1 / p ^ (i + 2))` at a
linear factor `X - C a` for the unsymmetric walk-matrix model. -/
noncomputable def walkUnsymLinearLimit (p : ℕ) : ℝ :=
  (1 / (p : ℝ) ^ 2) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 2))

/-- Unfolding identity for `walkUnsymLinearLimit`. -/
theorem walkUnsymLinearLimit_def (p : ℕ) :
    walkUnsymLinearLimit p =
      (1 / (p : ℝ) ^ 2) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 2)) := by
  rfl

/-- Multipliability of `walkUnsymPieceLimit p` over `MonicIrredPoly (ZMod p)`. -/
theorem multipliable_walkUnsymPieceLimit (p : ℕ) [Fact p.Prime] :
    Multipliable (walkUnsymPieceLimit p) :=
  (multipliable_and_tprod_monicIrredPoly_tprod_one_sub_pow p
    (m := fun i ↦ i + 2) (fun _ ↦ le_rfl)).1

/-- Evaluation of `∏' β, walkUnsymPieceLimit p β` as `∏' i, (1 - 1 / p ^ (i + 1))`. -/
theorem tprod_walkUnsymPieceLimit (p : ℕ) [Fact p.Prime] :
    (∏' β : MonicIrredPoly (ZMod p), walkUnsymPieceLimit p β) =
      ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 1)) := by
  have h := tprod_monicIrredPoly_tprod_one_sub_pow p (m := fun i ↦ i + 2) (fun _ ↦ le_rfl)
  simpa [walkUnsymPieceLimit] using h

/-- Evaluation (`eq:SlowWisp2`) of `(∏' β, walkUnsymPieceLimit p β) + ∑_{a ∈ ZMod p} ...` as
`(1 + 1 / p) * ∏' i, (1 - 1 / p ^ (i + 1))`. -/
theorem tprod_add_sum_walkUnsymPieceLimit (p : ℕ) [Fact p.Prime] :
    (∏' β : MonicIrredPoly (ZMod p), walkUnsymPieceLimit p β) +
      (∑ a : ZMod p, walkUnsymLinearLimit p *
        ∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          walkUnsymPieceLimit p β.1) =
      (1 + 1 / (p : ℝ)) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hmult := multipliable_walkUnsymPieceLimit p
  have hterm : ∀ a : ZMod p, walkUnsymLinearLimit p *
      (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
        walkUnsymPieceLimit p β.1) =
      (1 / (p : ℝ) ^ 2) * (∏' β, walkUnsymPieceLimit p β) := fun a ↦ by
    let β₀ : MonicIrredPoly (ZMod p) := linearMonicIrredPoly a
    let eSub : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a } ≃
        { β : MonicIrredPoly (ZMod p) // β ≠ β₀ } :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [β₀, Subtype.ext_iff]
    have hβ₀_val : walkUnsymPieceLimit p β₀ =
        ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 2)) := by
      simp [walkUnsymPieceLimit, β₀]
    have hβ₀_pos : 0 < walkUnsymPieceLimit p β₀ := by
      rw [hβ₀_val]
      linarith [(one_fourth_le_tprod_inv_pow hp2 (m := fun i ↦ i + 2) (fun _ ↦ le_rfl)).2.2.1]
    have hrel : walkUnsymLinearLimit p = (1 / (p : ℝ) ^ 2) * walkUnsymPieceLimit p β₀ := by
      rw [walkUnsymLinearLimit, hβ₀_val]
    have heq : (∏' (β : { β : MonicIrredPoly (ZMod p) // β.1 ≠ Polynomial.X - Polynomial.C a }),
          walkUnsymPieceLimit p β.1) = ∏' (β : { β // β ≠ β₀ }), walkUnsymPieceLimit p β.1 :=
      eSub.tprod_eq (fun β : { β // β ≠ β₀ } ↦ walkUnsymPieceLimit p β.1)
    rw [heq, hrel, mul_assoc, mul_tprod_subtype_ne hmult hβ₀_pos.ne']
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, tprod_walkUnsymPieceLimit p]
  have halg : 1 + (p : ℝ) * (1 / (p : ℝ) ^ 2) = 1 + 1 / (p : ℝ) := by field_simp [hp0]
  rw [← halg]; ring

end Papers.arxiv_2603_26932

end
