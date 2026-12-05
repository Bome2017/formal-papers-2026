module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadrita Paul, Anwesh Ray,
   "Multivariable automatic arrays and transcendence", arXiv:2604.12468,
   https://arxiv.org/abs/2604.12468v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Dynamics.Nonarchimedean.LinearOrbit
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2604_12468.AutomataPrelims
public import Papers.arxiv_2604_12468.DiophantineTools

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multidimensional Automatic Series, Synchronized Stammering, and Rational Approximants

This module formalizes the constructions and rational approximation representation of Aadrita Paul
and Anwesh Ray, *Multivariable automatic arrays and transcendence* (`arXiv:2604.12468v4`,
Section 1.2 and Section 4 up to Proposition 4.1):

1. **Multiplicative independence of integer bases**: equivalence between
   `Dynamics.IsMultiplicativelyIndependent` on rational units `(a i : ℚˣ)` and `ℚ`-linear
   independence of `fun i ↦ Real.log (a i : ℝ)`
   (`isMultiplicativelyIndependent_iff_linearIndependent_log`), together with injectivity of
   multiplicatively independent base tuples.
2. **Multidimensional automatic series**: definition of `multiAutoSeries a c`
   ($\alpha = \sum_{n_1, \dots, n_r \ge 0} c_{n_1, \dots, n_r} / (a_1^{n_1} \cdots a_r^{n_r})$),
   absolute summability for bounded arrays when `2 ≤ a i` (`summable_multiAutoSeries`), and
   single-coordinate tail bounds (`abs_multiAutoSeries_sub_le_of_agree`).
3. **Synchronized stammering and periodic rational approximants**: extracting stammering parameters
   `(r_n(i), s_n(i))` for $k_i$-automatic sequences $p_n(i)$ with synchronized period lengths
   $v_i \cdot B^n \le s_n(i) < v_i B \cdot B^n$ (`exists_synchronized_stammering`), defining the
   eventually periodic approximations `periodicApproxSeq` ($p_k^{(n)}(i)$), and proving the
   explicit polynomial rational representation (`exists_approxPoly_rat_rep`) of Proposition 4.1.

## Main declarations

- `Papers.arxiv_2604_12468.baseUnits`
- `Papers.arxiv_2604_12468.isMultiplicativelyIndependent_iff_linearIndependent_log`
- `Papers.arxiv_2604_12468.multiAutoSeries`
- `Papers.arxiv_2604_12468.summable_multiAutoSeries`
- `Papers.arxiv_2604_12468.abs_multiAutoSeries_sub_le_of_agree`
- `Papers.arxiv_2604_12468.SyncStammerData`
- `Papers.arxiv_2604_12468.exists_synchronized_stammering`
- `Papers.arxiv_2604_12468.periodicApproxSeq`
- `Papers.arxiv_2604_12468.approxDenom`
- `Papers.arxiv_2604_12468.approxPoly`
- `Papers.arxiv_2604_12468.exists_approxPoly_rat_rep`

## Source correspondence

Corresponds to Section 1.2 (`v4.tex`, lines 236–260) and Section 4 (`v4.tex`, lines 614–806) of
`arXiv:2604.12468v4`:
- Section 1.2 (lines 236–240): `baseUnits`,
  `isMultiplicativelyIndependent_iff_linearIndependent_log`.
- Section 1.2 & Section 4 (lines 242–255, 616–626): `multiAutoSeries`,
  `summable_multiAutoSeries`.
- Section 4 (lines 627–655): `SyncStammerData`, `exists_synchronized_stammering`,
  `periodicApproxSeq`.
- Proposition 4.1 (`\label{repn of alphan}`, lines 665–806): `approxDenom`, `approxPoly`,
  `exists_approxPoly_rat_rep`.

## Formalization Notes

None.
-/

public section

open AutomaticSequence Dynamics Finset MvPolynomial TauCeti

namespace Papers.arxiv_2604_12468

/-! ### Multiplicative independence of integer bases -/

section MultiplicativeIndependence

variable {r : ℕ}

/-- Embeds a tuple of integers `a : Fin r → ℕ` (`∀ i, 2 ≤ a i`) into rational units `ℚˣ`. -/
def baseUnits (a : Fin r → ℕ) (ha : ∀ i, 2 ≤ a i) (i : Fin r) : ℚˣ :=
  Units.mk0 (a i : ℚ) (Nat.cast_ne_zero.mpr (by have := ha i; omega))

@[simp]
lemma baseUnits_apply (a : Fin r → ℕ) (ha : ∀ i, 2 ≤ a i) (i : Fin r) :
    ((baseUnits a ha i : ℚˣ) : ℚ) = (a i : ℚ) :=
  (rfl)

/-- For integers `a_1, …, a_r ≥ 2`, multiplicative independence
`∏ i, a_i^{m_i} = 1 → m = 0` holds if and only if `log a_1, …, log a_r` are `ℚ`-linearly
independent. -/
theorem isMultiplicativelyIndependent_iff_linearIndependent_log
    {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) :
    IsMultiplicativelyIndependent (baseUnits a ha) ↔
      LinearIndependent ℚ (fun i : Fin r ↦ Real.log (a i : ℝ)) := by
  have ha_pos : ∀ i : Fin r, (0 : ℝ) < (a i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (by have := ha i; omega)
  rw [isMultiplicativelyIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hindep g hsum i
    obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finset
      (nonZeroDivisors ℤ) (Finset.univ.image g)
    have hN_ne : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero N.2)
    choose m hm using fun j : Fin r ↦ hN (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j))
    have hlog_sum : ∑ j : Fin r, (m j : ℝ) * Real.log (a j : ℝ) = 0 := by
      have h1 : ∑ j : Fin r, ((N : ℚ) : ℝ) * ((g j : ℝ) * Real.log (a j : ℝ)) = 0 := by
        rw [← Finset.mul_sum]
        have hsumR : ∑ j : Fin r, (g j : ℝ) * Real.log (a j : ℝ) = 0 := by
          simpa [Rat.smul_def] using hsum
        rw [hsumR, mul_zero]
      have h2 : ∀ j : Fin r,
          ((N : ℚ) : ℝ) * ((g j : ℝ) * Real.log (a j : ℝ)) = (m j : ℝ) * Real.log (a j : ℝ) := by
        intro j
        have hmj : ((N : ℚ) : ℝ) * (g j : ℝ) = (m j : ℝ) := by
          have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (hm j)
          simpa [Rat.smul_def] using h.symm
        rw [← mul_assoc, hmj]
      simpa only [h2] using h1
    have hprod_real : (∏ j : Fin r, (a j : ℝ) ^ m j) = 1 := by
      have hexp : Real.exp (∑ j : Fin r, (m j : ℝ) * Real.log (a j : ℝ)) = 1 := by
        rw [hlog_sum, Real.exp_zero]
      rw [Real.exp_sum] at hexp
      refine (Finset.prod_congr rfl fun j _ ↦ ?_).symm.trans hexp
      rw [mul_comm, Real.exp_mul, Real.exp_log (ha_pos j), Real.rpow_intCast]
    have hprod_rat : zpowProd (baseUnits a ha) m = 1 := by
      apply Units.ext
      apply Rat.cast_injective (α := ℝ); rw [zpowProd_def]; push_cast; exact hprod_real
    have hm_zero : m i = 0 := congrFun (hindep m hprod_rat) i
    have hgi_zero : (N : ℚ) * g i = 0 := by
      have h := hm i; simp only [hm_zero, map_zero] at h; exact h.symm
    exact (mul_eq_zero.mp hgi_zero).resolve_left hN_ne
  · intro hlin m hprod
    have hprod_real : (∏ j : Fin r, (a j : ℝ) ^ m j) = 1 := by
      have h := congrArg (fun u : ℚˣ ↦ ((u : ℚ) : ℝ)) hprod
      rw [zpowProd_def] at h
      push_cast at h
      exact h
    have hlog_prod : Real.log (∏ j : Fin r, (a j : ℝ) ^ m j) = 0 := by rw [hprod_real, Real.log_one]
    rw [Real.log_prod (fun j _ ↦ zpow_ne_zero _ (ha_pos j).ne')] at hlog_prod
    have hsum : ∑ j : Fin r, (m j : ℚ) • Real.log (a j : ℝ) = 0 := by
      simpa [Rat.smul_def, Real.log_zpow] using hlog_prod
    ext i
    exact Int.cast_eq_zero.mp (hlin (fun j ↦ (m j : ℚ)) hsum i)

/-- A multiplicatively independent tuple of integer bases `a_1, …, a_r ≥ 2` is injective. -/
theorem IsMultiplicativelyIndependent.injective_of_two_le
    {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (hindep : IsMultiplicativelyIndependent (baseUnits a ha)) :
    Function.Injective a := by
  classical
  intro i j hij
  by_contra hne
  let m : Fin r → ℤ := Pi.single i 1 - Pi.single j 1
  have hprod : zpowProd (baseUnits a ha) m = 1 := by
    rw [zpowProd_sub, div_eq_one, zpowProd_single, zpowProd_single, zpow_one, zpow_one]
    exact Units.ext (by simp [baseUnits, hij])
  have hm0 := congrFun (hindep m hprod) i
  simp [m, hne] at hm0

end MultiplicativeIndependence

/-! ### Multidimensional automatic series and tail bounds -/

section MultiAutoSeries

variable {r : ℕ}

private def finSuccProdEquiv (d : ℕ) : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) where
  toFun n := (n 0, Fin.tail n)
  invFun p := Fin.cons p.1 p.2
  left_inv n := by ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
  right_inv p := by ext <;> simp

private lemma summable_fin_prod_nonneg :
    ∀ {d : ℕ} {f : Fin d → ℕ → ℝ},
      (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
      Summable (fun n : Fin d → ℕ ↦ ∏ i : Fin d, f i (n i))
  | 0, _, _, _ => ⟨_, hasSum_fintype _⟩
  | d + 1, f, hnn, hsum => by
    have hih := summable_fin_prod_nonneg (fun i m ↦ hnn i.succ m) (fun i ↦ hsum i.succ)
    have hprod :
        Summable (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) :=
      (summable_prod_of_nonneg
        (f := fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
        (fun p ↦ mul_nonneg (hnn 0 p.1) (Finset.prod_nonneg fun i _ ↦ hnn i.succ (p.2 i)))).mpr
        ⟨fun m ↦ hih.mul_left (f 0 m),
         by simp_rw [tsum_mul_left]; exact (hsum 0).mul_right _⟩
    have hsplit : (fun n : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (n i)) =
        (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) ∘
          finSuccProdEquiv d := by
      ext n
      dsimp only [finSuccProdEquiv, Function.comp_apply]
      exact Fin.prod_univ_succ _
    rw [hsplit]
    exact (finSuccProdEquiv d).summable_iff.mpr hprod

private lemma tsum_fin_prod_nonneg :
    ∀ {d : ℕ} {f : Fin d → ℕ → ℝ},
      (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
      (∑' n : Fin d → ℕ, ∏ i : Fin d, f i (n i)) = ∏ i : Fin d, ∑' m : ℕ, f i m
  | 0, _, _, _ => by
    simp
  | d + 1, f, hnn, hsum => by
    have hih := summable_fin_prod_nonneg (fun i m ↦ hnn i.succ m) (fun i ↦ hsum i.succ)
    have hih_eq := tsum_fin_prod_nonneg (fun i m ↦ hnn i.succ m) (fun i ↦ hsum i.succ)
    have hprod :
        Summable (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) :=
      (summable_prod_of_nonneg
        (f := fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
        (fun p ↦ mul_nonneg (hnn 0 p.1) (Finset.prod_nonneg fun i _ ↦ hnn i.succ (p.2 i)))).mpr
        ⟨fun m ↦ hih.mul_left (f 0 m),
         by simp_rw [tsum_mul_left]; exact (hsum 0).mul_right _⟩
    have hsplit : (fun n : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (n i)) =
        (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) ∘
          finSuccProdEquiv d := by
      ext n
      exact Fin.prod_univ_succ _
    rw [hsplit]
    change ∑' n : Fin (d + 1) → ℕ,
        (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
          (finSuccProdEquiv d n) = ∏ i : Fin (d + 1), ∑' m : ℕ, f i m
    rw [Equiv.tsum_eq (finSuccProdEquiv d)
      (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)),
      ← (hsum 0).tsum_mul_tsum hih hprod, hih_eq, Fin.prod_univ_succ]

private lemma summable_fintype_prod_nonneg {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    (hnn : ∀ i m, 0 ≤ f i m) (hsum : ∀ i, Summable (f i)) :
    Summable (fun n : ι → ℕ ↦ ∏ i : ι, f i (n i)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pe : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e
  rw [← pe.summable_iff]
  have hcomp : (fun n : ι → ℕ ↦ ∏ i : ι, f i (n i)) ∘ pe =
      fun n' : Fin (Fintype.card ι) → ℕ ↦ ∏ k : Fin (Fintype.card ι), f (e k) (n' k) := by
    ext n'
    simp only [Function.comp_apply]
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [pe]
  rw [hcomp]
  exact summable_fin_prod_nonneg (fun k m ↦ hnn (e k) m) (fun k ↦ hsum (e k))

private lemma tsum_fintype_prod_nonneg {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    (hnn : ∀ i m, 0 ≤ f i m) (hsum : ∀ i, Summable (f i)) :
    (∑' n : ι → ℕ, ∏ i : ι, f i (n i)) = ∏ i : ι, ∑' m : ℕ, f i m := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pe : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e
  rw [← pe.tsum_eq]
  have hcomp : (fun n : ι → ℕ ↦ ∏ i : ι, f i (n i)) ∘ pe =
      fun n' : Fin (Fintype.card ι) → ℕ ↦ ∏ k : Fin (Fintype.card ι), f (e k) (n' k) := by
    ext n'
    simp only [Function.comp_apply]
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [pe]
  change ∑' n' : Fin (Fintype.card ι) → ℕ,
      ((fun n : ι → ℕ ↦ ∏ i : ι, f i (n i)) ∘ pe) n' = _
  rw [hcomp, tsum_fin_prod_nonneg (fun k m ↦ hnn (e k) m) (fun k ↦ hsum (e k)),
    e.prod_comp (fun i : ι ↦ ∑' m : ℕ, f i m)]

private lemma tsum_prod_fintype_left {α β : Type*} [Fintype α] (c : α → ℝ) (q : β → ℝ)
    (hq : Summable q) :
    (∑' p : α × β, c p.1 * q p.2) = (∑ a : α, c a) * ∑' b : β, q b := by
  have hprod : Summable (fun p : α × β ↦ c p.1 * q p.2) := by
    refine Summable.of_norm ?_
    have hnorm : (fun p : α × β ↦ ‖c p.1 * q p.2‖) = fun p : α × β ↦ |c p.1| * ‖q p.2‖ := by
      ext p; rw [norm_mul, Real.norm_eq_abs]
    rw [hnorm]
    exact (summable_prod_of_nonneg
      (f := fun p : α × β ↦ |c p.1| * ‖q p.2‖)
      (fun p ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr
      ⟨fun a ↦ hq.norm.mul_left |c a|, ⟨_, hasSum_fintype _⟩⟩
  rw [hprod.tsum_prod' (fun a ↦ hq.mul_left (c a))]
  simp_rw [tsum_mul_left]
  rw [tsum_fintype, ← Finset.sum_mul]

private lemma inv_prod_pow_eq (a : Fin r → ℝ) (n : Fin r → ℕ) :
    (∏ i : Fin r, a i ^ n i)⁻¹ = ∏ i : Fin r, (a i)⁻¹ ^ n i := by
  rw [← Finset.prod_inv_distrib]
  simp_rw [inv_pow]

/-- The multidimensional series
`α = ∑_{n_1, …, n_r ≥ 0} c(n_1, …, n_r) / (a_1^{n_1} ⋯ a_r^{n_r})`
associated to integer bases `a : Fin r → ℕ` and an `r`-dimensional integer array
`c : (Fin r → ℕ) → ℤ`. -/
noncomputable def multiAutoSeries (a : Fin r → ℕ) (c : (Fin r → ℕ) → ℤ) : ℝ :=
  ∑' n : Fin r → ℕ, (c n : ℝ) / ∏ i : Fin r, (a i : ℝ) ^ n i

theorem multiAutoSeries_def (a : Fin r → ℕ) (c : (Fin r → ℕ) → ℤ) :
    multiAutoSeries a c = ∑' n : Fin r → ℕ, (c n : ℝ) / ∏ i : Fin r, (a i : ℝ) ^ n i :=
  (rfl)

/-- The geometric product `∏_{i : Fin r} (a i : ℝ)⁻¹ ^ n i` is summable over `Fin r → ℕ`
whenever `2 ≤ a i` for all `i`. -/
lemma summable_inv_pow_prod {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) :
    Summable (fun n : Fin r → ℕ ↦ ∏ i : Fin r, ((a i : ℝ)⁻¹) ^ n i) := by
  have hcoord : ∀ i : Fin r, Summable (fun m : ℕ ↦ ((a i : ℝ)⁻¹) ^ m) := fun i ↦ by
    refine summable_geometric_of_lt_one (by positivity) ?_
    have hai : (2 : ℝ) ≤ a i := Nat.ofNat_le_cast.mpr (ha i)
    rw [inv_lt_one₀ (by linarith)]
    linarith
  exact summable_fin_prod_nonneg (fun _ _ ↦ by positivity) hcoord

/-- Every bounded integer array `c : (Fin r → ℕ) → ℤ` gives an absolutely summable
multidimensional series `multiAutoSeries a c` when `2 ≤ a i` for all `i`. -/
theorem summable_multiAutoSeries {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    {c : (Fin r → ℕ) → ℤ} {M : ℕ} (hc : ∀ n, |c n| ≤ (M : ℤ)) :
    Summable (fun n : Fin r → ℕ ↦ (c n : ℝ) / ∏ i : Fin r, (a i : ℝ) ^ n i) := by
  refine Summable.of_norm_bounded
    ((summable_inv_pow_prod ha).mul_left (M : ℝ)) fun n ↦ ?_
  have hden_nn : 0 ≤ ∏ i : Fin r, (a i : ℝ) ^ n i := Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden_nn,
    div_eq_mul_inv, inv_prod_pow_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hcn : |(c n : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc n
  exact hcn

/-- Single-coordinate tail bound: if two bounded integer arrays `c, c'` (`|c n|, |c' n| ≤ M`) agree
on all tuples `n` satisfying `∀ i, n i < B i`, then
`|multiAutoSeries a c - multiAutoSeries a c'| ≤
 2 * M * (∏ i, (a i : ℝ) / ((a i : ℝ) - 1)) * ∑ i₀, (a i₀ : ℝ)⁻¹ ^ B i₀`. -/
theorem abs_multiAutoSeries_sub_le_of_agree {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    {c c' : (Fin r → ℕ) → ℤ} {M : ℕ} (hc : ∀ n, |c n| ≤ (M : ℤ)) (hc' : ∀ n, |c' n| ≤ (M : ℤ))
    {B : Fin r → ℕ} (hagree : ∀ n : Fin r → ℕ, (∀ i, n i < B i) → c n = c' n) :
    |multiAutoSeries a c - multiAutoSeries a c'| ≤
      2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) *
        ∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ B i₀ := by
  have hsum_c := summable_multiAutoSeries ha hc
  have hsum_c' := summable_multiAutoSeries ha hc'
  rw [multiAutoSeries_def, multiAutoSeries_def, ← hsum_c.tsum_sub hsum_c']
  let S : Set (Fin r → ℕ) := ⋃ i₀ : Fin r, {n : Fin r → ℕ | B i₀ ≤ n i₀}
  have hsupp : ∀ n : Fin r → ℕ,
      (c n : ℝ) / ∏ i, (a i : ℝ) ^ n i - (c' n : ℝ) / ∏ i, (a i : ℝ) ^ n i ≠ 0 → n ∈ S := by
    intro n hne
    by_contra hnS
    have hlt : ∀ i, n i < B i := fun i ↦ not_le.mp fun hle ↦
      hnS (Set.mem_iUnion.mpr ⟨i, hle⟩)
    rw [hagree n hlt, sub_self] at hne
    exact hne rfl
  let g : (Fin r → ℕ) → ℝ := fun n ↦
    2 * (M : ℝ) * ∏ i : Fin r, ((a i : ℝ)⁻¹) ^ n i
  have hg_sum : Summable g := (summable_inv_pow_prod ha).mul_left (2 * (M : ℝ))
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hterm_le : ∀ n : Fin r → ℕ,
      ‖(c n : ℝ) / ∏ i, (a i : ℝ) ^ n i - (c' n : ℝ) / ∏ i, (a i : ℝ) ^ n i‖ ≤ g n := by
    intro n
    have hden_nn : 0 ≤ ∏ i : Fin r, (a i : ℝ) ^ n i := Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_nonneg hden_nn,
      div_eq_mul_inv, inv_prod_pow_eq]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have h1 : |(c n : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc n
    have h2 : |(c' n : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc' n
    calc |(c n : ℝ) - (c' n : ℝ)| ≤ |(c n : ℝ)| + |(c' n : ℝ)| := abs_sub _ _
      _ ≤ (M : ℝ) + (M : ℝ) := add_le_add h1 h2
      _ = 2 * (M : ℝ) := by ring
  have h1 : |∑' n : Fin r → ℕ,
      ((c n : ℝ) / ∏ i, (a i : ℝ) ^ n i - (c' n : ℝ) / ∏ i, (a i : ℝ) ^ n i)| ≤
      ∑' n : S, g n.1 := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' n : Fin r → ℕ,
          ((c n : ℝ) / ∏ i, (a i : ℝ) ^ n i - (c' n : ℝ) / ∏ i, (a i : ℝ) ^ n i)‖
        ≤ ∑' n : Fin r → ℕ,
            ‖(c n : ℝ) / ∏ i, (a i : ℝ) ^ n i - (c' n : ℝ) / ∏ i, (a i : ℝ) ^ n i‖ :=
          norm_tsum_le_tsum_norm (hsum_c.sub hsum_c').norm
      _ = ∑' n : S,
            ‖(c n.1 : ℝ) / ∏ i, (a i : ℝ) ^ n.1 i - (c' n.1 : ℝ) / ∏ i, (a i : ℝ) ^ n.1 i‖ :=
          (_root_.tsum_subtype_eq_of_support_subset
            fun n hn ↦ hsupp n (norm_ne_zero_iff.mp hn)).symm
      _ ≤ ∑' n : S, g n.1 :=
          ((hsum_c.sub hsum_c').norm.subtype (fun n ↦ n ∈ S)).tsum_le_tsum
            (fun n ↦ hterm_le n.1) (hg_sum.subtype (fun n ↦ n ∈ S))
  have h2 : ∑' n : S, g n.1 ≤ ∑ i₀ : Fin r, ∑' n : {n : Fin r → ℕ | B i₀ ≤ n i₀}, g n.1 := by
    rw [_root_.tsum_subtype S g]
    let ind : Fin r → (Fin r → ℕ) → ℝ := fun i n ↦
      ({n : Fin r → ℕ | B i ≤ n i} : Set (Fin r → ℕ)).indicator g n
    have hpt : ∀ n : Fin r → ℕ, S.indicator g n ≤ ∑ i₀ : Fin r, ind i₀ n := by
      intro n
      by_cases hnS : n ∈ S
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hnS
        rw [Set.indicator_of_mem hnS]
        calc g n = ind i₀ n := (Set.indicator_of_mem hi₀ g).symm
          _ ≤ ∑ i : Fin r, ind i n :=
              Finset.single_le_sum (f := fun i : Fin r ↦ ind i n)
                (fun i _ ↦ Set.indicator_nonneg (fun m _ ↦ hg_nn m) n) (Finset.mem_univ i₀)
      · rw [Set.indicator_of_notMem hnS]
        exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun m _ ↦ hg_nn m) n
    have hsum_ind : ∀ i : Fin r, Summable (ind i) := fun i ↦ hg_sum.indicator _
    calc ∑' n : Fin r → ℕ, S.indicator g n
        ≤ ∑' n : Fin r → ℕ, ∑ i₀ : Fin r, ind i₀ n :=
          (hg_sum.indicator S).tsum_le_tsum hpt (summable_sum fun i _ ↦ hsum_ind i)
      _ = ∑ i₀ : Fin r, ∑' n : Fin r → ℕ, ind i₀ n :=
          Summable.tsum_finsetSum fun i _ ↦ hsum_ind i
      _ = ∑ i₀ : Fin r, ∑' n : {n : Fin r → ℕ | B i₀ ≤ n i₀}, g n.1 :=
          Finset.sum_congr rfl fun i₀ _ ↦ (_root_.tsum_subtype _ g).symm
  have hslice : ∀ i₀ : Fin r,
      ∑' n : {n : Fin r → ℕ | B i₀ ≤ n i₀}, g n.1 =
        2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) *
          ((a i₀ : ℝ)⁻¹) ^ B i₀ := by
    intro i₀
    let shift : (Fin r → ℕ) ↪ {n : Fin r → ℕ | B i₀ ≤ n i₀} :=
      ⟨fun m ↦ ⟨Function.update m i₀ (m i₀ + B i₀), by simp⟩,
       fun m₁ m₂ h ↦ by
         have hval := congrArg Subtype.val h
         ext j
         by_cases hj : j = i₀
         · rw [hj]
           have := congrFun hval i₀
           simp only [Function.update_self, Nat.add_right_cancel_iff] at this
           exact this
         · simpa [hj] using congrFun hval j⟩
    have hsurj : Function.Surjective shift := by
      rintro ⟨n, hn⟩
      refine ⟨Function.update n i₀ (n i₀ - B i₀), Subtype.ext ?_⟩
      ext j
      by_cases hj : j = i₀
      · rw [hj]
        change Function.update (Function.update n i₀ (n i₀ - B i₀)) i₀
          (Function.update n i₀ (n i₀ - B i₀) i₀ + B i₀) i₀ = n i₀
        rw [Function.update_self, Function.update_self]
        exact Nat.sub_add_cancel hn
      · change Function.update (Function.update n i₀ (n i₀ - B i₀)) i₀
          (Function.update n i₀ (n i₀ - B i₀) i₀ + B i₀) j = n j
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
    let e := Equiv.ofBijective shift ⟨shift.injective, hsurj⟩
    rw [← e.tsum_eq]
    have hshift_g : ∀ m : Fin r → ℕ, g (e m) = g m * ((a i₀ : ℝ)⁻¹) ^ B i₀ := by
      intro m
      have hem : (e m : Fin r → ℕ) = Function.update m i₀ (m i₀ + B i₀) := rfl
      dsimp only [g]
      rw [hem, mul_assoc (2 * (M : ℝ))]
      congr 1
      calc
        (∏ i : Fin r, ((a i : ℝ)⁻¹) ^ Function.update m i₀ (m i₀ + B i₀) i)
          = ((a i₀ : ℝ)⁻¹) ^ (m i₀ + B i₀) *
              ∏ j ∈ Finset.univ.erase i₀, ((a j : ℝ)⁻¹) ^ Function.update m i₀ (m i₀ + B i₀) j := by
            rw [← Finset.mul_prod_erase Finset.univ
                  (fun i ↦ ((a i : ℝ)⁻¹) ^ Function.update m i₀ (m i₀ + B i₀) i)
                  (Finset.mem_univ i₀),
                Function.update_self]
        _ = (((a i₀ : ℝ)⁻¹) ^ m i₀ * ((a i₀ : ℝ)⁻¹) ^ B i₀) *
              ∏ j ∈ Finset.univ.erase i₀, ((a j : ℝ)⁻¹) ^ m j := by
            rw [pow_add]
            congr 1
            exact Finset.prod_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        _ = (((a i₀ : ℝ)⁻¹) ^ m i₀ *
              ∏ j ∈ Finset.univ.erase i₀, ((a j : ℝ)⁻¹) ^ m j) * ((a i₀ : ℝ)⁻¹) ^ B i₀ := by ring
        _ = (∏ i : Fin r, ((a i : ℝ)⁻¹) ^ m i) * ((a i₀ : ℝ)⁻¹) ^ B i₀ := by
            rw [Finset.mul_prod_erase Finset.univ
              (fun i ↦ ((a i : ℝ)⁻¹) ^ m i) (Finset.mem_univ i₀)]
    simp_rw [hshift_g]
    rw [tsum_mul_right]
    congr 1
    dsimp only [g]
    rw [tsum_mul_left]
    congr 1
    have hcoord : ∀ i : Fin r, Summable (fun m : ℕ ↦ ((a i : ℝ)⁻¹) ^ m) := fun i ↦ by
      refine summable_geometric_of_lt_one (by positivity) ?_
      have hai : (2 : ℝ) ≤ a i := Nat.ofNat_le_cast.mpr (ha i)
      rw [inv_lt_one₀ (by linarith)]
      linarith
    rw [tsum_fin_prod_nonneg (fun _ _ ↦ by positivity) hcoord]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hai : (2 : ℝ) ≤ a i := Nat.ofNat_le_cast.mpr (ha i)
    rw [tsum_geometric_of_lt_one (by positivity) (by rw [inv_lt_one₀ (by linarith)]; linarith)]
    have hne : (a i : ℝ) - 1 ≠ 0 := by linarith
    have hne0 : (a i : ℝ) ≠ 0 := by linarith
    field_simp [hne, hne0]
  calc |∑' n : Fin r → ℕ,
        ((c n : ℝ) / ∏ i, (a i : ℝ) ^ n i - (c' n : ℝ) / ∏ i, (a i : ℝ) ^ n i)|
      ≤ ∑' n : S, g n := h1
    _ ≤ ∑ i₀ : Fin r, ∑' n : {n : Fin r → ℕ | B i₀ ≤ n i₀}, g n := h2
    _ = ∑ i₀ : Fin r,
          2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) *
            ((a i₀ : ℝ)⁻¹) ^ B i₀ :=
        Finset.sum_congr rfl fun i₀ _ ↦ hslice i₀
    _ = 2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) *
          ∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ B i₀ := by
        rw [← Finset.mul_sum]

end MultiAutoSeries

/-! ### Synchronized stammering and periodic rational approximants -/

section SyncStammering

/-- The eventually periodic sequence `p^{(n)}(i)` obtained by agreeing with `seq` on
`[0, r₀ + s₀)` and repeating the block `[r₀, r₀ + s₀)` with period `s₀`. -/
def periodicApproxSeq {Δ : Type*} (seq : ℕ → Δ) (r₀ s₀ : ℕ) (m : ℕ) : Δ :=
  if m < r₀ + s₀ then seq m
  else seq (r₀ + (m - r₀) % s₀)

@[simp]
lemma periodicApproxSeq_of_lt {Δ : Type*} {seq : ℕ → Δ} {r₀ s₀ m : ℕ} (hm : m < r₀ + s₀) :
    periodicApproxSeq seq r₀ s₀ m = seq m := by
  simp [periodicApproxSeq, hm]

lemma periodicApproxSeq_eq_mod {Δ : Type*} {seq : ℕ → Δ} {r₀ s₀ m : ℕ} (hm : r₀ ≤ m) :
    periodicApproxSeq seq r₀ s₀ m = seq (r₀ + (m - r₀) % s₀) := by
  unfold periodicApproxSeq
  split_ifs with hlt
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' hm]
  · rfl

lemma periodicApproxSeq_add_period {Δ : Type*} {seq : ℕ → Δ} {r₀ s₀ m : ℕ} (hm : r₀ ≤ m) :
    periodicApproxSeq seq r₀ s₀ (m + s₀) = periodicApproxSeq seq r₀ s₀ m := by
  rw [periodicApproxSeq_eq_mod (by omega), periodicApproxSeq_eq_mod hm,
    show m + s₀ - r₀ = (m - r₀) + s₀ by omega, Nat.add_mod_right]

lemma periodicApproxSeq_add_mul_period {Δ : Type*} {seq : ℕ → Δ} {r₀ s₀ : ℕ} (q m : ℕ)
    (hm : r₀ ≤ m) :
    periodicApproxSeq seq r₀ s₀ (m + q * s₀) = periodicApproxSeq seq r₀ s₀ m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m + (q + 1) * s₀ = (m + q * s₀) + s₀ by ring,
      periodicApproxSeq_add_period (by omega), ih]

lemma exists_eq_periodicApproxSeq {Δ : Type*} (seq : ℕ → Δ) (r₀ s₀ m : ℕ) :
    ∃ m' : ℕ, periodicApproxSeq seq r₀ s₀ m = seq m' := by
  unfold periodicApproxSeq
  split_ifs
  · exact ⟨m, rfl⟩
  · exact ⟨_, rfl⟩

/-- Synchronized stammering parameters for an `r`-tuple of sequences `p : Fin r → ℕ → ℤ`,
providing a common exponent `w > 1`, uniform preperiod-to-period ratio bound `C ≥ 1`, and
growth bounds `c₁ * B^n ≤ s_n(i) ≤ c₂ * B^n` across all coordinates `i : Fin r`. -/
structure SyncStammerData (r : ℕ) (p : Fin r → ℕ → ℤ) where
  /-- Common stammering exponent `w > 1`. -/
  w : ℝ
  hw : 1 < w
  /-- Common geometric scale base `B ≥ 2`. -/
  scaleBase : ℕ
  hscaleBase : 2 ≤ scaleBase
  /-- Preperiod lengths `r_n(i)` for `n ≥ 1`. -/
  preLen : ℕ → Fin r → ℕ
  /-- Period lengths `s_n(i)` for `n ≥ 1`. -/
  perLen : ℕ → Fin r → ℕ
  hs_pos : ∀ n i, 1 ≤ n → 1 ≤ perLen n i
  hs_strictMono : ∀ i, StrictMono (fun n : {n : ℕ // 1 ≤ n} ↦ perLen n.1 i)
  /-- Uniform ratio constant `C ≥ 1` such that `r_n(i) ≤ C * s_n(i)`. -/
  ratioBound : ℝ
  hratio_ge : 1 ≤ ratioBound
  hratio : ∀ n i, 1 ≤ n → (preLen n i : ℝ) ≤ ratioBound * (perLen n i : ℝ)
  /-- Uniform lower growth constant `0 < c₁` for `s_n(i) / B^n`. -/
  lowConst : ℝ
  /-- Uniform upper growth constant `c₂ ≥ c₁` for `s_n(i) / B^n`. -/
  highConst : ℝ
  hlow_pos : 0 < lowConst
  hhigh_pos : 0 < highConst
  hs_low : ∀ n i, 1 ≤ n → lowConst * (scaleBase : ℝ) ^ n ≤ (perLen n i : ℝ)
  hs_high : ∀ n i, 1 ≤ n → (perLen n i : ℝ) ≤ highConst * (scaleBase : ℝ) ^ n
  /-- Prefix agreement with `periodicApproxSeq` up to `r_n(i) + ⌈w * s_n(i)⌉₊`. -/
  hagree : ∀ n i m, 1 ≤ n → m < preLen n i + ⌈w * (perLen n i : ℝ)⌉₊ →
    p i m = periodicApproxSeq (p i) (preLen n i) (perLen n i) m

private lemma exists_pow_between_base_pow {k B : ℕ} (hk : 2 ≤ k) (hkB : k ≤ B) (n : ℕ) :
    ∃ m : ℕ, B ^ n ≤ k ^ m ∧ k ^ m < B ^ (n + 1) := by
  have hk_pos : 0 < k := by omega
  have hB_pos : 0 < B := by omega
  have hex : ∃ m : ℕ, B ^ n ≤ k ^ m :=
    ⟨B * n, by
      calc B ^ n ≤ (2 ^ B) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ ≤ (k ^ B) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left hk B) n
        _ = k ^ (B * n) := (pow_mul k B n).symm⟩
  let m := Nat.find hex
  have hm_ge : B ^ n ≤ k ^ m := Nat.find_spec hex
  refine ⟨m, hm_ge, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp only [hm0, pow_zero] at hm_ge ⊢
    have hBn : B ^ n = 1 := le_antisymm hm_ge (Nat.one_le_pow n B hB_pos)
    calc 1 < k := by omega
      _ ≤ B := hkB
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ (n + 1) := Nat.pow_le_pow_right hB_pos (by omega)
  · have hlt : k ^ (m - 1) < B ^ n :=
      Nat.lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
    have hpow : k ^ m = k * k ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    calc k ^ m = k * k ^ (m - 1) := hpow
      _ < k * B ^ n := Nat.mul_lt_mul_of_pos_left hlt hk_pos
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ hkB
      _ = B ^ (n + 1) := (pow_succ' B n).symm

private lemma exists_geom_stammering_of_isProlongable {k : ℕ} [NeZero k] {α : Type} [Finite α]
    {φ : UniformMorphism k α} {a₀ : α} (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    ∃ (w : ℝ) (u v : ℕ), 1 < w ∧ 1 ≤ v ∧
      ∀ m : ℕ, ∀ j < u * k ^ m + ⌈w * ((v * k ^ m : ℕ) : ℝ)⌉₊,
        φ.fixedPoint a₀ j = periodicApproxSeq (φ.fixedPoint a₀) (u * k ^ m) (v * k ^ m) j := by
  classical
  cases nonempty_fintype α
  let x := φ.fixedPoint a₀
  let r := Fintype.card α
  have hr_pos : 0 < r := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  let w : ℝ := 1 + 1 / (r : ℝ)
  have hw : 1 < w := by dsimp only [w]; linarith [one_div_pos.mpr hr_real]
  have hpig : ∃ a b : Fin (r + 1), a ≠ b ∧ x a = x b :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (r + 1) ↦ x i) (by simp [r])
  obtain ⟨i₁, i₂, hi_lt, hi₂_le, hxeq⟩ :
      ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ ≤ r ∧ x i₁ = x i₂ := by
    obtain ⟨a, b, hab, hfab⟩ := hpig
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, Nat.lt_succ_iff.mp b.isLt, hfab⟩
    · exact ⟨b, a, hgt, Nat.lt_succ_iff.mp a.isLt, hfab.symm⟩
  let u₀ : α := x i₁
  let d : ℕ := i₂ - i₁
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ r := by omega
  let W₁ : List α := (List.range i₁).map x
  let W₂ : List α := (List.range d).map fun j ↦ x (i₁ + j)
  have hW₁_len : W₁.length = i₁ := by simp [W₁]
  have hW₂_len : W₂.length = d := by simp [W₂]
  have hW₂_head : [u₀].IsPrefix W₂ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    have htake : W₂.take 1 = [u₀] := by
      refine List.ext_getElem (by simp [hW₂_len, hm]) fun j hj₁ hj₂ ↦ ?_
      obtain rfl : j = 0 := by simpa using hj₂
      simp [W₂, u₀]
    rw [← htake]
    exact List.take_prefix 1 W₂
  have hbase_pref : IsWordPrefix (W₁ ++ W₂ ++ [u₀]) x := by
    rw [isWordPrefix_iff]
    intro j hj
    simp only [List.length_append, hW₁_len, hW₂_len, List.length_singleton] at hj
    by_cases hj₁ : j < i₁
    · have hjW₁ : j < W₁.length := hW₁_len ▸ hj₁
      have hjW₁₂ : j < (W₁ ++ W₂).length := by rw [List.length_append, hW₁_len]; omega
      rw [List.getElem_append_left hjW₁₂, List.getElem_append_left hjW₁]
      simp [W₁]
    · by_cases hj₂ : j < i₁ + d
      · have hjW₁₂ : j < (W₁ ++ W₂).length := by
          rw [List.length_append, hW₁_len, hW₂_len]; exact hj₂
        rw [List.getElem_append_left hjW₁₂, List.getElem_append_right (by rw [hW₁_len]; omega)]
        simp only [hW₁_len, W₂, List.getElem_map, List.getElem_range]
        congr 1; omega
      · obtain rfl : j = i₁ + d := by omega
        have hi₂_eq : i₁ + d = i₂ := by omega
        rw [List.getElem_append_right (by rw [List.length_append, hW₁_len, hW₂_len])]
        simp only [List.length_append, hW₁_len, hW₂_len, Nat.sub_self, List.getElem_singleton, u₀]
        rw [hi₂_eq, hxeq]
  refine ⟨w, k * i₁, k * d, hw, Nat.mul_pos (by omega) hd_pos, fun m j hj ↦ ?_⟩
  let ψ := φ.pow (m + 1)
  let K := k ^ (m + 1)
  let U := ψ.expandWord W₁
  let V := ψ.expandWord W₂
  let B := ψ.wordBlock u₀
  have hU_len : U.length = (k * i₁) * k ^ m := by
    rw [ψ.length_expandWord, hW₁_len, pow_succ']; ring
  have hV_len : V.length = (k * d) * k ^ m := by
    rw [ψ.length_expandWord, hW₂_len, pow_succ']; ring
  have hB_len : B.length = K := ψ.length_wordBlock u₀
  have hV_pos : 0 < V.length := by
    rw [hV_len]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hd_pos) (pow_pos (by omega) _)
  have hV_ne : V ≠ [] := List.length_pos_iff.mp hV_pos
  have hexp_pref : IsWordPrefix (U ++ V ++ B) x := by
    have h := hφ.isWordPrefix_expandWord_pow hk (m + 1) hbase_pref
    simpa [U, V, B, ψ, List.append_assoc] using h
  have hrpow_len : (V.rpow w).length ≤ (V ++ B).length := by
    rw [List.length_rpow (by linarith), List.length_append, ψ.length_expandWord, hW₂_len, hB_len]
    refine Nat.ceil_le.mpr ?_
    have hd_div_r : (d : ℝ) / (r : ℝ) ≤ 1 :=
      (div_le_one hr_real).mpr (Nat.cast_le.mpr hd_le)
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    calc
      w * ((K * d : ℕ) : ℝ)
        = (K : ℝ) * (d : ℝ) + (K : ℝ) * ((d : ℝ) / (r : ℝ)) := by
          dsimp only [w]; push_cast; ring
      _ ≤ (K : ℝ) * (d : ℝ) + (K : ℝ) * 1 := by gcongr
      _ = ((K * d + K : ℕ) : ℝ) := by push_cast; ring
  have hrpow_pref : (V.rpow w).IsPrefix (V ++ B) := by
    have htake : (V ++ B).take (V.rpow w).length = V.rpow w := by
      refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hrpow_len])
        fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_take, List.getElem_rpow hV_ne i hi₂]
      by_cases hiV : i < V.length
      · rw [List.getElem_append_left hiV]
        congr 1
        exact (Nat.mod_eq_of_lt hiV).symm
      · have hVi : V.length ≤ i := not_lt.mp hiV
        have hi_lt_sum : i < (V ++ B).length := lt_of_lt_of_le hi₂ hrpow_len
        have hsubB : i - V.length < B.length := by
          rw [List.length_append] at hi_lt_sum; omega
        have hsubV : i - V.length < V.length := by
          have hBV : B.length ≤ V.length := by
            rw [hB_len, ψ.length_expandWord, hW₂_len]
            dsimp only [K]
            exact Nat.le_mul_of_pos_right _ hd_pos
          exact lt_of_lt_of_le hsubB hBV
        have hmod : i % V.length = i - V.length := by
          have hdecomp : i = (i - V.length) + 1 * V.length := by omega
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsubV]
        obtain ⟨W₂_tail, hW₂_eq⟩ := hW₂_head
        have hV_prefix_B : V = B ++ ψ.expandWord W₂_tail := by
          dsimp only [V, B]
          rw [← hW₂_eq, ψ.expandWord_append, ψ.expandWord_singleton]
        have hsub_app : i - V.length < (B ++ ψ.expandWord W₂_tail).length := by
          rw [← hV_prefix_B]
          exact hsubV
        rw [List.getElem_append_right hVi, List.getElem_of_eq hV_prefix_B,
          ← List.getElem_append_left hsubB]
        · congr 1
          exact hmod.symm
        · exact hsub_app
    refine ⟨(V ++ B).drop (V.rpow w).length, ?_⟩
    conv_rhs => rw [← List.take_append_drop (V.rpow w).length (V ++ B), htake]
  have hUVrpow_pref : IsWordPrefix (U ++ V.rpow w) x := by
    refine isWordPrefix_of_isPrefix ?_ hexp_pref
    rw [List.append_assoc]
    obtain ⟨t, ht⟩ := hrpow_pref
    exact ⟨t, by rw [List.append_assoc, ht]⟩
  rw [← hU_len, ← hV_len] at hj ⊢
  unfold periodicApproxSeq
  split_ifs with hlt
  · rfl
  · have hj_lt_len : j < (U ++ V.rpow w).length := by
      rw [List.length_append, List.length_rpow (by linarith)]
      exact hj
    have hget1 := isWordPrefix_iff.mp hUVrpow_pref j hj_lt_len
    have hge_U : U.length ≤ j := by omega
    have hsub_lt : j - U.length < (V.rpow w).length := by
      rw [List.length_rpow (by linarith)]
      omega
    have hget_app : (U ++ V.rpow w)[j]'hj_lt_len = (V.rpow w)[j - U.length]'hsub_lt :=
      List.getElem_append_right hge_U
    have hget_rpow : (V.rpow w)[j - U.length]'hsub_lt =
        V[(j - U.length) % V.length]'(Nat.mod_lt _ hV_pos) :=
      List.getElem_rpow hV_ne (j - U.length) hsub_lt
    have hs_le : V.length ≤ ⌈w * (V.length : ℝ)⌉₊ := by
      have hreal : (V.length : ℝ) ≤ (⌈w * (V.length : ℝ)⌉₊ : ℝ) := by
        have hs_posR : (0 : ℝ) < V.length := Nat.cast_pos.mpr hV_pos
        exact (by nlinarith : (V.length : ℝ) ≤ w * (V.length : ℝ)).trans (Nat.le_ceil _)
      exact Nat.cast_le.mp hreal
    set idx := U.length + (j - U.length) % V.length
    have hidx_lt : idx < (U ++ V.rpow w).length := by
      have hmod : (j - U.length) % V.length < V.length := Nat.mod_lt _ hV_pos
      rw [List.length_append, List.length_rpow (by linarith)]
      dsimp only [idx]
      omega
    have hget2 := isWordPrefix_iff.mp hUVrpow_pref idx hidx_lt
    have hidx_ge : U.length ≤ idx := Nat.le_add_right _ _
    have hsub_idx : idx - U.length = (j - U.length) % V.length := Nat.add_sub_cancel_left _ _
    have hsub_lt2 : idx - U.length < (V.rpow w).length := by
      rw [List.length_rpow (by linarith)]
      have hmod : (j - U.length) % V.length < V.length := Nat.mod_lt _ hV_pos
      omega
    have hget2_app : (U ++ V.rpow w)[idx]'hidx_lt =
        V[(j - U.length) % V.length]'(Nat.mod_lt _ hV_pos) := by
      rw [List.getElem_append_right hidx_ge, List.getElem_rpow hV_ne (idx - U.length) hsub_lt2]
      simp [hsub_idx]
    change x j = x idx
    rw [hget1, hget2, hget_app, hget_rpow, hget2_app]

/-- Every `r`-tuple (`r ≥ 1`) of `k_i`-automatic integer sequences (`k_i ≥ 2`) admits synchronized
stammering parameters `SyncStammerData r p` whose period lengths `s_n(i)` all grow proportionally
to `B^n` for a common base `B ≥ 2`. -/
theorem exists_synchronized_stammering {r : ℕ} (hr : 1 ≤ r)
    {k : Fin r → ℕ} [∀ i, NeZero (k i)] (hk : ∀ i, 2 ≤ k i) {p : Fin r → ℕ → ℤ}
    (hp : ∀ i, IsAutomatic (k i) (p i)) :
    Nonempty (SyncStammerData r p) := by
  classical
  have hne_r : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hstam_i : ∀ i : Fin r, ∃ (w_i : ℝ) (u_i v_i : ℕ),
      1 < w_i ∧ 1 ≤ v_i ∧
      ∀ m : ℕ, ∀ j < u_i * k i ^ m + ⌈w_i * ((v_i * k i ^ m : ℕ) : ℝ)⌉₊,
        p i j = periodicApproxSeq (p i) (u_i * k i ^ m) (v_i * k i ^ m) j := by
    intro i
    obtain ⟨B, _, φ, a₀, τ, hprol, hpi⟩ :=
      (isAutomatic_iff_exists_uniformMorphism (hk i)).mp (hp i)
    obtain ⟨w_i, u_i, v_i, hw_i, hv_i, hagree_x⟩ :=
      exists_geom_stammering_of_isProlongable (hk i) hprol
    refine ⟨w_i, u_i, v_i, hw_i, hv_i, fun m j hj ↦ ?_⟩
    have h1 := congrArg τ (hagree_x m j hj)
    unfold periodicApproxSeq at h1 ⊢
    split_ifs at h1 ⊢ <;> simp [hpi, h1]
  choose w_i u_i v_i hw_i hv_i hagree_i using hstam_i
  have : Nonempty (Fin r) := hne_r
  let w : ℝ := Finset.univ.inf' Finset.univ_nonempty w_i
  have hw_gt1 : 1 < w := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw_i i
  have hw_le : ∀ i, w ≤ w_i i := fun i ↦ Finset.inf'_le w_i (Finset.mem_univ i)
  let B : ℕ := Finset.univ.sup k + 2
  have hB_ge : 2 ≤ B := by omega
  have hkB : ∀ i, k i ≤ B := fun i ↦
    (Finset.le_sup (f := k) (Finset.mem_univ i)).trans (Nat.le_add_right _ 2)
  let idxFn : ℕ → Fin r → ℕ := fun n i ↦
    Classical.choose (exists_pow_between_base_pow (hk i) (hkB i) n)
  have hpow_bounds : ∀ n i, B ^ n ≤ k i ^ idxFn n i ∧ k i ^ idxFn n i < B ^ (n + 1) := fun n i ↦
    Classical.choose_spec (exists_pow_between_base_pow (hk i) (hkB i) n)
  let preLen : ℕ → Fin r → ℕ := fun n i ↦ u_i i * k i ^ idxFn n i
  let perLen : ℕ → Fin r → ℕ := fun n i ↦ v_i i * k i ^ idxFn n i
  have hs_pos : ∀ n i, 1 ≤ n → 1 ≤ perLen n i := fun n i _ ↦
    Nat.mul_pos (hv_i i) (pow_pos (by have := hk i; omega) _)
  have hs_strictMono : ∀ i, StrictMono (fun n : {n : ℕ // 1 ≤ n} ↦ perLen n.1 i) := by
    intro i n₁ n₂ hlt
    dsimp only [perLen]
    refine Nat.mul_lt_mul_of_pos_left ?_ (hv_i i)
    have h1 : k i ^ idxFn n₁.1 i < B ^ (n₁.1 + 1) := (hpow_bounds n₁.1 i).2
    have h2 : B ^ (n₁.1 + 1) ≤ B ^ n₂.1 := Nat.pow_le_pow_right (by omega) hlt
    have h3 : B ^ n₂.1 ≤ k i ^ idxFn n₂.1 i := (hpow_bounds n₂.1 i).1
    exact h1.trans_le (h2.trans h3)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (u_i i : ℝ)) + 1
  have hC_ge : 1 ≤ C := by
    obtain ⟨i₀⟩ := hne_r
    have h0 : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (u_i i : ℝ)) :=
      (Nat.cast_nonneg _).trans (Finset.le_sup' (fun i ↦ (u_i i : ℝ)) (Finset.mem_univ i₀))
    linarith
  have hratio : ∀ n i, 1 ≤ n → (preLen n i : ℝ) ≤ C * (perLen n i : ℝ) := by
    intro n i _
    dsimp only [preLen, perLen]
    push_cast
    have hvi : (1 : ℝ) ≤ (v_i i : ℝ) := Nat.one_le_cast.mpr (hv_i i)
    have hui : (u_i i : ℝ) ≤ C := by
      have hle := Finset.le_sup' (fun j ↦ (u_i j : ℝ)) (Finset.mem_univ i)
      linarith
    have hpow_nn : (0 : ℝ) ≤ (k i : ℝ) ^ idxFn n i := by positivity
    calc (u_i i : ℝ) * (k i : ℝ) ^ idxFn n i
        ≤ C * (k i : ℝ) ^ idxFn n i := mul_le_mul_of_nonneg_right hui hpow_nn
      _ ≤ C * ((v_i i : ℝ) * (k i : ℝ) ^ idxFn n i) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hvi) hpow_nn
  let lowConst : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (v_i i : ℝ))
  let highConst : ℝ := (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (v_i i : ℝ))) * (B : ℝ)
  have hlow_pos : 0 < lowConst := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    Nat.cast_pos.mpr (hv_i i)
  have hhigh_pos : 0 < highConst := by
    obtain ⟨i₀⟩ := hne_r
    have hv0 : (0 : ℝ) < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (v_i i : ℝ)) :=
      (Nat.cast_pos.mpr (hv_i i₀)).trans_le
        (Finset.le_sup' (fun i ↦ (v_i i : ℝ)) (Finset.mem_univ i₀))
    exact mul_pos hv0 (Nat.cast_pos.mpr (by omega))
  have hs_low : ∀ n i, 1 ≤ n → lowConst * (B : ℝ) ^ n ≤ (perLen n i : ℝ) := by
    intro n i _
    dsimp only [perLen]
    push_cast
    have h1 : lowConst ≤ (v_i i : ℝ) := Finset.inf'_le (fun j ↦ (v_i j : ℝ)) (Finset.mem_univ i)
    have h2 : (B : ℝ) ^ n ≤ (k i : ℝ) ^ idxFn n i := by exact_mod_cast (hpow_bounds n i).1
    exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  have hs_high : ∀ n i, 1 ≤ n → (perLen n i : ℝ) ≤ highConst * (B : ℝ) ^ n := by
    intro n i _
    dsimp only [perLen, highConst]
    push_cast
    have h1 : (v_i i : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (v_i j : ℝ)) :=
      Finset.le_sup' (fun j ↦ (v_i j : ℝ)) (Finset.mem_univ i)
    have h2 : (k i : ℝ) ^ idxFn n i ≤ (B : ℝ) * (B : ℝ) ^ n := by
      have hlt : k i ^ idxFn n i ≤ B * B ^ n := by
        simpa [pow_succ'] using (hpow_bounds n i).2.le
      exact_mod_cast hlt
    calc (v_i i : ℝ) * (k i : ℝ) ^ idxFn n i
        ≤ (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (v_i j : ℝ))) *
            ((B : ℝ) * (B : ℝ) ^ n) :=
          mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
      _ = (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (v_i j : ℝ)) * (B : ℝ)) *
            (B : ℝ) ^ n := by ring
  refine ⟨⟨w, hw_gt1, B, hB_ge, preLen, perLen, hs_pos, hs_strictMono,
    C, hC_ge, hratio, lowConst, highConst, hlow_pos, hhigh_pos, hs_low, hs_high,
    fun n i m _ hm ↦ ?_⟩⟩
  have hceil_le : ⌈w * (perLen n i : ℝ)⌉₊ ≤ ⌈w_i i * (perLen n i : ℝ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (hw_le i) (Nat.cast_nonneg _))
  exact hagree_i i (idxFn n i) m (hm.trans_le (Nat.add_le_add_left hceil_le _))

end SyncStammering
/-! ### Explicit rational expression for `α_n` (Proposition 4.1) -/
section ApproxPolynomial
variable {r : ℕ}
/-- Common denominator `∏_{i : Fin r} a_i^{r_0(i)} (a_i^{s_0(i)} - 1)` in `ℚ`. -/
@[expose] def approxDenom (a r₀ s₀ : Fin r → ℕ) : ℚ :=
  ∏ i : Fin r, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1)
lemma approxDenom_def (a r₀ s₀ : Fin r → ℕ) :
    approxDenom a r₀ s₀ = ∏ i : Fin r, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1) := rfl

theorem approxDenom_ne_zero {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (r₀ : Fin r → ℕ)
    {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i) :
    approxDenom a r₀ s₀ ≠ 0 := by
  unfold approxDenom
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero ?_ ?_
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha i; omega))
  · have hai : (2 : ℚ) ≤ (a i : ℚ) := Nat.ofNat_le_cast.mpr (ha i)
    have hpow : (2 : ℚ) ≤ (a i : ℚ) ^ s₀ i :=
      (by norm_num : (2 : ℚ) ≤ 2 ^ 1).trans
        (le_trans (pow_le_pow_right₀ (by norm_num) (hs₀ i))
          (pow_le_pow_left₀ (by norm_num) hai _))
    linarith

/-- The truncated slice polynomial `P_{n, I}(X_1, …, X_r) ∈ ℤ[X_1, …, X_r]` associated to a
subset `I : Finset (Fin r)` of coordinates beyond their preperiod. -/
noncomputable def slicePoly (c' : (Fin r → ℕ) → ℤ) (r₀ s₀ : Fin r → ℕ)
    (I : Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  ∑ t ∈ Fintype.piFinset (fun i ↦ if i ∈ I then Finset.range (s₀ i) else Finset.range (r₀ i)),
    monomial (Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ I then s₀ i - t i else r₀ i - t i)
      (c' fun i ↦ if i ∈ I then r₀ i + t i else t i)

/-- The numerator polynomial `P_n(X_1, …, X_r) ∈ ℤ[X_1, …, X_r]` representing the rational
approximant `α_n = P_n(a_1, …, a_r) / ∏_i a_i^{r_0(i)}(a_i^{s_0(i)} - 1)`. -/
noncomputable def approxPoly (c' : (Fin r → ℕ) → ℤ) (r₀ s₀ : Fin r → ℕ) :
    MvPolynomial (Fin r) ℤ :=
  ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset,
    slicePoly c' r₀ s₀ I * ∏ i ∈ Finset.univ \ I, (X i ^ s₀ i - 1)

private lemma slicePoly_eval_div {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    (c' : (Fin r → ℕ) → ℤ) (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (I : Finset (Fin r)) :
    (MvPolynomial.aeval (fun i ↦ (a i : ℚ)) (slicePoly c' r₀ s₀ I) *
        ∏ i ∈ Finset.univ \ I, ((a i : ℚ) ^ s₀ i - 1)) / approxDenom a r₀ s₀ =
      ∑ t ∈ Fintype.piFinset (fun i ↦ if i ∈ I then Finset.range (s₀ i) else Finset.range (r₀ i)),
        (c' (fun i ↦ if i ∈ I then r₀ i + t i else t i) : ℚ) *
          (∏ i ∈ Finset.univ \ I, ((a i : ℚ)⁻¹) ^ t i) *
          (∏ i ∈ I, ((a i : ℚ)⁻¹) ^ (r₀ i + t i) *
            ((a i : ℚ) ^ s₀ i / ((a i : ℚ) ^ s₀ i - 1))) := by
  have ha_ne : ∀ i : Fin r, (a i : ℚ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (by have := ha i; omega)
  have hsub_ne : ∀ i : Fin r, (a i : ℚ) ^ s₀ i - 1 ≠ 0 := fun i ↦ by
    have hai : (2 : ℚ) ≤ (a i : ℚ) := Nat.ofNat_le_cast.mpr (ha i)
    have hpow : (2 : ℚ) ≤ (a i : ℚ) ^ s₀ i :=
      (by norm_num : (2 : ℚ) ≤ 2 ^ 1).trans
        (le_trans (pow_le_pow_right₀ (by norm_num) (hs₀ i))
          (pow_le_pow_left₀ (by norm_num) hai _))
    linarith
  have hdenom_split : approxDenom a r₀ s₀ =
      (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ r₀ i) *
        (∏ i ∈ Finset.univ \ I, ((a i : ℚ) ^ s₀ i - 1)) *
        (∏ i ∈ I, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1)) := by
    unfold approxDenom
    rw [← Finset.prod_sdiff (Finset.subset_univ I), Finset.prod_mul_distrib]
  unfold slicePoly
  rw [map_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Fintype.mem_piFinset] at ht
  rw [MvPolynomial.aeval_monomial, eq_intCast, hdenom_split]
  have hmon : (Finsupp.equivFunOnFinite.symm
      (fun i ↦ if i ∈ I then s₀ i - t i else r₀ i - t i)).prod
      (fun i e ↦ (a i : ℚ) ^ e) =
      (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (r₀ i - t i)) *
        (∏ i ∈ I, (a i : ℚ) ^ (s₀ i - t i)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      ← Finset.prod_sdiff (Finset.subset_univ I)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
      simp [hni]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
  rw [hmon]
  have h1 : (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (r₀ i - t i)) /
      (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ r₀ i) =
      ∏ i ∈ Finset.univ \ I, ((a i : ℚ)⁻¹) ^ t i := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hti : t i < r₀ i := by simpa [hni] using ht i
    have hsplit : (a i : ℚ) ^ r₀ i = (a i : ℚ) ^ (r₀ i - t i) * (a i : ℚ) ^ t i := by
      rw [← pow_add, Nat.sub_add_cancel hti.le]
    conv_lhs => rw [hsplit]
    rw [← div_div, div_self (pow_ne_zero _ (ha_ne i)), one_div, inv_pow]
  have h2 : (∏ i ∈ I, (a i : ℚ) ^ (s₀ i - t i)) /
      (∏ i ∈ I, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1)) =
      ∏ i ∈ I, ((a i : ℚ)⁻¹) ^ (r₀ i + t i) * ((a i : ℚ) ^ s₀ i / ((a i : ℚ) ^ s₀ i - 1)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hti : t i < s₀ i := by simpa [hi] using ht i
    have hai0 := ha_ne i
    have hsi0 := hsub_ne i
    rw [pow_add, inv_pow, inv_pow]
    have hsplit : (a i : ℚ) ^ s₀ i = (a i : ℚ) ^ (s₀ i - t i) * (a i : ℚ) ^ t i := by
      rw [← pow_add, Nat.sub_add_cancel hti.le]
    rw [hsplit]
    field_simp [hai0, hsi0]
  have hprod_sdiff_ne : (∏ i ∈ Finset.univ \ I, ((a i : ℚ) ^ s₀ i - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsub_ne i
  have hprod_r0_ne : (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ r₀ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ha_ne i)
  have hprod_I_ne : (∏ i ∈ I, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (pow_ne_zero _ (ha_ne i)) (hsub_ne i)
  calc ((c' fun i ↦ if i ∈ I then r₀ i + t i else t i : ℤ) : ℚ) *
        ((∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (r₀ i - t i)) *
          (∏ i ∈ I, (a i : ℚ) ^ (s₀ i - t i))) *
        (∏ i ∈ Finset.univ \ I, ((a i : ℚ) ^ s₀ i - 1)) /
        ((∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ r₀ i) *
          (∏ i ∈ Finset.univ \ I, ((a i : ℚ) ^ s₀ i - 1)) *
          (∏ i ∈ I, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1)))
      = ((c' fun i ↦ if i ∈ I then r₀ i + t i else t i : ℤ) : ℚ) *
          ((∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (r₀ i - t i)) /
            (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ r₀ i)) *
          ((∏ i ∈ I, (a i : ℚ) ^ (s₀ i - t i)) /
            (∏ i ∈ I, (a i : ℚ) ^ r₀ i * ((a i : ℚ) ^ s₀ i - 1))) := by
          field_simp [hprod_sdiff_ne, hprod_r0_ne, hprod_I_ne]
    _ = (c' (fun i ↦ if i ∈ I then r₀ i + t i else t i) : ℚ) *
          (∏ i ∈ Finset.univ \ I, ((a i : ℚ)⁻¹) ^ t i) *
          (∏ i ∈ I, ((a i : ℚ)⁻¹) ^ (r₀ i + t i) *
            ((a i : ℚ) ^ s₀ i / ((a i : ℚ) ^ s₀ i - 1))) := by
          rw [h1, h2]

private abbrev BoxDom (r₀ s₀ : Fin r → ℕ) (I : Finset (Fin r)) : Type :=
  {t : Fin r → ℕ // ∀ i, t i < if i ∈ I then s₀ i else r₀ i}

private def boxDomEquivPiFin (r₀ s₀ : Fin r → ℕ) (I : Finset (Fin r)) :
    (∀ i : Fin r, Fin (if i ∈ I then s₀ i else r₀ i)) ≃ BoxDom r₀ s₀ I where
  toFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  invFun t i := ⟨t.1 i, t.2 i⟩
  left_inv f := by ext i; rfl
  right_inv t := by ext i; rfl

private instance instFintypeBoxDom (r₀ s₀ : Fin r → ℕ) (I : Finset (Fin r)) :
    Fintype (BoxDom r₀ s₀ I) :=
  Fintype.ofEquiv _ (boxDomEquivPiFin r₀ s₀ I)

private def fibPoint (r₀ s₀ : Fin r → ℕ) (I : Finset (Fin r)) (t : Fin r → ℕ)
    (q : I → ℕ) : Fin r → ℕ :=
  fun i ↦ if hi : i ∈ I then r₀ i + t i + q ⟨i, hi⟩ * s₀ i else t i

private noncomputable def fibEquiv (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (I : Finset (Fin r)) :
    BoxDom r₀ s₀ I × (I → ℕ) ≃
      {n : Fin r → ℕ | ∀ i, i ∈ I ↔ r₀ i ≤ n i} :=
  Equiv.ofBijective
    (fun ⟨⟨t, ht⟩, q⟩ ↦ ⟨fibPoint r₀ s₀ I t q, fun i ↦ by
      by_cases hi : i ∈ I
      · simp only [fibPoint, hi, dite_true, true_iff]; omega
      · have hti : t i < r₀ i := by simpa [hi] using ht i
        simp only [fibPoint, hi, dite_false, false_iff, not_le]; exact hti⟩)
    ⟨fun ⟨⟨t₁, ht₁⟩, q₁⟩ ⟨⟨t₂, ht₂⟩, q₂⟩ h ↦ by
      have hval := congrArg Subtype.val h
      have ht_eq : t₁ = t₂ := by
        ext i
        by_cases hi : i ∈ I
        · have h1 := congrFun hval i
          simp only [fibPoint, hi, dite_true] at h1
          have ht1i : t₁ i < s₀ i := by simpa [hi] using ht₁ i
          have ht2i : t₂ i < s₀ i := by simpa [hi] using ht₂ i
          rcases le_total (q₁ ⟨i, hi⟩) (q₂ ⟨i, hi⟩) with hq | hq
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
            rw [hd, add_mul] at h1
            have hd0 : d = 0 := by nlinarith
            subst hd0; omega
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
            rw [hd, add_mul] at h1
            have hd0 : d = 0 := by nlinarith
            subst hd0; omega
        · simpa [fibPoint, hi] using congrFun hval i
      have hq_eq : q₁ = q₂ := by
        ext ⟨i, hi⟩
        have h1 := congrFun hval i
        simp only [fibPoint, hi, dite_true, ht_eq] at h1
        exact Nat.eq_of_mul_eq_mul_right (hs₀ i) (by omega)
      exact Prod.ext (Subtype.ext ht_eq) hq_eq,
     fun ⟨n, hn⟩ ↦ by
      let t : Fin r → ℕ := fun i ↦ if i ∈ I then (n i - r₀ i) % s₀ i else n i
      have ht_mem : ∀ i, t i < if i ∈ I then s₀ i else r₀ i := by
        intro i
        by_cases hi : i ∈ I
        · simp [t, hi, Nat.mod_lt _ (hs₀ i)]
        · have hlt : n i < r₀ i := not_le.mp ((hn i).not.mp hi)
          simp [t, hi, hlt]
      refine ⟨⟨⟨t, ht_mem⟩, fun ⟨i, hi⟩ ↦ (n i - r₀ i) / s₀ i⟩, Subtype.ext ?_⟩
      ext i
      by_cases hi : i ∈ I
      · have hri : r₀ i ≤ n i := (hn i).mp hi
        simp only [fibPoint, hi, dite_true, t, ↓reduceIte]
        rw [add_assoc, mul_comm ((n i - r₀ i) / s₀ i), Nat.mod_add_div, Nat.add_sub_cancel' hri]
      · simp [fibPoint, hi, t]⟩

private lemma c'_fibPoint_eq (c' : (Fin r → ℕ) → ℤ) (r₀ s₀ : Fin r → ℕ)
    (hper : ∀ (n : Fin r → ℕ) (i : Fin r), r₀ i ≤ n i →
      c' (Function.update n i (n i + s₀ i)) = c' n)
    (I : Finset (Fin r)) (t : Fin r → ℕ) (q : I → ℕ) :
    c' (fibPoint r₀ s₀ I t q) = c' (fun i ↦ if i ∈ I then r₀ i + t i else t i) := by
  suffices ∀ (S : Finset (Fin r)) (hSI : S ⊆ I),
      c' (fun i ↦ if hi : i ∈ I then
        r₀ i + t i + (if i ∈ S then q ⟨i, hi⟩ else 0) * s₀ i else t i) =
      c' (fun i ↦ if i ∈ I then r₀ i + t i else t i) by
    convert this I Subset.rfl using 2
    ext i
    by_cases hi : i ∈ I <;> simp [fibPoint, hi]
  intro S hSI
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S haS ih =>
    have haI : a ∈ I := hSI (Finset.mem_insert_self a S)
    have hS'I : S ⊆ I := (Finset.subset_insert a S).trans hSI
    set base : Fin r → ℕ := fun i ↦ if hi : i ∈ I then
      r₀ i + t i + (if i ∈ S then q ⟨i, hi⟩ else 0) * s₀ i else t i
    have hupd : (fun i ↦ if hi : i ∈ I then
        r₀ i + t i + (if i ∈ insert a S then q ⟨i, hi⟩ else 0) * s₀ i else t i) =
        Function.update base a (base a + q ⟨a, haI⟩ * s₀ a) := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [base, haI, haS]
      · simp [base, hia]
    rw [hupd]
    have hstep : ∀ m : ℕ, c' (Function.update base a (base a + m * s₀ a)) = c' base := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 : Function.update base a (base a + (m + 1) * s₀ a) =
            Function.update (Function.update base a (base a + m * s₀ a)) a
              ((Function.update base a (base a + m * s₀ a)) a + s₀ a) := by
          ext i
          by_cases hia : i = a
          · subst hia; simp; ring
          · simp [hia]
        have hge : r₀ a ≤ (Function.update base a (base a + m * s₀ a)) a := by
          dsimp only [base]; simp only [Function.update_self, haI, dite_true]; omega
        rw [h1, hper _ a hge, ihm]
    rw [hstep, ih hS'I]

private lemma tsum_fibOf_eq {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    (c' : (Fin r → ℕ) → ℤ) (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (hper : ∀ (n : Fin r → ℕ) (i : Fin r), r₀ i ≤ n i →
      c' (Function.update n i (n i + s₀ i)) = c' n)
    (I : Finset (Fin r)) :
    (∑' n : {n : Fin r → ℕ | ∀ i, i ∈ I ↔ r₀ i ≤ n i},
      (c' n.1 : ℝ) / ∏ i : Fin r, (a i : ℝ) ^ n.1 i) =
    ((MvPolynomial.aeval (fun i ↦ (a i : ℚ))
        (slicePoly c' r₀ s₀ I * ∏ i ∈ Finset.univ \ I, (X i ^ s₀ i - 1)) /
      approxDenom a r₀ s₀ : ℚ) : ℝ) := by
  have hI_sub : I ⊆ Finset.univ := Finset.subset_univ I
  rw [← (fibEquiv r₀ hs₀ I).tsum_eq]
  have hterm_eq : ∀ p : BoxDom r₀ s₀ I × (I → ℕ),
      ((c' ((fibEquiv r₀ hs₀ I) p).1 : ℝ) /
        ∏ i : Fin r, (a i : ℝ) ^ ((fibEquiv r₀ hs₀ I) p).1 i) =
      ((c' (fun i ↦ if i ∈ I then r₀ i + p.1.1 i else p.1.1 i) : ℝ) *
        (∏ i ∈ Finset.univ \ I, ((a i : ℝ)⁻¹) ^ p.1.1 i) *
        (∏ i ∈ I, ((a i : ℝ)⁻¹) ^ (r₀ i + p.1.1 i))) *
      ∏ j : I, (((a j.1 : ℝ)⁻¹) ^ (s₀ j.1)) ^ p.2 j := by
    rintro ⟨⟨t, ht⟩, q⟩
    change (c' (fibPoint r₀ s₀ I t q) : ℝ) / ∏ i : Fin r, (a i : ℝ) ^ fibPoint r₀ s₀ I t q i = _
    rw [c'_fibPoint_eq c' r₀ s₀ hper I t q, div_eq_mul_inv, inv_prod_pow_eq,
      ← Finset.prod_sdiff hI_sub, ← Finset.prod_coe_sort I]
    have h1 : ∏ i ∈ Finset.univ \ I, ((a i : ℝ)⁻¹) ^ fibPoint r₀ s₀ I t q i =
        ∏ i ∈ Finset.univ \ I, ((a i : ℝ)⁻¹) ^ t i :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [fibPoint, (Finset.mem_sdiff.mp hi).2]
    have h2 : ∏ j : I, ((a j.1 : ℝ)⁻¹) ^ fibPoint r₀ s₀ I t q j.1 =
        (∏ j : I, ((a j.1 : ℝ)⁻¹) ^ (r₀ j.1 + t j.1)) *
          ∏ j : I, (((a j.1 : ℝ)⁻¹) ^ s₀ j.1) ^ q j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [fibPoint, j.2, dite_true, pow_add, ← pow_mul, mul_comm (q j)]
    rw [h1, h2, Finset.prod_coe_sort I (fun i ↦ ((a i : ℝ)⁻¹) ^ (r₀ i + t i))]
    ring
  rw [tsum_congr hterm_eq]
  have hq_sum : ∀ j : I,
      Summable (fun m : ℕ ↦ (((a j.1 : ℝ)⁻¹) ^ s₀ j.1) ^ m) := fun j ↦ by
    refine summable_geometric_of_lt_one (by positivity) ?_
    have hai : (2 : ℝ) ≤ a j.1 := Nat.ofNat_le_cast.mpr (ha j.1)
    have hlt1 : (a j.1 : ℝ)⁻¹ < 1 := by rw [inv_lt_one₀ (by linarith)]; linarith
    exact pow_lt_one₀ (by positivity) hlt1 (by have := hs₀ j.1; omega)
  let qTerm : (I → ℕ) → ℝ := fun q ↦ ∏ j : I, (((a j.1 : ℝ)⁻¹) ^ s₀ j.1) ^ q j
  have hq_prod_sum : Summable qTerm :=
    summable_fintype_prod_nonneg (fun _ _ ↦ by positivity) hq_sum
  let cCoeff : BoxDom r₀ s₀ I → ℝ := fun t ↦
    (c' (fun i ↦ if i ∈ I then r₀ i + t.1 i else t.1 i) : ℝ) *
      (∏ i ∈ Finset.univ \ I, ((a i : ℝ)⁻¹) ^ t.1 i) *
      (∏ i ∈ I, ((a i : ℝ)⁻¹) ^ (r₀ i + t.1 i))
  change ∑' p : BoxDom r₀ s₀ I × (I → ℕ), cCoeff p.1 * qTerm p.2 = _
  rw [tsum_prod_fintype_left cCoeff qTerm hq_prod_sum]
  have hgeom_prod : ∑' q : I → ℕ, qTerm q =
      ∏ i ∈ I, ((a i : ℝ) ^ s₀ i / ((a i : ℝ) ^ s₀ i - 1)) := by
    rw [tsum_fintype_prod_nonneg (fun _ _ ↦ by positivity) hq_sum, ← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hai : (2 : ℝ) ≤ a j.1 := Nat.ofNat_le_cast.mpr (ha j.1)
    have hlt1 : (a j.1 : ℝ)⁻¹ < 1 := by rw [inv_lt_one₀ (by linarith)]; linarith
    rw [tsum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) hlt1 (by have := hs₀ j.1; omega))]
    have hpow_ne : (a j.1 : ℝ) ^ s₀ j.1 ≠ 0 := by positivity
    have hsub_ne : (a j.1 : ℝ) ^ s₀ j.1 - 1 ≠ 0 := by
      have hge2 : (2 : ℝ) ≤ (a j.1 : ℝ) ^ s₀ j.1 :=
        (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans
          (le_trans (pow_le_pow_right₀ (by norm_num) (hs₀ j.1))
            (pow_le_pow_left₀ (by norm_num) hai _))
      linarith
    rw [inv_pow]
    field_simp [hpow_ne, hsub_ne]
  rw [hgeom_prod, map_mul, map_prod]
  simp only [map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  have hrat := congrArg (fun q : ℚ ↦ (q : ℝ)) (slicePoly_eval_div ha c' r₀ hs₀ I)
  push_cast at hrat ⊢
  rw [hrat, Finset.sum_mul]
  refine Finset.sum_bij (M := ℝ) (fun (t : BoxDom r₀ s₀ I) _ ↦ t.1) ?_ ?_ ?_ ?_
  · intro t _; rw [Fintype.mem_piFinset]; intro i; by_cases hi : i ∈ I <;> simpa [hi] using t.2 i
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro t ht
    rw [Fintype.mem_piFinset] at ht
    refine ⟨⟨t, fun i ↦ by by_cases hi : i ∈ I <;> simpa [hi] using ht i⟩, Finset.mem_univ _, rfl⟩
  · intro t _; dsimp only [cCoeff]; rw [Finset.prod_mul_distrib]; ring

private lemma approxPoly_eval_div {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    {c' : (Fin r → ℕ) → ℤ} {M : ℕ} (hc' : ∀ n, |c' n| ≤ (M : ℤ))
    (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (hper : ∀ (n : Fin r → ℕ) (i : Fin r), r₀ i ≤ n i →
      c' (Function.update n i (n i + s₀ i)) = c' n) :
    ((MvPolynomial.aeval (fun i ↦ (a i : ℚ)) (approxPoly c' r₀ s₀) /
        approxDenom a r₀ s₀ : ℚ) : ℝ) =
      multiAutoSeries a c' := by
  have hsum := summable_multiAutoSeries ha hc'
  let gTerm : (Fin r → ℕ) → ℝ := fun n ↦ (c' n : ℝ) / ∏ i : Fin r, (a i : ℝ) ^ n i
  let fibOf : Finset (Fin r) → Set (Fin r → ℕ) :=
    fun I ↦ {n : Fin r → ℕ | ∀ i, i ∈ I ↔ r₀ i ≤ n i}
  have hpart : ∀ n : Fin r → ℕ,
      gTerm n = ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset, (fibOf I).indicator gTerm n := by
    intro n
    let I₀ : Finset (Fin r) := Finset.univ.filter (fun i ↦ r₀ i ≤ n i)
    have hI₀_mem : I₀ ∈ (Finset.univ : Finset (Fin r)).powerset :=
      Finset.mem_powerset.mpr (Finset.subset_univ _)
    have hn_mem : n ∈ fibOf I₀ := fun i ↦ by simp [I₀]
    rw [Finset.sum_eq_single I₀]
    · exact (Set.indicator_of_mem hn_mem gTerm).symm
    · intro I _ hne
      refine Set.indicator_of_notMem (fun (h : n ∈ fibOf I) ↦ hne ?_) gTerm
      ext i; simp [I₀, h i]
    · intro hnot; exact absurd hI₀_mem hnot
  rw [multiAutoSeries_def]
  have htsum_eq : ∑' n : Fin r → ℕ, gTerm n =
      ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset, ∑' n : fibOf I, gTerm n.1 := by
    calc ∑' n : Fin r → ℕ, gTerm n
        = ∑' n : Fin r → ℕ,
            ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset, (fibOf I).indicator gTerm n := by
          congr 1; ext n; exact hpart n
      _ = ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset,
            ∑' n : Fin r → ℕ, (fibOf I).indicator gTerm n :=
          Summable.tsum_finsetSum fun I _ ↦ hsum.indicator (fibOf I)
      _ = ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset, ∑' n : fibOf I, gTerm n.1 :=
          Finset.sum_congr rfl fun I _ ↦ (_root_.tsum_subtype (fibOf I) gTerm).symm
  rw [htsum_eq]
  dsimp only [approxPoly]
  rw [map_sum, Finset.sum_div]
  push_cast
  refine Finset.sum_congr (M := ℝ) rfl fun I _ ↦ ?_
  rw [← Rat.cast_div]
  exact (tsum_fibOf_eq ha c' r₀ hs₀ hper I).symm

private lemma approxPoly_degreeOf_le (c' : (Fin r → ℕ) → ℤ) (r₀ s₀ : Fin r → ℕ) (i : Fin r) :
    (approxPoly c' r₀ s₀).degreeOf i ≤ r₀ i + s₀ i := by
  dsimp only [approxPoly]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun I _ ↦ ?_)
  refine (degreeOf_mul_le i _ _).trans ?_
  have hslice_deg : (slicePoly c' r₀ s₀ I).degreeOf i ≤ if i ∈ I then s₀ i else r₀ i := by
    unfold slicePoly
    refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun t _ ↦ ?_)
    by_cases hc0 : (c' fun j ↦ if j ∈ I then r₀ j + t j else t j) = 0
    · simp [hc0, degreeOf_zero]
    · rw [degreeOf_monomial_eq _ i hc0, Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs <;> omega
  have hprod_deg : (∏ j ∈ Finset.univ \ I, (X j ^ s₀ j - 1 : MvPolynomial (Fin r) ℤ)).degreeOf i ≤
      if i ∈ I then 0 else s₀ i := by
    refine (degreeOf_prod_le i _ _).trans ?_
    have hterm_deg : ∀ j ∈ Finset.univ \ I,
        (X j ^ s₀ j - 1 : MvPolynomial (Fin r) ℤ).degreeOf i ≤ if j = i then s₀ i else 0 := by
      intro j _
      refine (degreeOf_sub_le i _ _).trans (max_le ?_ (by simp [degreeOf_one]))
      by_cases hji : j = i
      · subst hji; simp [degreeOf_X_self_pow]
      · simp [hji, degreeOf_X_pow_of_ne _ (Ne.symm hji)]
    calc ∑ j ∈ Finset.univ \ I, (X j ^ s₀ j - 1 : MvPolynomial (Fin r) ℤ).degreeOf i
        ≤ ∑ j ∈ Finset.univ \ I, (if j = i then s₀ i else 0) := Finset.sum_le_sum hterm_deg
      _ ≤ if i ∈ I then 0 else s₀ i := by
        by_cases hi : i ∈ I
        · simp [hi]
        · simp [hi, Finset.sum_ite_eq']
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte] at hslice_deg hprod_deg
    omega
  · simp only [hi, ↓reduceIte] at hslice_deg hprod_deg
    omega

private def approxBoxOf (r₀ s₀ : Fin r → ℕ) (I : Finset (Fin r)) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun i ↦ if i ∈ I then Finset.range (s₀ i) else Finset.range (r₀ i))

private noncomputable def approxExpOf (s₀ r₀ : Fin r → ℕ) (I : Finset (Fin r)) (t : Fin r → ℕ)
    (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦
    (if i ∈ I then s₀ i - t i else r₀ i - t i) + (if i ∈ J then s₀ i else 0)

private def approxTermOf (c' : (Fin r → ℕ) → ℤ) (r₀ : Fin r → ℕ) (I : Finset (Fin r))
    (t : Fin r → ℕ) (J : Finset (Fin r)) : ℤ :=
  (c' fun i ↦ if i ∈ I then r₀ i + t i else t i) *
    (-1 : ℤ) ^ ((Finset.univ \ I) \ J).card

private def approxTriples (r₀ s₀ : Fin r → ℕ) :
    Finset (Sigma (fun _ : Finset (Fin r) ↦ (Fin r → ℕ) × Finset (Fin r))) :=
  (Finset.univ : Finset (Fin r)).powerset.sigma fun I ↦
    approxBoxOf r₀ s₀ I ×ˢ (Finset.univ \ I).powerset

private lemma abs_approxPoly_coeff_le {c' : (Fin r → ℕ) → ℤ} {M : ℕ}
    (hc' : ∀ n, |c' n| ≤ (M : ℤ)) (r₀ s₀ : Fin r → ℕ) (d : Fin r →₀ ℕ) :
    |(approxPoly c' r₀ s₀).coeff d| ≤ ((2 ^ r : ℕ) : ℤ) * (M : ℤ) := by
  dsimp only [approxPoly]
  rw [coeff_sum]
  let boxOf := approxBoxOf r₀ s₀
  let expOf := approxExpOf s₀ r₀
  let termOf := approxTermOf c' r₀
  have hcoeff_I : ∀ I : Finset (Fin r),
      (slicePoly c' r₀ s₀ I * ∏ i ∈ Finset.univ \ I, (X i ^ s₀ i - 1)).coeff d =
        ∑ p ∈ boxOf I ×ˢ (Finset.univ \ I).powerset,
          if expOf I p.1 p.2 = d then termOf I p.1 p.2 else 0 := by
    intro I
    have hprod_expand :
        ∏ i ∈ Finset.univ \ I, (X i ^ s₀ i - 1 : MvPolynomial (Fin r) ℤ) =
          ∑ J ∈ (Finset.univ \ I).powerset,
            monomial (Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ J then s₀ i else 0)
              ((-1 : ℤ) ^ ((Finset.univ \ I) \ J).card) := by
      have hsub_add : ∀ i : Fin r, (X i ^ s₀ i - 1 : MvPolynomial (Fin r) ℤ) =
          X i ^ s₀ i + (-1 : MvPolynomial (Fin r) ℤ) := fun i ↦ sub_eq_add_neg _ _
      simp_rw [hsub_add]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.mem_powerset] at hJ
      have h1 : ∏ i ∈ J, (X i ^ s₀ i : MvPolynomial (Fin r) ℤ) =
          monomial (Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ J then s₀ i else 0) 1 := by
        clear hJ
        induction J using Finset.induction_on with
        | empty =>
          have hzero_exp : (Finsupp.equivFunOnFinite.symm fun _ : Fin r ↦ (0 : ℕ)) = 0 := by
            ext i; simp
          simp [hzero_exp]
        | @insert a J haJ ih =>
          rw [Finset.prod_insert haJ, ih, X_pow_eq_monomial, monomial_mul_monomial]
          refine congrArg (fun s ↦ monomial s (1 : ℤ)) ?_
          ext j
          by_cases hja : j = a
          · subst hja; simp [haJ]
          · simp [hja]
      have h2 : ∏ _i ∈ (Finset.univ \ I) \ J, (-1 : MvPolynomial (Fin r) ℤ) =
          C ((-1 : ℤ) ^ ((Finset.univ \ I) \ J).card) := by
        rw [Finset.prod_const, map_pow, map_neg, map_one]
      rw [h1, h2, mul_comm, C_mul_monomial, mul_one]
    rw [slicePoly, hprod_expand, Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
    rw [coeff_sum]
    simp_rw [coeff_sum, coeff_monomial]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hadd_eq :
        ((Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ I then s₀ i - p.1 i else r₀ i - p.1 i) +
          Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ p.2 then s₀ i else 0) =
          expOf I p.1 p.2 := by
      ext i; simp [expOf, approxExpOf]
    rw [hadd_eq]
    rfl
  simp_rw [hcoeff_I]
  let Triples := approxTriples r₀ s₀
  let Matching := Triples.filter fun x ↦ expOf x.1 x.2.1 x.2.2 = d
  have hsum_eq :
      (∑ I ∈ (Finset.univ : Finset (Fin r)).powerset,
        ∑ p ∈ boxOf I ×ˢ (Finset.univ \ I).powerset,
          if expOf I p.1 p.2 = d then termOf I p.1 p.2 else 0) =
      ∑ x ∈ Matching, termOf x.1 x.2.1 x.2.2 := by
    have hsig :
        (∑ x ∈ Triples, if expOf x.1 x.2.1 x.2.2 = d then termOf x.1 x.2.1 x.2.2 else 0) =
        ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset,
          ∑ p ∈ boxOf I ×ˢ (Finset.univ \ I).powerset,
            if expOf I p.1 p.2 = d then termOf I p.1 p.2 else 0 :=
      Finset.sum_sigma _ _ _
    rw [← hsig]
    dsimp only [Matching]
    rw [Finset.sum_filter]
  rw [hsum_eq]
  let proj : Sigma (fun _ : Finset (Fin r) ↦ (Fin r → ℕ) × Finset (Fin r)) → (Fin r → Fin 3) :=
    fun x i ↦ if i ∈ x.1 then 0 else if i ∈ x.2.2 then 1 else 2
  let allowed : Fin r → Finset (Fin 3) := fun i ↦
    if d i ≤ s₀ i then ({0, 2} : Finset (Fin 3)) else ({1, 2} : Finset (Fin 3))
  let AllowedBox : Finset (Fin r → Fin 3) := Fintype.piFinset allowed
  have hmaps : Set.MapsTo proj (Matching : Set _) (AllowedBox : Set _) := by
    intro x hx
    dsimp only [Matching, Triples, approxTriples] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product] at hx
    dsimp only [approxBoxOf] at hx
    rw [Fintype.mem_piFinset, Finset.mem_powerset] at hx
    rcases hx with ⟨⟨_, ⟨ht, hJ⟩⟩, hexp⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hdi : d i = (if i ∈ x.1 then s₀ i - x.2.1 i else r₀ i - x.2.1 i) +
        (if i ∈ x.2.2 then s₀ i else 0) := by
      have := congrFun (congrArg Finsupp.equivFunOnFinite hexp) i
      simpa [expOf, approxExpOf] using this.symm
    dsimp only [proj, allowed]
    split_ifs with hle hiI hiJ hiI2
    · simp
    · exfalso
      have hti : x.2.1 i < r₀ i := by simpa [boxOf, approxBoxOf, hiI] using ht i
      simp only [hiI, ↓reduceIte, hiJ] at hdi
      omega
    · simp
    · exfalso
      rw [Finset.mem_powerset] at hJ
      have hiJ2 : i ∉ x.2.2 := fun h ↦ (Finset.mem_sdiff.mp (hJ h)).2 hiI2
      have hti : x.2.1 i < s₀ i := by simpa [boxOf, approxBoxOf, hiI2] using ht i
      simp only [hiI2, hiJ2, ↓reduceIte] at hdi
      omega
    · simp
    · simp
  have hinj : Set.InjOn proj (Matching : Set _) := by
    intro x₁ hx₁ x₂ hx₂ hproj
    dsimp only [Matching, Triples, approxTriples] at hx₁ hx₂
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product] at hx₁ hx₂
    dsimp only [approxBoxOf] at hx₁ hx₂
    rw [Fintype.mem_piFinset, Finset.mem_powerset] at hx₁ hx₂
    rcases hx₁ with ⟨⟨_, ⟨ht₁, hJ₁⟩⟩, hexp₁⟩
    rcases hx₂ with ⟨⟨_, ⟨ht₂, hJ₂⟩⟩, hexp₂⟩
    rw [Finset.mem_powerset] at hJ₁ hJ₂
    have hI_eq : x₁.1 = x₂.1 := by
      ext i
      have hi := congrFun hproj i
      dsimp only [proj] at hi
      split_ifs at hi <;> simp_all
    have hJ_eq : x₁.2.2 = x₂.2.2 := by
      ext i
      by_cases hiI : i ∈ x₂.1
      · have h1 : i ∉ x₁.2.2 := fun h ↦ (Finset.mem_sdiff.mp (hJ₁ h)).2 (hI_eq ▸ hiI)
        have h2 : i ∉ x₂.2.2 := fun h ↦ (Finset.mem_sdiff.mp (hJ₂ h)).2 hiI
        exact iff_of_false h1 h2
      · have hi := congrFun hproj i
        dsimp only [proj] at hi
        rw [hI_eq] at hi
        simp only [hiI, ↓reduceIte] at hi
        split_ifs at hi <;> simp_all
    have ht_eq : x₁.2.1 = x₂.2.1 := by
      ext i
      have hd1 := congrFun (congrArg Finsupp.equivFunOnFinite hexp₁) i
      have hd2 := congrFun (congrArg Finsupp.equivFunOnFinite hexp₂) i
      simp only [expOf, approxExpOf, Equiv.apply_symm_apply] at hd1 hd2
      rw [hI_eq, hJ_eq] at hd1
      by_cases hiI : i ∈ x₂.1
      · have ht1i : x₁.2.1 i < s₀ i := by
          simpa [boxOf, approxBoxOf, hI_eq, hiI] using ht₁ i
        have ht2i : x₂.2.1 i < s₀ i := by
          simpa [boxOf, approxBoxOf, hiI] using ht₂ i
        simp only [hiI, ↓reduceIte] at hd1 hd2
        omega
      · have ht1i : x₁.2.1 i < r₀ i := by
          simpa [boxOf, approxBoxOf, hI_eq, hiI] using ht₁ i
        have ht2i : x₂.2.1 i < r₀ i := by
          simpa [boxOf, approxBoxOf, hiI] using ht₂ i
        simp only [hiI, ↓reduceIte] at hd1 hd2
        omega
    rcases x₁ with ⟨I₁, t₁, J₁⟩
    rcases x₂ with ⟨I₂, t₂, J₂⟩
    dsimp only at hI_eq hJ_eq ht_eq
    subst hI_eq hJ_eq ht_eq
    rfl
  have hcard_box : AllowedBox.card = ∏ i : Fin r, (allowed i).card := Fintype.card_piFinset allowed
  have hcard_le : Matching.card ≤ 2 ^ r := by
    have h1 : Matching.card ≤ AllowedBox.card := by
      clear_value Matching AllowedBox
      exact Finset.card_le_card_of_injOn proj hmaps hinj
    calc Matching.card ≤ AllowedBox.card := h1
      _ = ∏ i : Fin r, (allowed i).card := hcard_box
      _ ≤ ∏ _i : Fin r, 2 :=
        Finset.prod_le_prod fun i _ ↦ by dsimp only [allowed]; split_ifs <;> decide
      _ = 2 ^ r := by simp
  calc |∑ x ∈ Matching, termOf x.1 x.2.1 x.2.2|
      ≤ ∑ x ∈ Matching, |termOf x.1 x.2.1 x.2.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Matching, (M : ℤ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        dsimp only [termOf, approxTermOf]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact hc' _
    _ = (Matching.card : ℤ) * (M : ℤ) := by simp
    _ ≤ ((2 ^ r : ℕ) : ℤ) * (M : ℤ) := by gcongr

/-- **Proposition 4.1**: for any bases `a_1, …, a_r ≥ 2`, preperiods
`r₀`, positive periods `s₀`, and coordinatewise `s₀`-eventually-periodic integer array `c'`
bounded by `M`, the series `multiAutoSeries a c'` equals the rational number
`approxPoly c' r₀ s₀ (a_1, …, a_r) / approxDenom a r₀ s₀`, where `approxPoly c' r₀ s₀` has degree at
most `r₀(i) + s₀(i)` in each `X_i` and all coefficients bounded in absolute value by `2^r * M`. -/
theorem exists_approxPoly_rat_rep {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    {c' : (Fin r → ℕ) → ℤ} {M : ℕ} (hc' : ∀ n, |c' n| ≤ (M : ℤ))
    (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (hper : ∀ (n : Fin r → ℕ) (i : Fin r), r₀ i ≤ n i →
      c' (Function.update n i (n i + s₀ i)) = c' n) :
    let P : MvPolynomial (Fin r) ℤ := approxPoly c' r₀ s₀
    ((MvPolynomial.aeval (fun i ↦ (a i : ℚ)) P / approxDenom a r₀ s₀ : ℚ) : ℝ) =
      multiAutoSeries a c' ∧
    (∀ i : Fin r, P.degreeOf i ≤ r₀ i + s₀ i) ∧
    (∀ d : Fin r →₀ ℕ, |P.coeff d| ≤ ((2 ^ r : ℕ) : ℤ) * (M : ℤ)) :=
  ⟨approxPoly_eval_div ha hc' r₀ hs₀ hper,
   approxPoly_degreeOf_le c' r₀ s₀,
   abs_approxPoly_coeff_le hc' r₀ s₀⟩
end ApproxPolynomial
end Papers.arxiv_2604_12468
