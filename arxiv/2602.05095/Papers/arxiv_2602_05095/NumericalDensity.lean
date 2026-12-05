module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05095.EulerProduct
public import Papers.arxiv_2602_05095.StochasticModel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_05095.PrimePowerTails

/-!
# Certified Numerical Evaluation of Dead-End Densities

Formalizes the reduction of the dead-end Euler-product sums for base $10$ and the prime bases
$b \in \{2, 3, 5, 7\}$ to finite rational linear combinations of the tail Euler products
$\prod_{p \ge 7} (1 - a / p^2)$, together with high-precision certified rational enclosures via
logarithmic prime-power series perturbation around the certified tail enclosures for
$S_k = \sum_{p > 73} p^{-2k}$, from Evan Chen et al., *Dead ends in square-free digit walks*
(`arXiv:2602.05095v2`, `main.tex`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `primesGeSevenEulerProd`, `primesGeSevenEulerProd_def`, `primesGt73EulerProd`,
  `primesGt73EulerProd_def`: tail Euler products $\prod_{p \ge 7}(1 - a/p^2)$ and
  $\prod_{p > 73}(1 - a/p^2)$.
- `decimalObstructionCount_three_eq`, `decimalEulerProductConst_eq_mul_primesGeSevenEulerProd`:
  closed-form evaluation of $\nu_3(S)$ and factorization of base-$10$ Euler products.
- `decimalDeadEndDensity_eq_linear_comb`, `decimalDeadEndDensity_eq_sum_fin_eight`,
  `deadEndDensity_two_eq_linear_comb`, `deadEndDensity_three_eq_linear_comb`,
  `deadEndDensity_five_eq_linear_comb`, `deadEndDensity_seven_eq_linear_comb`:
  exact rational linear combinations reducing dead-end densities to tail products over $p \ge 7$.
- `decimalDeadEndDensity_bounds`, `decimalDeadEndDensity_pos_of_bounds`,
  `decimalDeadEndDensity_approx_thm_main`: certified enclosure
  $1.31705 \times 10^{-9} < c_{\mathrm{dead}} < 1.31706 \times 10^{-9}$ and positivity.
- `stochastic_prediction_div_decimalDeadEndDensity_bounds`: certified comparison showing the
  stochastic prediction $\rho P_1$ exceeds $c_{\mathrm{dead}}$ by a factor in $(39600, 39700)$.
- `deadEndDensity_two_bounds`, `deadEndDensity_three_bounds`, `deadEndDensity_five_bounds`,
  `deadEndDensity_seven_bounds`: certified enclosures for prime bases $b \in \{2, 3, 5, 7\}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.05095v2`):
- **Abstract & Section 1** (`\label{thm:main}`, lines 329–356): `decimalDeadEndDensity_bounds`,
  `decimalDeadEndDensity_pos_of_bounds`, `decimalDeadEndDensity_approx_thm_main`,
  `stochastic_prediction_div_decimalDeadEndDensity_bounds`.
- **Section 1, Table 1** (`\label{tab:cdead-b}`, lines 399–419): `deadEndDensity_two_bounds`,
  `deadEndDensity_three_bounds`, `deadEndDensity_five_bounds`, `deadEndDensity_seven_bounds`.
- **Section 4.1–4.2** (lines 900–984): `primesGeSevenEulerProd`, `primesGt73EulerProd`,
  `decimalObstructionCount_three_eq`, `decimalDeadEndDensity_eq_linear_comb`,
  `decimalDeadEndDensity_eq_sum_fin_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05095

open Filter Finset
open scoped Topology

/-! ### Tail Euler Products Over Primes `p ≥ 7` and `p > 73` -/

section TailEulerProducts

/-- The tail Euler product $\prod_{p \ge 7} (1 - a / p^2)$ over all primes $p \ge 7$. -/
noncomputable def primesGeSevenEulerProd (a : ℕ) : ℝ :=
  ∏' p : {p : Nat.Primes // 7 ≤ (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding for `primesGeSevenEulerProd`. -/
theorem primesGeSevenEulerProd_def (a : ℕ) :
    primesGeSevenEulerProd a =
      ∏' p : {p : Nat.Primes // 7 ≤ (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by rfl

/-- The tail Euler product $\prod_{p > 73} (1 - a / p^2)$ over all primes $p > 73$. -/
noncomputable def primesGt73EulerProd (a : ℕ) : ℝ :=
  ∏' p : {p : Nat.Primes // 73 < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding for `primesGt73EulerProd`. -/
theorem primesGt73EulerProd_def (a : ℕ) :
    primesGt73EulerProd a =
      ∏' p : {p : Nat.Primes // 73 < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by rfl

private def primes7To73 : Finset ℕ :=
  {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}

private lemma primes7To73_eq_filter :
    primes7To73 = (Finset.Icc 7 73).filter Nat.Prime := by decide

private lemma summable_primes_div_sq (a : ℕ) :
    Summable fun p : Nat.Primes ↦ (a : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  have h1 : Summable fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.Primes.coe_nat_injective
  exact (h1.mul_left (a : ℝ)).congr fun _ ↦ by ring

private lemma multipliable_one_sub_div_sq_subtype (a : ℕ) (P : Nat.Primes → Prop) :
    Multipliable fun p : {p : Nat.Primes // P p} ↦
      (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
  refine multipliable_one_sub_of_summable (((summable_primes_div_sq a).subtype P).congr fun _ ↦ ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs]
  exact (abs_of_nonneg (by positivity)).symm

private lemma primesGeSevenEulerProd_split (a M : ℕ) (hM : 7 ≤ M) :
    primesGeSevenEulerProd a =
      (∏ p ∈ (Finset.Icc 7 M).filter Nat.Prime, (1 - (a : ℝ) / (p : ℝ) ^ 2)) *
        ∏' p : {p : Nat.Primes // M < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
  let P7 := {p : Nat.Primes // 7 ≤ (p : ℕ)}
  let F : Finset ℕ := (Finset.Icc 7 M).filter Nat.Prime
  let f : P7 → ℝ := fun p ↦ 1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2
  have hmem : ∀ q ∈ F, q.Prime ∧ 7 ≤ q ∧ q ≤ M := fun q hq ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hq; exact ⟨hq.2, hq.1.1, hq.1.2⟩
  let finP : Finset P7 := F.attach.map
    ⟨fun q ↦ ⟨⟨q.1, (hmem q.1 q.2).1⟩, (hmem q.1 q.2).2.1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : P7 ↦ (p.1 : ℕ)) h)⟩
  have hmem_finP : ∀ p : P7, p ∈ finP ↔ (p.1 : ℕ) ≤ M := fun p ↦ by
    simp only [finP, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨fun ⟨⟨q, hq⟩, hpq⟩ ↦ (congrArg (fun r : P7 ↦ (r.1 : ℕ)) hpq) ▸ (hmem q hq).2.2,
      fun hle ↦ ⟨⟨(p.1 : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2, hle⟩, p.1.prop⟩⟩,
        Subtype.ext ((Nat.Primes.coe_nat_inj _ _).mp rfl)⟩⟩
  let s : Set P7 := (finP : Set P7)
  have hs_mult : Multipliable (f ∘ (↑) : s → ℝ) :=
    ⟨∏ p ∈ finP.attach, f p.1, hasProd_fintype _⟩
  let eCompl : (↑sᶜ : Type) ≃ {p : Nat.Primes // M < (p : ℕ)} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hx := x.2; simp only [s, Set.mem_compl_iff, Finset.mem_coe, hmem_finP] at hx; omega⟩
      invFun := fun p ↦ ⟨⟨p.1, by have := p.2; omega⟩, by
        simp only [s, Set.mem_compl_iff, Finset.mem_coe, hmem_finP]; have := p.2; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hsc_mult : Multipliable (f ∘ (↑) : ↑sᶜ → ℝ) :=
    eCompl.multipliable_iff.mpr
      (multipliable_one_sub_div_sq_subtype a fun p : Nat.Primes ↦ M < (p : ℕ))
  have hsplit := (Multipliable.tprod_mul_tprod_compl (f := f) (s := s) hs_mult hsc_mult).symm
  have hhead : (∏' x : s, f x) = ∏ p ∈ F, (1 - (a : ℝ) / (p : ℝ) ^ 2) := by
    rw [show (∏' x : s, f x) = ∏ x ∈ finP, f x from Finset.tprod_subtype finP f]
    exact Finset.prod_bij (fun p _ ↦ (p.1 : ℕ))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2, (hmem_finP p).mp hp⟩, p.1.prop⟩)
      (fun _ _ _ _ h ↦ Subtype.ext ((Nat.Primes.coe_nat_inj _ _).mp h))
      (fun q hq ↦ ⟨⟨⟨q, (hmem q hq).1⟩, (hmem q hq).2.1⟩, (hmem_finP _).mpr (hmem q hq).2.2, rfl⟩)
      fun _ _ ↦ rfl
  have htail : (∏' x : ↑sᶜ, f x) =
      ∏' p : {p : Nat.Primes // M < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) :=
    eCompl.tprod_eq fun p ↦ 1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2
  rw [primesGeSevenEulerProd_def]; change ∏' p : P7, f p = _; rw [hsplit, hhead, htail]

private lemma primesGeSevenEulerProd_eq_prod_mul_primesGt73EulerProd (a : ℕ) :
    primesGeSevenEulerProd a =
      (∏ p ∈ primes7To73, (1 - (a : ℝ) / (p : ℝ) ^ 2)) * primesGt73EulerProd a := by
  rw [primesGeSevenEulerProd_split a 73 (by decide), ← primes7To73_eq_filter,
    ← primesGt73EulerProd_def]

private lemma primesGeSevenEulerProd_eq_seven_mul_gt_seven (a : ℕ) :
    primesGeSevenEulerProd a =
      (1 - (a : ℝ) / 49) *
        ∏' p : {p : Nat.Primes // 7 < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
  rw [primesGeSevenEulerProd_split a 7 le_rfl,
    show (Finset.Icc 7 7).filter Nat.Prime = ({7} : Finset ℕ) by decide, Finset.prod_singleton]
  norm_num

private lemma tsum_subtype_gt73_eq_primeEvenPowTail73 (k : ℕ) :
    (∑' p : {p : Nat.Primes // 73 < (p : ℕ)}, 1 / ((p.1 : ℕ) : ℝ) ^ (2 * k)) =
      primeEvenPowTail73 k := by
  rw [primeEvenPowTail73_def]
  let s : Set Nat.Primes := {p : Nat.Primes | 73 < (p : ℕ)}
  convert tsum_subtype s (fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ (2 * k)) using 1
  exact tsum_congr fun p ↦ by by_cases hp : 73 < (p : ℕ) <;> simp [s, Set.indicator, hp]

private lemma primesGt73EulerProd_eq_exp_neg_tsum_and_summable {a : ℕ} (ha : a ≤ 8) :
    primesGt73EulerProd a =
        Real.exp (- ∑' k : ℕ, ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) *
          primeEvenPowTail73 (k + 1)) ∧
      Summable (fun k : ℕ ↦
        ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * primeEvenPowTail73 (k + 1)) := by
  let P73 := {p : Nat.Primes // 73 < (p : ℕ)}
  let g : P73 → ℕ → ℝ := fun p k ↦
    ((a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) ^ (k + 1) / ((k : ℝ) + 1)
  have hdiv_lt : ∀ p : P73, |(a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2| < 1 := fun p ↦ by
    have hp73 : (73 : ℝ) < ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.2
    have ha_le : (a : ℝ) ≤ 8 := by exact_mod_cast ha
    rw [abs_of_nonneg (by positivity), div_lt_one (by nlinarith)]; nlinarith
  have hpos : ∀ p : P73, 0 < 1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2 := fun p ↦ by
    have hlt := hdiv_lt p; rw [abs_of_nonneg (by positivity)] at hlt; linarith
  have hu : Summable fun p : P73 ↦ -((a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) :=
    ((summable_primes_div_sq a).subtype (fun p : Nat.Primes ↦ 73 < (p : ℕ))).neg
  have hlog_sum : Summable fun p : P73 ↦ Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) :=
    (Real.summable_log_one_add_of_summable hu).congr fun _ ↦ by rw [sub_eq_add_neg]
  have hexp_prod :
      primesGt73EulerProd a =
        Real.exp (∑' p : P73, Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) := by
    have hhp : HasProd (fun p : P73 ↦ 1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)
        (Real.exp (∑' p : P73, Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2))) := by
      rw [HasProd]
      refine ((Real.continuous_exp.tendsto _).comp hlog_sum.hasSum).congr fun F ↦ ?_
      simp only [Function.comp_apply, Real.exp_sum]
      exact Finset.prod_congr rfl fun p _ ↦ Real.exp_log (hpos p)
    exact hhp.tprod_eq
  have hg_hasSum : ∀ p : P73,
      HasSum (g p) (-Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) :=
    fun p ↦ Real.hasSum_pow_div_log_of_abs_lt_one (hdiv_lt p)
  have hg_uncurry : Summable (Function.uncurry g) := by
    refine (summable_prod_of_nonneg fun pk ↦ ?_).mpr
      ⟨fun p ↦ (hg_hasSum p).summable, hlog_sum.neg.congr fun p ↦ ((hg_hasSum p).tsum_eq).symm⟩
    change 0 ≤ ((a : ℝ) / ((pk.1.1 : ℕ) : ℝ) ^ 2) ^ (pk.2 + 1) / ((pk.2 : ℝ) + 1); positivity
  have hcomm := hg_uncurry.tsum_comm
  have hlhs : (∑' p : P73, ∑' k : ℕ, g p k) =
      - ∑' p : P73, Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
    rw [tsum_congr fun p ↦ (hg_hasSum p).tsum_eq, tsum_neg]
  have hterm_eq : ∀ k : ℕ,
      (∑' p : P73, g p k) =
        ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * primeEvenPowTail73 (k + 1) := fun k ↦ by
    have hterm : ∀ p : P73, g p k =
        ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * (1 / ((p.1 : ℕ) : ℝ) ^ (2 * (k + 1))) := fun p ↦ by
      change ((a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) ^ (k + 1) / ((k : ℝ) + 1) = _
      rw [div_pow, ← pow_mul]; ring
    rw [tsum_congr hterm, tsum_mul_left, tsum_subtype_gt73_eq_primeEvenPowTail73]
  have hlog_eq :
      (∑' p : P73, Real.log (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) =
        - ∑' k : ℕ, ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * primeEvenPowTail73 (k + 1) := by
    have hrhs : (∑' k : ℕ, ∑' p : P73, g p k) =
        ∑' k : ℕ, ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * primeEvenPowTail73 (k + 1) :=
      tsum_congr hterm_eq
    linarith
  have hsum_k : Summable fun k : ℕ ↦
      ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * primeEvenPowTail73 (k + 1) := by
    have hswap : Summable (fun kp : ℕ × P73 ↦ g kp.2 kp.1) :=
      (Equiv.prodComm ℕ P73).summable_iff.mpr hg_uncurry
    exact (((summable_prod_of_nonneg (f := fun kp : ℕ × P73 ↦ g kp.2 kp.1) fun kp ↦ by
      change 0 ≤ ((a : ℝ) / ((kp.2.1 : ℕ) : ℝ) ^ 2) ^ (kp.1 + 1) / ((kp.1 : ℝ) + 1)
      positivity).mp hswap).2).congr hterm_eq
  exact ⟨by rw [hexp_prod, hlog_eq], hsum_k⟩

end TailEulerProducts

/-! ### Exact Weight Decompositions for Base `10` and Prime Bases `b ∈ {2, 3, 5, 7}` -/

section WeightDecompositions

private lemma localObstructionCount_of_sq_add_one {p : ℕ} (hp : 2 ≤ p) {S : Finset ℕ}
    (hS : S ⊆ baseDigits (p ^ 2 + 1)) :
    localObstructionCount p (p ^ 2 + 1) S = 1 + ((S.erase 0).erase (p ^ 2)).card := by
  let _ : NeZero (p ^ 2) := ⟨by positivity⟩
  rw [localObstructionCount_eq_card_badResidueZMod]
  let f : ℕ → ZMod (p ^ 2) := fun d ↦ -(d : ZMod (p ^ 2))
  have hbad : badResidueZMod p (p ^ 2 + 1) S = insert (0 : ZMod (p ^ 2)) (S.image f) := by
    ext x
    have hmod : ((p ^ 2 + 1 : ℕ) : ZMod (p ^ 2)) = 1 := by simp [Nat.cast_add]
    simp only [mem_badResidueZMod, Finset.mem_insert, Finset.mem_image]
    refine or_congr Iff.rfl (exists_congr fun d ↦ and_congr_right fun _ ↦ ?_)
    rw [hmod, one_mul]
    exact ⟨fun h ↦ (eq_neg_of_add_eq_zero_left h).symm, fun h ↦ by rw [← h, neg_add_cancel]⟩
  let T : Finset ℕ := (S.erase 0).erase (p ^ 2)
  have hset : insert (0 : ZMod (p ^ 2)) (S.image f) = insert (0 : ZMod (p ^ 2)) (T.image f) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_image, T, Finset.mem_erase]
    refine ⟨fun h ↦ ?_, fun h ↦ h.imp id fun ⟨d, ⟨_, _, hdS⟩, hx⟩ ↦ ⟨d, hdS, hx⟩⟩
    rcases h with rfl | ⟨d, hdS, rfl⟩
    · exact Or.inl rfl
    · by_cases hd0 : d = 0
      · subst hd0; exact Or.inl (by simp [f])
      · by_cases hdp : d = p ^ 2
        · subst hdp; exact Or.inl (by simp [f])
        · exact Or.inr ⟨d, ⟨hdp, hd0, hdS⟩, rfl⟩
  have hT_lt : ∀ d ∈ T, 0 < d ∧ d < p ^ 2 := fun d hd ↦ by
    simp only [T, Finset.mem_erase] at hd
    have hlt : d < p ^ 2 + 1 := mem_baseDigits.mp (hS hd.2.2); omega
  have h0_notMem : (0 : ZMod (p ^ 2)) ∉ T.image f := by
    simp only [Finset.mem_image, f]
    rintro ⟨d, hdT, hd0⟩
    have hv := congrArg ZMod.val (neg_eq_zero.mp hd0)
    rw [ZMod.val_natCast_of_lt (hT_lt d hdT).2, ZMod.val_zero] at hv
    have := (hT_lt d hdT).1; omega
  have hinj : Set.InjOn f T := fun d₁ hd₁ d₂ hd₂ hfd ↦ by
    have hv := congrArg ZMod.val (neg_inj.mp hfd)
    rwa [ZMod.val_natCast_of_lt (hT_lt d₁ hd₁).2, ZMod.val_natCast_of_lt (hT_lt d₂ hd₂).2] at hv
  rw [hbad, hset, Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injOn hinj]
  dsimp only [T]; omega

/-- Explicit closed-form evaluation of `decimalObstructionCount 3 S` for `S ⊆ decimalDigits`:
since `0 ≡ 9 (mod 9)` and `1, ..., 8` map to distinct nonzero residues modulo `9`,
`decimalObstructionCount 3 S = 1 + ((S.erase 0).erase 9).card`. -/
theorem decimalObstructionCount_three_eq {S : Finset ℕ} (hS : S ⊆ decimalDigits) :
    decimalObstructionCount 3 S = 1 + ((S.erase 0).erase 9).card :=
  localObstructionCount_of_sq_add_one (p := 3) (by decide) hS

private lemma localObstructionCount_prime_self {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hS : S ⊆ baseDigits p) :
    localObstructionCount p p S = if 0 ∈ S then p else 1 := by
  have hp_pos : 0 < p := hp.pos
  have hfilt :
      ((Finset.range (p ^ 2)).filter fun n ↦ p ^ 2 ∣ n ∨ ∃ d ∈ S, p ^ 2 ∣ p * n + d) =
        ((Finset.range (p ^ 2)).filter fun n ↦ p ^ 2 ∣ n ∨ (0 ∈ S ∧ p ∣ n)) := by
    refine Finset.filter_congr fun n _ ↦ or_congr Iff.rfl ⟨fun ⟨d, hdS, hdvd⟩ ↦ ?_,
      fun ⟨h0S, hpn⟩ ↦ ⟨0, h0S, by rw [add_zero, sq]; exact mul_dvd_mul_left p hpn⟩⟩
    have hpd : p ∣ d := (Nat.dvd_add_right (dvd_mul_right p n)).mp
      (dvd_trans (dvd_pow_self p two_ne_zero) hdvd)
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hpd (mem_baseDigits.mp (hS hdS))
    subst hd0; rw [add_zero, sq] at hdvd
    exact ⟨hdS, (mul_dvd_mul_iff_left hp_pos.ne').mp hdvd⟩
  rw [localObstructionCount_def, hfilt]
  by_cases h0 : 0 ∈ S
  · simp only [h0, true_and, ↓reduceIte]
    have hmul : ((Finset.range (p ^ 2)).filter fun n ↦ p ^ 2 ∣ n ∨ p ∣ n) =
        (Finset.range p).image (fun k ↦ p * k) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      refine ⟨fun ⟨hnlt, h⟩ ↦ ?_, fun ⟨k, hk, hkn⟩ ↦ by
        subst hkn
        exact ⟨by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hk hp_pos, Or.inr (dvd_mul_right p k)⟩⟩
      have hpn : p ∣ n := h.elim (dvd_trans (dvd_pow_self p two_ne_zero)) id
      rcases hpn with ⟨k, rfl⟩
      exact ⟨k, by rw [sq] at hnlt; exact (Nat.mul_lt_mul_left hp_pos).mp hnlt, rfl⟩
    rw [hmul, Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne'), Finset.card_range]
  · simp only [h0, false_and, or_false, ↓reduceIte]
    have hsing : ((Finset.range (p ^ 2)).filter fun n ↦ p ^ 2 ∣ n) = {0} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hn, hd⟩ ↦ Nat.eq_zero_of_dvd_of_lt hd hn,
        fun h ↦ h ▸ ⟨pow_pos hp_pos 2, dvd_zero _⟩⟩
    rw [hsing, Finset.card_singleton]

private lemma localObstructionCount_two_seven {S : Finset ℕ} (hS : S ⊆ baseDigits 7) :
    localObstructionCount 2 7 S =
      1 + (if 1 ∈ S ∨ 5 ∈ S then 1 else 0) + (if 2 ∈ S ∨ 6 ∈ S then 1 else 0) +
        (if 3 ∈ S then 1 else 0) := by
  rw [localObstructionCount_def, show (2 : ℕ) ^ 2 = 4 by decide, Finset.card_filter,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  have h0 : 4 ∣ 0 ∨ ∃ d ∈ S, 4 ∣ 7 * 0 + d := Or.inl (dvd_zero 4)
  have h1 : (4 ∣ 1 ∨ ∃ d ∈ S, 4 ∣ 7 * 1 + d) ↔ (1 ∈ S ∨ 5 ∈ S) :=
    ⟨fun h ↦ by
      rcases h with h | ⟨d, hdS, hdvd⟩
      · omega
      · have hdlt : d < 7 := mem_baseDigits.mp (hS hdS)
        interval_cases d <;> first | exact Or.inl hdS | exact Or.inr hdS | omega,
     fun h ↦ h.elim (fun h ↦ Or.inr ⟨1, h, by decide⟩) (fun h ↦ Or.inr ⟨5, h, by decide⟩)⟩
  have h2 : (4 ∣ 2 ∨ ∃ d ∈ S, 4 ∣ 7 * 2 + d) ↔ (2 ∈ S ∨ 6 ∈ S) :=
    ⟨fun h ↦ by
      rcases h with h | ⟨d, hdS, hdvd⟩
      · omega
      · have hdlt : d < 7 := mem_baseDigits.mp (hS hdS)
        interval_cases d <;> first | exact Or.inl hdS | exact Or.inr hdS | omega,
     fun h ↦ h.elim (fun h ↦ Or.inr ⟨2, h, by decide⟩) (fun h ↦ Or.inr ⟨6, h, by decide⟩)⟩
  have h3 : (4 ∣ 3 ∨ ∃ d ∈ S, 4 ∣ 7 * 3 + d) ↔ 3 ∈ S :=
    ⟨fun h ↦ by
      rcases h with h | ⟨d, hdS, hdvd⟩
      · omega
      · have hdlt : d < 7 := mem_baseDigits.mp (hS hdS)
        interval_cases d <;> first | exact hdS | omega,
     fun h ↦ Or.inr ⟨3, h, by decide⟩⟩
  simp only [h0, h1, h2, h3, ↓reduceIte]

private lemma truncatedEulerProduct_five (b : ℕ) (S : Finset ℕ) :
    truncatedEulerProduct b 5 S =
      (1 - (localObstructionCount 2 b S : ℝ) / 4) *
      (1 - (localObstructionCount 3 b S : ℝ) / 9) *
      (1 - (localObstructionCount 5 b S : ℝ) / 25) := by
  have h5 : primesUpTo 5 = ({2, 3, 5} : Finset ℕ) := by
    rw [primesUpTo_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]; decide
  rw [truncatedEulerProduct_def, h5]; norm_num [prod_insert, prod_singleton]; ring

private lemma truncatedEulerProduct_seven (b : ℕ) (S : Finset ℕ) :
    truncatedEulerProduct b 7 S =
      (1 - (localObstructionCount 2 b S : ℝ) / 4) *
      (1 - (localObstructionCount 3 b S : ℝ) / 9) *
      (1 - (localObstructionCount 5 b S : ℝ) / 25) *
      (1 - (localObstructionCount 7 b S : ℝ) / 49) := by
  have h7 : primesUpTo 7 = ({2, 3, 5, 7} : Finset ℕ) := by
    rw [primesUpTo_def, show ⌊(7 : ℝ)⌋₊ = 7 by norm_num]; decide
  rw [truncatedEulerProduct_def, h7]; norm_num [prod_insert, prod_singleton]; ring

private lemma eulerProductConst_eq_mul_primesGeSevenEulerProd_of_le_ten
    {b : ℕ} (hb : ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ p ∣ b) (hb49 : b ≤ 49)
    {S : Finset ℕ} (hS : S ⊆ baseDigits b) :
    eulerProductConst b S =
      (1 - (localObstructionCount 2 b S : ℝ) / 4) *
      (1 - (localObstructionCount 3 b S : ℝ) / 9) *
      (1 - (localObstructionCount 5 b S : ℝ) / 25) *
      primesGeSevenEulerProd (1 + S.card - if 0 ∈ S then 1 else 0) := by
  rw [eulerProductConst_eq_truncatedEulerProduct_mul_tprod b 5 S, truncatedEulerProduct_five]
  congr 1
  let e : {p : Nat.Primes // (5 : ℝ) < ((p : ℕ) : ℝ)} ≃ {p : Nat.Primes // 7 ≤ (p : ℕ)} :=
    Equiv.subtypeEquivRight fun p ↦
      ⟨fun h5 ↦ by
        have hgt : 5 < (p : ℕ) := by exact_mod_cast h5
        have hne6 : (p : ℕ) ≠ 6 := fun h6 ↦ absurd (h6 ▸ p.prop) (by decide)
        omega,
       fun h7 ↦ by exact_mod_cast (by omega : 5 < (p : ℕ))⟩
  rw [primesGeSevenEulerProd_def, ← e.tprod_eq]
  refine tprod_congr fun p ↦ ?_
  have hp7 : 7 ≤ (p.1 : ℕ) := (e p).2
  have hnu := (localObstructionCount_of_not_dvd_of_le_sq p.1.prop
    (hb (p.1 : ℕ) p.1.prop hp7) (hb49.trans (by nlinarith)) hS).2
  change 1 - (localObstructionCount (p.1 : ℕ) b S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2 = _
  rw [hnu]; rfl

/-- Factorization of the base-$10$ Euler product `decimalEulerProductConst S` into the local
factors at $p \in \{2, 3, 5\}$ times the tail product `primesGeSevenEulerProd` over $p \ge 7$. -/
theorem decimalEulerProductConst_eq_mul_primesGeSevenEulerProd {S : Finset ℕ}
    (hS : S ⊆ decimalDigits) :
    decimalEulerProductConst S =
      (1 - (decimalObstructionCount 2 S : ℝ) / 4) *
      (1 - (decimalObstructionCount 3 S : ℝ) / 9) *
      (1 - (decimalObstructionCount 5 S : ℝ) / 25) *
      primesGeSevenEulerProd (1 + S.card - if 0 ∈ S then 1 else 0) :=
  eulerProductConst_eq_mul_primesGeSevenEulerProd_of_le_ten
    (fun p hp hp7 hdvd ↦ by
      have hle : p ≤ 10 := Nat.le_of_dvd (by omega) hdvd
      interval_cases p <;> revert hp hdvd <;> decide)
    (by decide) hS

private lemma eulerProductConst_seven_eq_mul_primesGeSevenEulerProd {S : Finset ℕ}
    (hS : S ⊆ baseDigits 7) :
    eulerProductConst 7 S =
      (1 - (localObstructionCount 2 7 S : ℝ) / 4) *
      (1 - (localObstructionCount 3 7 S : ℝ) / 9) *
      (1 - (localObstructionCount 5 7 S : ℝ) / 25) *
      (1 - (localObstructionCount 7 7 S : ℝ) / 49) *
      (49 / (49 - ((1 + S.card - if 0 ∈ S then 1 else 0 : ℕ) : ℝ))) *
      primesGeSevenEulerProd (1 + S.card - if 0 ∈ S then 1 else 0) := by
  let a : ℕ := 1 + S.card - if 0 ∈ S then 1 else 0
  have ha_le : a ≤ 8 := by
    have hcard : S.card ≤ 7 := (Finset.card_le_card hS).trans_eq (card_baseDigits 7)
    dsimp only [a]; omega
  rw [eulerProductConst_eq_truncatedEulerProduct_mul_tprod 7 7 S, truncatedEulerProduct_seven]
  let e : {p : Nat.Primes // (7 : ℝ) < ((p : ℕ) : ℝ)} ≃ {p : Nat.Primes // 7 < (p : ℕ)} :=
    Equiv.subtypeEquivRight fun _ ↦ by exact_mod_cast Iff.rfl
  have htail :
      (∏' p : {p : Nat.Primes // (7 : ℝ) < ((p : ℕ) : ℝ)},
        (1 - (localObstructionCount (p.1 : ℕ) 7 S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) =
      ∏' p : {p : Nat.Primes // 7 < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2) := by
    rw [← e.tprod_eq]
    refine tprod_congr fun p ↦ ?_
    have hp7 : 7 < (p.1 : ℕ) := (e p).2
    have hnu := (localObstructionCount_of_not_dvd_of_le_sq p.1.prop
      (fun hdvd ↦ (Nat.le_of_dvd (by decide) hdvd).not_gt hp7) (by nlinarith) hS).2
    change 1 - (localObstructionCount (p.1 : ℕ) 7 S : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2 = _
    rw [hnu]; rfl
  rw [htail]
  have hden_ne : (49 : ℝ) - (a : ℝ) ≠ 0 := by
    have har : (a : ℝ) ≤ 8 := by exact_mod_cast ha_le
    linarith
  have hgt7 :
      (∏' p : {p : Nat.Primes // 7 < (p : ℕ)}, (1 - (a : ℝ) / ((p.1 : ℕ) : ℝ) ^ 2)) =
        (49 / (49 - (a : ℝ))) * primesGeSevenEulerProd a := by
    rw [primesGeSevenEulerProd_eq_seven_mul_gt_seven a]; field_simp [hden_ne]
  rw [hgt7]; ring

/-! #### Bitmask Summation and Binary Divide-and-Conquer Weight Evaluation -/

private def maskToFinset (b m : ℕ) : Finset ℕ :=
  (Finset.range b).filter fun d ↦ m.testBit d

private lemma mem_maskToFinset {b m d : ℕ} :
    d ∈ maskToFinset b m ↔ d < b ∧ m.testBit d = true := by simp [maskToFinset]

private lemma maskToFinset_subset_baseDigits (b m : ℕ) : maskToFinset b m ⊆ baseDigits b :=
  Finset.filter_subset _ _

private lemma testBit_two_pow_add_of_lt {b m d : ℕ} (hm : m < 2 ^ b) :
    (2 ^ b + m).testBit d = if d = b then true else m.testBit d := by
  by_cases hdb : d = b
  · subst hdb
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.two_pow_pos d),
      Nat.div_eq_of_lt hm]
  · simp only [hdb, ↓reduceIte]
    rcases lt_or_gt_of_ne hdb with hlt | hgt
    · simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ b = 2 ^ d * 2 ^ (b - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have h2dvd : 2 ∣ 2 ^ (b - d) := dvd_pow_self 2 (by omega)
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos d), Nat.add_mod,
        Nat.dvd_iff_mod_eq_zero.mp h2dvd, zero_add, Nat.mod_mod]
    · have h1 : m < 2 ^ d := hm.trans (Nat.pow_lt_pow_right (by decide) hgt)
      have h2 : 2 ^ b + m < 2 ^ d := by
        have hstep : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ, mul_two] at hstep; omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private lemma sum_powerset_range_eq_sum_range (b : ℕ) (f : Finset ℕ → ℝ) :
    (∑ S ∈ (Finset.range b).powerset, f S) =
      ∑ m ∈ Finset.range (2 ^ b), f (maskToFinset b m) := by
  induction b generalizing f with
  | zero => simp [maskToFinset]
  | succ b ih =>
    rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self,
      pow_succ, mul_two, Finset.sum_range_add, ih f, ih (fun S ↦ f (insert b S))]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; congr 1; ext d; simp only [mem_maskToFinset]
      refine ⟨fun ⟨hd, h⟩ ↦ ⟨Nat.lt_succ_of_lt hd, h⟩, fun ⟨hd, h⟩ ↦ ⟨?_, h⟩⟩
      by_contra hge; have hdb : d = b := by omega
      subst hdb; exact Bool.false_ne_true (Nat.testBit_lt_two_pow hm ▸ h)
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; congr 1; ext d
      simp only [Finset.mem_insert, mem_maskToFinset, testBit_two_pow_add_of_lt hm]
      by_cases hdb : d = b
      · subst hdb; simp
      · simp only [hdb, false_or, ↓reduceIte]; exact and_congr_left fun _ ↦ by omega

private def sumPow2 (g : ℕ → ℤ) (start : ℕ) : ℕ → ℤ
  | 0 => g start
  | k + 1 => sumPow2 g start k + sumPow2 g (start + 2 ^ k) k

private lemma sum_Ico_eq_sumPow2 (g : ℕ → ℤ) (k : ℕ) :
    ∀ start : ℕ, (∑ m ∈ Finset.Ico start (start + 2 ^ k), (g m : ℝ)) =
      (sumPow2 g start k : ℝ) := by
  induction k with
  | zero => intro start; simp [sumPow2]
  | succ k ih =>
    intro start
    have hsplit : start + 2 ^ (k + 1) = (start + 2 ^ k) + 2 ^ k := by ring
    rw [hsplit, ← Finset.sum_Ico_consecutive (f := fun m ↦ (g m : ℝ))
      (n := start + 2 ^ k) (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      ih start, ih (start + 2 ^ k), sumPow2, Int.cast_add]

private def bitCount (b m : ℕ) : ℕ :=
  match b with
  | 0 => 0
  | k + 1 => bitCount k m + if m.testBit k then 1 else 0

private lemma card_maskToFinset (b m : ℕ) : (maskToFinset b m).card = bitCount b m := by
  induction b with
  | zero => simp [maskToFinset, bitCount]
  | succ k ih =>
    rw [maskToFinset, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hbit
    · rw [Finset.card_insert_of_notMem (by simp), ← maskToFinset, ih, bitCount]; simp [hbit]
    · rw [← maskToFinset, ih, bitCount]; simp [hbit]

private def aMask (b m : ℕ) : ℕ :=
  1 + bitCount b m - if m.testBit 0 then 1 else 0

private lemma card_erase_zero_maskToFinset (b m : ℕ) (hb : 1 ≤ b) :
    1 + (maskToFinset b m).card - (if 0 ∈ maskToFinset b m then 1 else 0) = aMask b m := by
  rw [card_maskToFinset, aMask]
  simp only [mem_maskToFinset, (by omega : 0 < b), true_and]

private lemma aMask_mem_Icc {b m : ℕ} (hb : 1 ≤ b) : aMask b m ∈ Finset.Icc 1 b := by
  have hle : bitCount b m ≤ b := by
    rw [← card_maskToFinset]
    exact (Finset.card_le_card (maskToFinset_subset_baseDigits b m)).trans_eq (card_baseDigits b)
  rw [Finset.mem_Icc, aMask]
  split_ifs with ht
  · have h1 : 1 ≤ bitCount b m := by
      rw [← card_maskToFinset]
      exact Finset.one_le_card.mpr ⟨0, mem_maskToFinset.mpr ⟨by omega, ht⟩⟩
    omega
  · have hlt : bitCount b m < b := by
      rw [← card_maskToFinset]
      have hss : maskToFinset b m ⊂ baseDigits b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨maskToFinset_subset_baseDigits b m, fun heq ↦
          ht (mem_maskToFinset.mp (heq ▸ mem_baseDigits.mpr (by omega))).2⟩
      exact (Finset.card_lt_card hss).trans_eq (card_baseDigits b)
    omega

private def wSum (b : ℕ) (w : ℕ → ℤ) (a : ℕ) : ℤ :=
  sumPow2 (fun m ↦ if aMask b m = a then w m else 0) 0 b

private lemma deadEndDensity_eq_sum_wSum (b : ℕ) (hb : 1 ≤ b) (w : ℕ → ℤ) (f : ℕ → ℝ)
    (hterm : ∀ m ∈ Finset.range (2 ^ b),
      (-1 : ℝ) ^ (maskToFinset b m).card * eulerProductConst b (maskToFinset b m) =
        (w m : ℝ) * f (aMask b m)) :
    deadEndDensity b = ∑ a ∈ Finset.Icc 1 b, (wSum b w a : ℝ) * f a := by
  rw [deadEndDensity_def, baseDigits_def, sum_powerset_range_eq_sum_range b,
    Finset.sum_congr rfl hterm,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 b) (g := aMask b)
      fun _ _ ↦ aMask_mem_Icc hb]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 :
      (∑ m ∈ (Finset.range (2 ^ b)).filter (fun m ↦ aMask b m = a), (w m : ℝ) * f (aMask b m)) =
        (∑ m ∈ (Finset.range (2 ^ b)).filter (fun m ↦ aMask b m = a), (w m : ℝ)) * f a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  rw [h1]; congr 1
  have hico := sum_Ico_eq_sumPow2 (fun m ↦ if aMask b m = a then w m else 0) b 0
  rw [zero_add, Nat.Ico_zero_eq_range] at hico
  rw [wSum, ← hico, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma card_erase_zero_top_maskToFinset (k m : ℕ) (hk : 1 ≤ k) :
    ((1 + (((maskToFinset (k + 1) m).erase 0).erase k).card : ℕ) : ℝ) =
      1 + ((bitCount k m : ℝ) - if m.testBit 0 then 1 else 0) := by
  have herase : ((maskToFinset (k + 1) m).erase 0).erase k = (maskToFinset k m).erase 0 := by
    ext d; simp only [Finset.mem_erase, mem_maskToFinset]
    exact ⟨fun ⟨hdk, hd0, hdlt, hbit⟩ ↦ ⟨hd0, by omega, hbit⟩,
      fun ⟨hd0, hdlt, hbit⟩ ↦ ⟨by omega, hd0, by omega, hbit⟩⟩
  rw [herase, Finset.card_erase_eq_ite, card_maskToFinset]
  by_cases h0 : m.testBit 0 = true
  · have hmem : 0 ∈ maskToFinset k m := mem_maskToFinset.mpr ⟨by omega, h0⟩
    have h1 : 1 ≤ bitCount k m := by
      rw [← card_maskToFinset]; exact Finset.one_le_card.mpr ⟨0, hmem⟩
    simp only [hmem, h0, ↓reduceIte]
    have hcast : ((bitCount k m - 1 : ℕ) : ℝ) = (bitCount k m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) h1
    push_cast [hcast]; ring
  · have hmem : 0 ∉ maskToFinset k m := fun hm ↦ h0 (mem_maskToFinset.mp hm).2
    simp only [hmem, h0, ↓reduceIte]; push_cast; ring

private lemma localObstructionCount_mask_eq_aMask {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hb : b ≤ p ^ 2) (hb1 : 1 ≤ b) (m : ℕ) :
    localObstructionCount p b (maskToFinset b m) = aMask b m := by
  rw [(localObstructionCount_of_not_dvd_of_le_sq hp hpb hb (maskToFinset_subset_baseDigits b m)).2,
    card_erase_zero_maskToFinset b m hb1]

private def w10Mask (m : ℕ) : ℤ :=
  let nu2 : ℤ :=
    (if m.testBit 0 || m.testBit 4 || m.testBit 8 then 2 else 1) +
    (if m.testBit 2 || m.testBit 6 then 2 else 0)
  let nu3 : ℤ := 1 + ((bitCount 9 m : ℤ) - if m.testBit 0 then 1 else 0)
  let nu5 : ℤ := (if m.testBit 0 then 5 else 1) + (if m.testBit 5 then 5 else 0)
  (-1 : ℤ) ^ bitCount 10 m * ((4 - nu2) * (9 - nu3) * (25 - nu5))

/-- Exact reduction of the base-$10$ dead-end density constant $c_{\mathrm{dead}}$ from its
$1024$-subset Euler-product sum to an $8$-term rational linear combination of the tail Euler
products $\prod_{p \ge 7} (1 - a / p^2)$ for $1 \le a \le 8$ (the weights at $a = 9, 10$ vanish
identically). -/
theorem decimalDeadEndDensity_eq_linear_comb :
    decimalDeadEndDensity =
      (256 / 900 : ℝ) * primesGeSevenEulerProd 1 -
      (1565 / 900 : ℝ) * primesGeSevenEulerProd 2 +
      (4039 / 900 : ℝ) * primesGeSevenEulerProd 3 -
      (5680 / 900 : ℝ) * primesGeSevenEulerProd 4 +
      (4670 / 900 : ℝ) * primesGeSevenEulerProd 5 -
      (2221 / 900 : ℝ) * primesGeSevenEulerProd 6 +
      (555 / 900 : ℝ) * primesGeSevenEulerProd 7 -
      (54 / 900 : ℝ) * primesGeSevenEulerProd 8 := by
  change deadEndDensity 10 = _
  rw [deadEndDensity_eq_sum_wSum 10 (by decide) w10Mask
    (fun a ↦ primesGeSevenEulerProd a / 900)]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :
        wSum 10 w10Mask 1 = 256 ∧ wSum 10 w10Mask 2 = -1565 ∧ wSum 10 w10Mask 3 = 4039 ∧
        wSum 10 w10Mask 4 = -5680 ∧ wSum 10 w10Mask 5 = 4670 ∧ wSum 10 w10Mask 6 = -2221 ∧
        wSum 10 w10Mask 7 = 555 ∧ wSum 10 w10Mask 8 = -54 ∧ wSum 10 w10Mask 9 = 0 ∧
        wSum 10 w10Mask 10 = 0 := by decide
    rw [show Finset.Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) by decide]
    norm_num [sum_insert, sum_singleton, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; ring
  · intro m _
    have hS : maskToFinset 10 m ⊆ decimalDigits := maskToFinset_subset_baseDigits 10 m
    change (-1 : ℝ) ^ (maskToFinset 10 m).card * decimalEulerProductConst (maskToFinset 10 m) = _
    rw [decimalEulerProductConst_eq_mul_primesGeSevenEulerProd hS,
      card_erase_zero_maskToFinset 10 m (by decide), card_maskToFinset]
    have hnu2 : decimalObstructionCount 2 (maskToFinset 10 m) =
        (if m.testBit 0 || m.testBit 4 || m.testBit 8 then 2 else 1) +
        (if m.testBit 2 || m.testBit 6 then 2 else 0) := by
      rw [decimalObstructionCount_two_eq]
      have h048 : (∃ d ∈ maskToFinset 10 m, d % 4 = 0) ↔
          (m.testBit 0 || m.testBit 4 || m.testBit 8) = true := by
        simp only [mem_maskToFinset, Bool.or_eq_true]
        exact ⟨fun ⟨d, ⟨hdlt, hbit⟩, hmod⟩ ↦ by interval_cases d <;> simp_all,
          fun h ↦ by rcases h with (h | h) | h
                     · exact ⟨0, ⟨by decide, h⟩, by decide⟩
                     · exact ⟨4, ⟨by decide, h⟩, by decide⟩
                     · exact ⟨8, ⟨by decide, h⟩, by decide⟩⟩
      have h26 : (∃ d ∈ maskToFinset 10 m, d % 4 = 2) ↔ (m.testBit 2 || m.testBit 6) = true := by
        simp only [mem_maskToFinset, Bool.or_eq_true]
        exact ⟨fun ⟨d, ⟨hdlt, hbit⟩, hmod⟩ ↦ by interval_cases d <;> simp_all,
          fun h ↦ h.elim (fun h ↦ ⟨2, ⟨by decide, h⟩, by decide⟩)
            (fun h ↦ ⟨6, ⟨by decide, h⟩, by decide⟩)⟩
      simp only [h048, h26]
    have hnu3 : (decimalObstructionCount 3 (maskToFinset 10 m) : ℝ) =
        1 + ((bitCount 9 m : ℝ) - if m.testBit 0 then 1 else 0) := by
      rw [decimalObstructionCount_three_eq hS]
      exact card_erase_zero_top_maskToFinset 9 m (by decide)
    have hnu5 : decimalObstructionCount 5 (maskToFinset 10 m) =
        (if m.testBit 0 then 5 else 1) + (if m.testBit 5 then 5 else 0) := by
      rw [decimalObstructionCount_five_eq hS]
      simp only [mem_maskToFinset, (by decide : 0 < 10), (by decide : 5 < 10), true_and]
    rw [hnu2, hnu3, hnu5]; dsimp only [w10Mask]; push_cast; ring

/-- The $1024$ base-$10$ Euler products collapse to a rational linear combination of only $8$
(hence at most $10$ and at most $22$) tail products over primes $p \ge 7$. -/
theorem decimalDeadEndDensity_eq_sum_fin_eight :
    ∃ w : Fin 8 → ℚ,
      decimalDeadEndDensity =
        ∑ i : Fin 8, (w i : ℝ) * primesGeSevenEulerProd (i.val + 1) := by
  refine ⟨![256 / 900, -1565 / 900, 4039 / 900, -5680 / 900,
            4670 / 900, -2221 / 900, 555 / 900, -54 / 900], ?_⟩
  rw [decimalDeadEndDensity_eq_linear_comb, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private def w2Mask (m : ℕ) : ℤ :=
  let a : ℤ := aMask 2 m
  (-1 : ℤ) ^ bitCount 2 m * ((4 - (if m.testBit 0 then 2 else 1 : ℤ)) * (9 - a) * (25 - a))

/-- Exact rational linear combination expressing `deadEndDensity 2` in terms of
`primesGeSevenEulerProd 1` and `primesGeSevenEulerProd 2`. -/
theorem deadEndDensity_two_eq_linear_comb :
    deadEndDensity 2 =
      (16 / 75 : ℝ) * primesGeSevenEulerProd 1 - (161 / 900 : ℝ) * primesGeSevenEulerProd 2 := by
  rw [deadEndDensity_eq_sum_wSum 2 (by decide) w2Mask (fun a ↦ primesGeSevenEulerProd a / 900)]
  · obtain ⟨h1, h2⟩ : wSum 2 w2Mask 1 = 192 ∧ wSum 2 w2Mask 2 = -161 := by decide
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide), h1, h2]
    push_cast; ring
  · intro m _
    have hS := maskToFinset_subset_baseDigits 2 m
    rw [eulerProductConst_eq_mul_primesGeSevenEulerProd_of_le_ten
      (fun _ _ hp7 hdvd ↦ (Nat.le_of_dvd (by decide) hdvd).not_gt (by omega)) (by decide) hS,
      card_erase_zero_maskToFinset 2 m (by decide), card_maskToFinset,
      localObstructionCount_prime_self Nat.prime_two hS,
      localObstructionCount_mask_eq_aMask Nat.prime_three (by decide) (by decide) (by decide),
      localObstructionCount_mask_eq_aMask Nat.prime_five (by decide) (by decide) (by decide)]
    simp only [mem_maskToFinset, (by decide : 0 < 2), true_and]
    dsimp only [w2Mask]; push_cast; ring

private def w3Mask (m : ℕ) : ℤ :=
  let a : ℤ := aMask 3 m
  (-1 : ℤ) ^ bitCount 3 m * ((4 - a) * (9 - (if m.testBit 0 then 3 else 1 : ℤ)) * (25 - a))

/-- Exact rational linear combination expressing `deadEndDensity 3` in terms of
`primesGeSevenEulerProd a` for $a \in \{1, 2, 3\}$. -/
theorem deadEndDensity_three_eq_linear_comb :
    deadEndDensity 3 =
      (4 / 25 : ℝ) * primesGeSevenEulerProd 1 - (46 / 225 : ℝ) * primesGeSevenEulerProd 2 +
      (11 / 225 : ℝ) * primesGeSevenEulerProd 3 := by
  rw [deadEndDensity_eq_sum_wSum 3 (by decide) w3Mask (fun a ↦ primesGeSevenEulerProd a / 900)]
  · obtain ⟨h1, h2, h3⟩ :
        wSum 3 w3Mask 1 = 144 ∧ wSum 3 w3Mask 2 = -184 ∧ wSum 3 w3Mask 3 = 44 := by decide
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    norm_num [sum_insert, sum_singleton, h1, h2, h3]; ring
  · intro m _
    have hS := maskToFinset_subset_baseDigits 3 m
    rw [eulerProductConst_eq_mul_primesGeSevenEulerProd_of_le_ten
      (fun _ _ hp7 hdvd ↦ (Nat.le_of_dvd (by decide) hdvd).not_gt (by omega)) (by decide) hS,
      card_erase_zero_maskToFinset 3 m (by decide), card_maskToFinset,
      localObstructionCount_mask_eq_aMask Nat.prime_two (by decide) (by decide) (by decide),
      localObstructionCount_prime_self Nat.prime_three hS,
      localObstructionCount_mask_eq_aMask Nat.prime_five (by decide) (by decide) (by decide)]
    simp only [mem_maskToFinset, (by decide : 0 < 3), true_and]
    dsimp only [w3Mask]; push_cast; ring

private def w5Mask (m : ℕ) : ℤ :=
  let a : ℤ := aMask 5 m
  let nu2 : ℤ := 1 + ((bitCount 4 m : ℤ) - if m.testBit 0 then 1 else 0)
  (-1 : ℤ) ^ bitCount 5 m * ((4 - nu2) * (9 - a) * (25 - (if m.testBit 0 then 5 else 1 : ℤ)))

/-- Exact rational linear combination expressing `deadEndDensity 5` in terms of
`primesGeSevenEulerProd a` for $a \in \{1, 2, 3, 4\}$. -/
theorem deadEndDensity_five_eq_linear_comb :
    deadEndDensity 5 =
      (8 / 75 : ℝ) * primesGeSevenEulerProd 1 - (7 / 25 : ℝ) * primesGeSevenEulerProd 2 +
      (6 / 25 : ℝ) * primesGeSevenEulerProd 3 - (1 / 15 : ℝ) * primesGeSevenEulerProd 4 := by
  rw [deadEndDensity_eq_sum_wSum 5 (by decide) w5Mask (fun a ↦ primesGeSevenEulerProd a / 900)]
  · obtain ⟨h1, h2, h3, h4, h5⟩ :
        wSum 5 w5Mask 1 = 96 ∧ wSum 5 w5Mask 2 = -252 ∧ wSum 5 w5Mask 3 = 216 ∧
        wSum 5 w5Mask 4 = -60 ∧ wSum 5 w5Mask 5 = 0 := by decide
    rw [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    norm_num [sum_insert, sum_singleton, h1, h2, h3, h4, h5]; ring
  · intro m _
    have hS := maskToFinset_subset_baseDigits 5 m
    rw [eulerProductConst_eq_mul_primesGeSevenEulerProd_of_le_ten
      (fun _ _ hp7 hdvd ↦ (Nat.le_of_dvd (by decide) hdvd).not_gt (by omega)) (by decide) hS,
      card_erase_zero_maskToFinset 5 m (by decide), card_maskToFinset,
      localObstructionCount_mask_eq_aMask Nat.prime_three (by decide) (by decide) (by decide),
      localObstructionCount_prime_self Nat.prime_five hS]
    have h25 : localObstructionCount 2 5 (maskToFinset 5 m) =
        1 + (((maskToFinset 5 m).erase 0).erase 4).card :=
      localObstructionCount_of_sq_add_one (p := 2) (by decide) hS
    have hnu2 : (localObstructionCount 2 5 (maskToFinset 5 m) : ℝ) =
        1 + ((bitCount 4 m : ℝ) - if m.testBit 0 then 1 else 0) := by
      rw [h25]; exact card_erase_zero_top_maskToFinset 4 m (by decide)
    rw [hnu2]; simp only [mem_maskToFinset, (by decide : 0 < 5), true_and]
    dsimp only [w5Mask]; push_cast; ring

private def w7Mask (m : ℕ) : ℤ :=
  let a : ℤ := aMask 7 m
  let nu2 : ℤ :=
    1 + (if m.testBit 1 || m.testBit 5 then 1 else 0) +
      (if m.testBit 2 || m.testBit 6 then 1 else 0) +
      (if m.testBit 3 then 1 else 0)
  (-1 : ℤ) ^ bitCount 7 m *
    ((4 - nu2) * (9 - a) * (25 - a) * (49 - (if m.testBit 0 then 7 else 1 : ℤ)))

/-- Exact rational linear combination expressing `deadEndDensity 7` in terms of
`primesGeSevenEulerProd a` for $a \in \{1, \dots, 6\}$. -/
theorem deadEndDensity_seven_eq_linear_comb :
    deadEndDensity 7 =
      (2 / 25 : ℝ) * primesGeSevenEulerProd 1 - (2093 / 7050 : ℝ) * primesGeSevenEulerProd 2 +
      (242 / 575 : ℝ) * primesGeSevenEulerProd 3 - (7 / 25 : ℝ) * primesGeSevenEulerProd 4 +
      (14 / 165 : ℝ) * primesGeSevenEulerProd 5 - (19 / 2150 : ℝ) * primesGeSevenEulerProd 6 := by
  rw [deadEndDensity_eq_sum_wSum 7 (by decide) w7Mask
    (fun a ↦ primesGeSevenEulerProd a / 900 / (49 - (a : ℝ)))]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :
        wSum 7 w7Mask 1 = 3456 ∧ wSum 7 w7Mask 2 = -12558 ∧ wSum 7 w7Mask 3 = 17424 ∧
        wSum 7 w7Mask 4 = -11340 ∧ wSum 7 w7Mask 5 = 3360 ∧ wSum 7 w7Mask 6 = -342 ∧
        wSum 7 w7Mask 7 = 0 := by decide
    rw [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
    norm_num [sum_insert, sum_singleton, h1, h2, h3, h4, h5, h6, h7]; ring
  · intro m _
    have hS := maskToFinset_subset_baseDigits 7 m
    rw [eulerProductConst_seven_eq_mul_primesGeSevenEulerProd hS,
      card_erase_zero_maskToFinset 7 m (by decide), card_maskToFinset,
      localObstructionCount_two_seven hS,
      localObstructionCount_mask_eq_aMask Nat.prime_three (by decide) (by decide) (by decide),
      localObstructionCount_mask_eq_aMask Nat.prime_five (by decide) (by decide) (by decide),
      localObstructionCount_prime_self Nat.prime_seven hS]
    dsimp only [w7Mask]
    simp only [mem_maskToFinset, (by decide : 0 < 7), (by decide : 1 < 7), (by decide : 2 < 7),
      (by decide : 3 < 7), (by decide : 5 < 7), (by decide : 6 < 7), true_and, Bool.or_eq_true]
    push_cast; ring

end WeightDecompositions

/-! ### Perturbation Theory and High-Precision Enclosures for `primesGeSevenEulerProd a` -/

section PerturbationEnclosures

private noncomputable def s1Mid : ℝ := (235654936475 : ℝ) / 10 ^ 14
private noncomputable def s2Mid : ℝ := (146400096 : ℝ) / 10 ^ 15
private noncomputable def s3Mid : ℝ := (15231733 : ℝ) / 10 ^ 18

private noncomputable def L0Val (a : ℕ) : ℝ :=
  (a : ℝ) * s1Mid + ((a : ℝ) ^ 2 / 2) * s2Mid + ((a : ℝ) ^ 3 / 3) * s3Mid

private noncomputable def R5Val (a : ℕ) : ℝ :=
  ∑' i : ℕ, ((a : ℝ) ^ (i + 5) / ((i : ℝ) + 5)) * primeEvenPowTail73 (i + 5)

private noncomputable def deltaVal (a : ℕ) : ℝ :=
  (a : ℝ) * (primeEvenPowTail73 1 - s1Mid) + ((a : ℝ) ^ 2 / 2) * (primeEvenPowTail73 2 - s2Mid) +
  ((a : ℝ) ^ 3 / 3) * (primeEvenPowTail73 3 - s3Mid) + ((a : ℝ) ^ 4 / 4) * primeEvenPowTail73 4 +
  R5Val a

private noncomputable def P73Val (a : ℕ) : ℝ :=
  ∏ p ∈ primes7To73, (1 - (a : ℝ) / (p : ℝ) ^ 2)

private noncomputable def E0Val (a : ℕ) : ℝ := P73Val a * Real.exp (-L0Val a)

private lemma abs_add5_le (x1 x2 x3 x4 x5 : ℝ) :
    |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
  linarith [abs_add_le (x1 + x2 + x3 + x4) x5, abs_add_le (x1 + x2 + x3) x4,
    abs_add_le (x1 + x2) x3, abs_add_le x1 x2]

private lemma abs_alt8_le (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) :
    |x1 - x2 + x3 - x4 + x5 - x6 + x7 - x8| ≤
      |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| := by
  linarith [abs_sub (x1 - x2 + x3 - x4 + x5 - x6 + x7) x8,
    abs_add_le (x1 - x2 + x3 - x4 + x5 - x6) x7, abs_sub (x1 - x2 + x3 - x4 + x5) x6,
    abs_add_le (x1 - x2 + x3 - x4) x5, abs_sub (x1 - x2 + x3) x4,
    abs_add_le (x1 - x2) x3, abs_sub x1 x2]

private lemma prime_ge_79_of_gt_73 {p : ℕ} (hp : p.Prime) (h73 : 73 < p) : 79 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> exact absurd hp (by decide)

private lemma primeEvenPowTail73_shift_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    primeEvenPowTail73 (k + m) ≤ (1 / (79 : ℝ) ^ 2) ^ m * primeEvenPowTail73 k := by
  rw [primeEvenPowTail73_def, primeEvenPowTail73_def, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_primeEvenPowTail73 (by omega))
    ((summable_primeEvenPowTail73 hk).mul_left _)
  by_cases hp : 73 < (p : ℕ)
  · simp only [hp, ↓reduceIte]
    have hp79 : (79 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast prime_ge_79_of_gt_73 p.prop hp
    have hpow : (1 / ((p : ℕ) : ℝ) ^ 2) ^ m ≤ (1 / (79 : ℝ) ^ 2) ^ m :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (by nlinarith)) m
    have heq : 1 / ((p : ℕ) : ℝ) ^ (2 * (k + m)) =
        (1 / ((p : ℕ) : ℝ) ^ 2) ^ m * (1 / ((p : ℕ) : ℝ) ^ (2 * k)) := by
      rw [mul_add, pow_add, one_div_pow, ← pow_mul]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
  · simp [hp]

private lemma abs_s1_sub_s1Mid : |primeEvenPowTail73 1 - s1Mid| ≤ (1 : ℝ) / 10 ^ 14 := by
  obtain ⟨hlo, hhi⟩ := primeEvenPowTail73_one_bounds; rw [abs_le, s1Mid]; constructor <;> linarith

private lemma abs_s2_sub_s2Mid : |primeEvenPowTail73 2 - s2Mid| ≤ (4 : ℝ) / 10 ^ 15 := by
  obtain ⟨hlo, hhi⟩ := primeEvenPowTail73_two_bounds; rw [abs_le, s2Mid]; constructor <;> linarith

private lemma abs_s3_sub_s3Mid : |primeEvenPowTail73 3 - s3Mid| ≤ (6 : ℝ) / 10 ^ 18 := by
  obtain ⟨hlo, hhi⟩ := primeEvenPowTail73_three_tight_bounds
  rw [abs_le, s3Mid]; constructor <;> linarith

private lemma primeEvenPowTail73_four_le : primeEvenPowTail73 4 ≤ (2441 : ℝ) / 10 ^ 18 := by
  have h4 := primeEvenPowTail73_shift_le (k := 3) (by decide) 1
  obtain ⟨_, h3hi⟩ := primeEvenPowTail73_three_tight_bounds
  exact h4.trans ((mul_le_mul_of_nonneg_left h3hi.le (by positivity)).trans (by norm_num))

private lemma R5Val_bounds {a : ℕ} (ha : a ≤ 8) :
    0 ≤ R5Val a ∧
      R5Val a ≤
        ((a : ℝ) ^ 5 / 5) * (((15231739 : ℝ) / 10 ^ 18) / (79 : ℝ) ^ 4) /
          (1 - (a : ℝ) / (79 : ℝ) ^ 2) := by
  have har : (a : ℝ) ≤ 8 := by exact_mod_cast ha
  have hsum_R5 : Summable fun i : ℕ ↦
      ((a : ℝ) ^ (i + 5) / ((i : ℝ) + 5)) * primeEvenPowTail73 (i + 5) :=
    ((summable_nat_add_iff 4).mpr
      (primesGt73EulerProd_eq_exp_neg_tsum_and_summable ha).2).congr fun i ↦ by
      rw [show i + 4 + 1 = i + 5 by omega,
        show ((i + 4 : ℕ) : ℝ) + 1 = (i : ℝ) + 5 by push_cast; ring]
  refine ⟨tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (primeEvenPowTail73_nonneg _), ?_⟩
  obtain ⟨_, h3hi⟩ := primeEvenPowTail73_three_tight_bounds
  let C : ℝ := ((a : ℝ) ^ 5 / 5) * (((15231739 : ℝ) / 10 ^ 18) / (79 : ℝ) ^ 4)
  let r : ℝ := (a : ℝ) / (79 : ℝ) ^ 2
  have hgeom : HasSum (fun i : ℕ ↦ C * r ^ i) (C / (1 - r)) := by
    rw [div_eq_mul_inv C]
    exact (hasSum_geometric_of_lt_one (by positivity)
      (by dsimp only [r]; rw [div_lt_one (by positivity)]; linarith)).mul_left C
  rw [R5Val, ← hgeom.tsum_eq]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) hsum_R5 hgeom.summable
  have hS := primeEvenPowTail73_shift_le (k := 3) (by decide) (i + 2)
  rw [show 3 + (i + 2) = i + 5 by omega] at hS
  have hS' : primeEvenPowTail73 (i + 5) ≤
      (((15231739 : ℝ) / 10 ^ 18) / (79 : ℝ) ^ 4) * (1 / (79 : ℝ) ^ 2) ^ i := by
    refine hS.trans ((mul_le_mul_of_nonneg_left h3hi.le (by positivity)).trans_eq ?_)
    rw [pow_add]; ring
  have hdiv : (a : ℝ) ^ (i + 5) / ((i : ℝ) + 5) ≤ (a : ℝ) ^ (i + 5) / 5 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) i])
  calc ((a : ℝ) ^ (i + 5) / ((i : ℝ) + 5)) * primeEvenPowTail73 (i + 5)
      ≤ ((a : ℝ) ^ (i + 5) / 5) *
          ((((15231739 : ℝ) / 10 ^ 18) / (79 : ℝ) ^ 4) * (1 / (79 : ℝ) ^ 2) ^ i) :=
        mul_le_mul hdiv hS' (primeEvenPowTail73_nonneg _) (by positivity)
    _ = C * r ^ i := by dsimp only [C, r]; rw [pow_add, div_pow, div_pow, one_pow]; ring

private lemma primesGeSevenEulerProd_eq_E0_mul_exp_neg_delta {a : ℕ} (ha : a ≤ 8) :
    primesGeSevenEulerProd a = E0Val a * Real.exp (-deltaVal a) := by
  obtain ⟨hexp, hsum⟩ := primesGt73EulerProd_eq_exp_neg_tsum_and_summable ha
  have hsplit :
      (∑' k : ℕ, ((a : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * primeEvenPowTail73 (k + 1)) =
        L0Val a + deltaVal a := by
    rw [← Summable.sum_add_tsum_nat_add 4 hsum, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_one]
    have htail :
        (∑' i : ℕ, ((a : ℝ) ^ (i + 4 + 1) / (((i + 4 : ℕ) : ℝ) + 1)) *
          primeEvenPowTail73 (i + 4 + 1)) = R5Val a :=
      tsum_congr fun i ↦ by
        rw [show i + 4 + 1 = i + 5 by omega,
          show ((i + 4 : ℕ) : ℝ) + 1 = (i : ℝ) + 5 by push_cast; ring]
    rw [htail, L0Val, deltaVal]; push_cast; ring
  rw [primesGeSevenEulerProd_eq_prod_mul_primesGt73EulerProd, hexp, hsplit, neg_add, Real.exp_add]
  dsimp only [E0Val, P73Val]; ring

private lemma E0Val_nonneg_le_one {a : ℕ} (ha : a ≤ 8) : 0 ≤ E0Val a ∧ E0Val a ≤ 1 := by
  have har : (a : ℝ) ≤ 8 := by exact_mod_cast ha
  have hfac0 : ∀ p ∈ primes7To73, 0 ≤ 1 - (a : ℝ) / (p : ℝ) ^ 2 := fun p hp ↦ by
    rw [primes7To73_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    have hdiv : (a : ℝ) / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
    linarith
  have hP0 : 0 ≤ P73Val a := Finset.prod_nonneg hfac0
  have hP1 : P73Val a ≤ 1 := Finset.prod_le_one₀ hfac0 fun p _ ↦ by
    have : 0 ≤ (a : ℝ) / (p : ℝ) ^ 2 := by positivity
    linarith
  have hL0 : 0 ≤ L0Val a := by dsimp only [L0Val, s1Mid, s2Mid, s3Mid]; positivity
  have hexp0 : 0 ≤ Real.exp (-L0Val a) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-L0Val a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨mul_nonneg hP0 hexp0, (mul_le_mul hP1 hexp1 hexp0 zero_le_one).trans_eq (one_mul 1)⟩

private noncomputable def linDelta (a : ℕ) : ℝ :=
  (a : ℝ) * (primeEvenPowTail73 1 - s1Mid) + ((a : ℝ) ^ 2 / 2) * (primeEvenPowTail73 2 - s2Mid) +
  ((a : ℝ) ^ 3 / 3) * (primeEvenPowTail73 3 - s3Mid) + ((a : ℝ) ^ 4 / 4) * primeEvenPowTail73 4

private noncomputable def pertErr (a : ℕ) (q : ℝ) : ℝ :=
  (E0Val a - q) * (1 - deltaVal a) - q * R5Val a +
    E0Val a * (Real.exp (-deltaVal a) - (1 - deltaVal a))

private lemma primesGeSevenEulerProd_pert_eq {a : ℕ} (ha : a ≤ 8) (q : ℝ) :
    primesGeSevenEulerProd a = q - q * linDelta a + pertErr a q := by
  rw [primesGeSevenEulerProd_eq_E0_mul_exp_neg_delta ha]; dsimp only [pertErr, deltaVal, linDelta]
  ring

private lemma abs_pertErr_le {a : ℕ} (ha : a ≤ 8) {q Rhi Dhi Ehi : ℝ}
    (hq0 : 0 ≤ q) (hE0 : |E0Val a - q| ≤ (5 : ℝ) / 10 ^ 18)
    (hRhi : ((a : ℝ) ^ 5 / 5) * (((15231739 : ℝ) / 10 ^ 18) / (79 : ℝ) ^ 4) /
        (1 - (a : ℝ) / (79 : ℝ) ^ 2) ≤ Rhi)
    (hDhi : (a : ℝ) * ((1 : ℝ) / 10 ^ 14) + ((a : ℝ) ^ 2 / 2) * ((4 : ℝ) / 10 ^ 15) +
        ((a : ℝ) ^ 3 / 3) * ((6 : ℝ) / 10 ^ 18) + ((a : ℝ) ^ 4 / 4) * ((2441 : ℝ) / 10 ^ 18) +
        Rhi ≤ Dhi)
    (hDhi1 : Dhi ≤ 1) (hEhi : (10 : ℝ) / 10 ^ 18 + q * Rhi + Dhi ^ 2 ≤ Ehi) :
    |deltaVal a| ≤ Dhi ∧ |pertErr a q| ≤ Ehi := by
  obtain ⟨hR0, hRle⟩ := R5Val_bounds ha
  have hR : R5Val a ≤ Rhi := hRle.trans hRhi
  have hD : |deltaVal a| ≤ Dhi := by
    have htri := abs_add5_le
      ((a : ℝ) * (primeEvenPowTail73 1 - s1Mid))
      (((a : ℝ) ^ 2 / 2) * (primeEvenPowTail73 2 - s2Mid))
      (((a : ℝ) ^ 3 / 3) * (primeEvenPowTail73 3 - s3Mid))
      (((a : ℝ) ^ 4 / 4) * primeEvenPowTail73 4) (R5Val a)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 2 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 3 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 4 / 4),
      abs_of_nonneg (primeEvenPowTail73_nonneg 4), abs_of_nonneg hR0] at htri
    have hm1 := mul_le_mul_of_nonneg_left abs_s1_sub_s1Mid (by positivity : (0 : ℝ) ≤ a)
    have hm2 := mul_le_mul_of_nonneg_left abs_s2_sub_s2Mid
      (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 2 / 2)
    have hm3 := mul_le_mul_of_nonneg_left abs_s3_sub_s3Mid
      (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 3 / 3)
    have hm4 := mul_le_mul_of_nonneg_left primeEvenPowTail73_four_le
      (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 4 / 4)
    dsimp only [deltaVal]; linarith
  refine ⟨hD, ?_⟩
  obtain ⟨hE0_nn, hE0_le⟩ := E0Val_nonneg_le_one ha
  have h1d : |1 - deltaVal a| ≤ 2 := by
    have := abs_sub (1 : ℝ) (deltaVal a); rw [abs_one] at this; linarith
  have hexp_rem : |Real.exp (-deltaVal a) - (1 - deltaVal a)| ≤ Dhi ^ 2 := by
    rw [show Real.exp (-deltaVal a) - (1 - deltaVal a) =
        Real.exp (-deltaVal a) - 1 - (-deltaVal a) by ring]
    calc |Real.exp (-deltaVal a) - 1 - -deltaVal a|
        ≤ (-deltaVal a) ^ 2 :=
          Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg]; exact hD.trans hDhi1)
      _ = |deltaVal a| ^ 2 := by rw [neg_sq, sq_abs]
      _ ≤ Dhi ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
  have ht1 : |(E0Val a - q) * (1 - deltaVal a)| ≤ (10 : ℝ) / 10 ^ 18 := by
    rw [abs_mul]; exact (mul_le_mul hE0 h1d (abs_nonneg _) (by positivity)).trans (by norm_num)
  have ht2 : |q * R5Val a| ≤ q * Rhi := by
    rw [abs_of_nonneg (mul_nonneg hq0 hR0)]; exact mul_le_mul_of_nonneg_left hR hq0
  have ht3 : |E0Val a * (Real.exp (-deltaVal a) - (1 - deltaVal a))| ≤ Dhi ^ 2 := by
    rw [abs_mul, abs_of_nonneg hE0_nn]
    exact (mul_le_mul hE0_le hexp_rem (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  dsimp only [pertErr]
  linarith [abs_add_le ((E0Val a - q) * (1 - deltaVal a) - q * R5Val a)
    (E0Val a * (Real.exp (-deltaVal a) - (1 - deltaVal a))),
    abs_sub ((E0Val a - q) * (1 - deltaVal a)) (q * R5Val a)]

private lemma abs_primesGeSevenEulerProd_sub_le {a : ℕ} (ha : a ≤ 8) {q Dhi : ℝ}
    (hE0 : |E0Val a - q| ≤ (5 : ℝ) / 10 ^ 18) (hD : |deltaVal a| ≤ Dhi) (hD1 : Dhi ≤ 1) :
    |primesGeSevenEulerProd a - q| ≤ (5 : ℝ) / 10 ^ 18 + 2 * Dhi := by
  rw [primesGeSevenEulerProd_eq_E0_mul_exp_neg_delta ha]
  obtain ⟨hE0_nn, hE0_le⟩ := E0Val_nonneg_le_one ha
  have hexp : |Real.exp (-deltaVal a) - 1| ≤ 2 * Dhi := by
    have h2 := Real.abs_exp_sub_one_le (x := -deltaVal a) (by rw [abs_neg]; exact hD.trans hD1)
    rw [abs_neg] at h2; linarith
  rw [show E0Val a * Real.exp (-deltaVal a) - q =
      (E0Val a - q) + E0Val a * (Real.exp (-deltaVal a) - 1) by ring]
  have hmul : |E0Val a * (Real.exp (-deltaVal a) - 1)| ≤ 2 * Dhi := by
    rw [abs_mul, abs_of_nonneg hE0_nn]
    exact (mul_le_mul hE0_le hexp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith [abs_add_le (E0Val a - q) (E0Val a * (Real.exp (-deltaVal a) - 1))]

/-! #### Certified `10⁻¹⁸` Rational Approximations to `E0Val a` (`a = 1..8`) -/

private lemma exp_neg_enclosure8 {u lo hi : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlo : lo < 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 +
        u ^ 6 / 720 - u ^ 7 / 5040 - u ^ 8 * 9 / (40320 * 8))
    (hhi : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 +
        u ^ 6 / 720 - u ^ 7 / 5040 + u ^ 8 * 9 / (40320 * 8) < hi) :
    lo < Real.exp (-u) ∧ Real.exp (-u) < hi := by
  have hbd := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 8)
    (by decide)
  rw [abs_neg, abs_of_nonneg hu0] at hbd
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at hbd
  norm_num at hbd; rw [abs_sub_le_iff] at hbd
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_enclosure3 {r lo hi : ℝ} (hr : |r| ≤ 1)
    (hlo : lo < 1 - r + r ^ 2 / 2 - |r| ^ 3 * 4 / (6 * 3))
    (hhi : 1 - r + r ^ 2 / 2 + |r| ^ 3 * 4 / (6 * 3) < hi) :
    lo < Real.exp (-r) ∧ Real.exp (-r) < hi := by
  have hbd := Real.exp_bound (x := -r) (by rw [abs_neg]; exact hr) (n := 3) (by decide)
  rw [abs_neg] at hbd
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at hbd
  norm_num at hbd; rw [abs_sub_le_iff] at hbd
  exact ⟨by linarith, by linarith⟩

private lemma prod_step_enclosure {x x_lo x_hi f c_lo c_hi : ℝ}
    (hx_lo : x_lo < x) (hx_hi : x < x_hi) (hf : 0 < f)
    (hc_lo : c_lo < x_lo * f) (hc_hi : x_hi * f < c_hi) :
    c_lo < x * f ∧ x * f < c_hi :=
  ⟨hc_lo.trans (mul_lt_mul_of_pos_right hx_lo hf), (mul_lt_mul_of_pos_right hx_hi hf).trans hc_hi⟩

private noncomputable def P73c1 (a : ℕ) : ℝ :=
  (1 - (a : ℝ) / 7 ^ 2) * (1 - (a : ℝ) / 11 ^ 2) * (1 - (a : ℝ) / 13 ^ 2) *
  (1 - (a : ℝ) / 17 ^ 2) * (1 - (a : ℝ) / 19 ^ 2)
private noncomputable def P73c2 (a : ℕ) : ℝ :=
  (1 - (a : ℝ) / 23 ^ 2) * (1 - (a : ℝ) / 29 ^ 2) * (1 - (a : ℝ) / 31 ^ 2) *
  (1 - (a : ℝ) / 37 ^ 2) * (1 - (a : ℝ) / 41 ^ 2)
private noncomputable def P73c3 (a : ℕ) : ℝ :=
  (1 - (a : ℝ) / 43 ^ 2) * (1 - (a : ℝ) / 47 ^ 2) * (1 - (a : ℝ) / 53 ^ 2) * (1 - (a : ℝ) / 59 ^ 2)
private noncomputable def P73c4 (a : ℕ) : ℝ :=
  (1 - (a : ℝ) / 61 ^ 2) * (1 - (a : ℝ) / 67 ^ 2) * (1 - (a : ℝ) / 71 ^ 2) * (1 - (a : ℝ) / 73 ^ 2)

private lemma prod_primes7To73_split (a : ℕ) :
    P73Val a = P73c1 a * P73c2 a * P73c3 a * P73c4 a := by
  dsimp only [P73Val, primes7To73, P73c1, P73c2, P73c3, P73c4]
  norm_num [prod_insert, prod_singleton]; ring

private lemma E0Val_abs_sub_le (a : ℕ)
    {u r eu_lo eu_hi er_lo er_hi e_lo e_hi s1_lo s1_hi s2_lo s2_hi s3_lo s3_hi s4_lo s4_hi q : ℝ}
    (hL0 : L0Val a = u + r) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr1 : |r| ≤ 1)
    (heu_lo : eu_lo < 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 +
        u ^ 6 / 720 - u ^ 7 / 5040 - u ^ 8 * 9 / (40320 * 8))
    (heu_hi : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 +
        u ^ 6 / 720 - u ^ 7 / 5040 + u ^ 8 * 9 / (40320 * 8) < eu_hi)
    (her_lo : er_lo < 1 - r + r ^ 2 / 2 - |r| ^ 3 * 4 / (6 * 3))
    (her_hi : 1 - r + r ^ 2 / 2 + |r| ^ 3 * 4 / (6 * 3) < er_hi)
    (heu_pos : 0 < eu_lo) (her_pos : 0 < er_lo)
    (he_lo : e_lo < eu_lo * er_lo) (he_hi : eu_hi * er_hi < e_hi)
    (hf1 : 0 < P73c1 a) (hf2 : 0 < P73c2 a) (hf3 : 0 < P73c3 a) (hf4 : 0 < P73c4 a)
    (h1_lo : s1_lo < e_lo * P73c1 a) (h1_hi : e_hi * P73c1 a < s1_hi)
    (h2_lo : s2_lo < s1_lo * P73c2 a) (h2_hi : s1_hi * P73c2 a < s2_hi)
    (h3_lo : s3_lo < s2_lo * P73c3 a) (h3_hi : s2_hi * P73c3 a < s3_hi)
    (h4_lo : s4_lo < s3_lo * P73c4 a) (h4_hi : s3_hi * P73c4 a < s4_hi)
    (hq_lo : q - (5 : ℝ) / 10 ^ 18 ≤ s4_lo) (hq_hi : s4_hi ≤ q + (5 : ℝ) / 10 ^ 18) :
    |E0Val a - q| ≤ (5 : ℝ) / 10 ^ 18 := by
  obtain ⟨hu_lo, hu_hi⟩ := exp_neg_enclosure8 hu0 hu1 heu_lo heu_hi
  obtain ⟨hr_lo, hr_hi⟩ := exp_neg_enclosure3 hr1 her_lo her_hi
  have he_enc : e_lo < Real.exp (-L0Val a) ∧ Real.exp (-L0Val a) < e_hi := by
    rw [hL0, neg_add, Real.exp_add]
    exact ⟨he_lo.trans (mul_lt_mul'' hu_lo hr_lo heu_pos.le her_pos.le),
      (mul_lt_mul'' hu_hi hr_hi (Real.exp_pos _).le (Real.exp_pos _).le).trans he_hi⟩
  obtain ⟨u1_lo, u1_hi⟩ := prod_step_enclosure he_enc.1 he_enc.2 hf1 h1_lo h1_hi
  obtain ⟨u2_lo, u2_hi⟩ := prod_step_enclosure u1_lo u1_hi hf2 h2_lo h2_hi
  obtain ⟨u3_lo, u3_hi⟩ := prod_step_enclosure u2_lo u2_hi hf3 h3_lo h3_hi
  obtain ⟨u4_lo, u4_hi⟩ := prod_step_enclosure u3_lo u3_hi hf4 h4_lo h4_hi
  have hE0_eq : E0Val a = Real.exp (-L0Val a) * P73c1 a * P73c2 a * P73c3 a * P73c4 a := by
    rw [E0Val, prod_primes7To73_split]; ring
  rw [← hE0_eq] at u4_lo u4_hi; rw [abs_sub_le_iff]; constructor <;> linarith

private noncomputable def q1 : ℝ := (949886096646917703 : ℝ) / 10 ^ 18
private noncomputable def q2 : ℝ := (901772326227712420 : ℝ) / 10 ^ 18
private noncomputable def q3 : ℝ := (855593051630557591 : ℝ) / 10 ^ 18
private noncomputable def q4 : ℝ := (811284441620362903 : ℝ) / 10 ^ 18
private noncomputable def q5 : ℝ := (768784428544198461 : ℝ) / 10 ^ 18
private noncomputable def q6 : ℝ := (728032666890993174 : ℝ) / 10 ^ 18
private noncomputable def q7 : ℝ := (688970492690453133 : ℝ) / 10 ^ 18
private noncomputable def q8 : ℝ := (651540883736379596 : ℝ) / 10 ^ 18

private lemma E0Val_1_approx : |E0Val 1 - q1| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 1 (u := (2357 : ℝ) / 10 ^ 6)
    (r := (-1132290374267 : ℝ) / 3000000000000000000)
    (eu_lo := (997645775543419804 : ℝ) / 10 ^ 18) (eu_hi := (997645775543419805 : ℝ) / 10 ^ 18)
    (er_lo := (1000000377430195982 : ℝ) / 10 ^ 18) (er_hi := (1000000377430195983 : ℝ) / 10 ^ 18)
    (e_lo := (997646152085060387 : ℝ) / 10 ^ 18) (e_hi := (997646152085060390 : ℝ) / 10 ^ 18)
    (s1_lo := (957480826217139810 : ℝ) / 10 ^ 18) (s1_hi := (957480826217139814 : ℝ) / 10 ^ 18)
    (s2_lo := (952277864903210102 : ℝ) / 10 ^ 18) (s2_hi := (952277864903210107 : ℝ) / 10 ^ 18)
    (s3_lo := (950720116575556976 : ℝ) / 10 ^ 18) (s3_hi := (950720116575556982 : ℝ) / 10 ^ 18)
    (s4_lo := (949886096646917700 : ℝ) / 10 ^ 18) (s4_hi := (949886096646917707 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q1]
private lemma E0Val_2_approx : |E0Val 2 - q2| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 2 (u := (4713 : ℝ) / 10 ^ 6)
    (r := (146838866233 : ℝ) / 375000000000000000)
    (eu_lo := (995298088757222676 : ℝ) / 10 ^ 18) (eu_hi := (995298088757222677 : ℝ) / 10 ^ 18)
    (er_lo := (999999608429766708 : ℝ) / 10 ^ 18) (er_hi := (999999608429766710 : ℝ) / 10 ^ 18)
    (e_lo := (995297699028117866 : ℝ) / 10 ^ 18) (e_hi := (995297699028117870 : ℝ) / 10 ^ 18)
    (s1_lo := (916257275623294277 : ℝ) / 10 ^ 18) (s1_hi := (916257275623294281 : ℝ) / 10 ^ 18)
    (s2_lo := (906320102823800216 : ℝ) / 10 ^ 18) (s2_hi := (906320102823800221 : ℝ) / 10 ^ 18)
    (s3_lo := (903356748992942710 : ℝ) / 10 ^ 18) (s3_hi := (903356748992942716 : ℝ) / 10 ^ 18)
    (s4_lo := (901772326227712417 : ℝ) / 10 ^ 18) (s4_hi := (901772326227712424 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q2]
private lemma E0Val_3_approx : |E0Val 3 - q3| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 3 (u := (7070 : ℝ) / 10 ^ 6)
    (r := (307031767597 : ℝ) / 1000000000000000000)
    (eu_lo := (992954933655082896 : ℝ) / 10 ^ 18) (eu_hi := (992954933655082897 : ℝ) / 10 ^ 18)
    (er_lo := (999999692968279537 : ℝ) / 10 ^ 18) (er_hi := (999999692968279538 : ℝ) / 10 ^ 18)
    (e_lo := (992954628786421273 : ℝ) / 10 ^ 18) (e_hi := (992954628786421276 : ℝ) / 10 ^ 18)
    (s1_lo := (876300767064866643 : ℝ) / 10 ^ 18) (s1_hi := (876300767064866647 : ℝ) / 10 ^ 18)
    (s2_lo := (862074705529922708 : ℝ) / 10 ^ 18) (s2_hi := (862074705529922713 : ℝ) / 10 ^ 18)
    (s3_lo := (857849222751302220 : ℝ) / 10 ^ 18) (s3_hi := (857849222751302226 : ℝ) / 10 ^ 18)
    (s4_lo := (855593051630557588 : ℝ) / 10 ^ 18) (s4_hi := (855593051630557595 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q3]
private lemma E0Val_4_approx : |E0Val 4 - q4| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 4 (u := (9427 : ℝ) / 10 ^ 6)
    (r := (8648079179 : ℝ) / 23437500000000000)
    (eu_lo := (990617294865990134 : ℝ) / 10 ^ 18) (eu_hi := (990617294865990135 : ℝ) / 10 ^ 18)
    (er_lo := (999999631015356437 : ℝ) / 10 ^ 18) (er_hi := (999999631015356438 : ℝ) / 10 ^ 18)
    (e_lo := (990616929343420680 : ℝ) / 10 ^ 18) (e_hi := (990616929343420683 : ℝ) / 10 ^ 18)
    (s1_lo := (837583169336105468 : ℝ) / 10 ^ 18) (s1_hi := (837583169336105472 : ℝ) / 10 ^ 18)
    (s2_lo := (819490905020212731 : ℝ) / 10 ^ 18) (s2_hi := (819490905020212736 : ℝ) / 10 ^ 18)
    (s3_lo := (814138455681871583 : ℝ) / 10 ^ 18) (s3_hi := (814138455681871589 : ℝ) / 10 ^ 18)
    (s4_lo := (811284441620362900 : ℝ) / 10 ^ 18) (s4_hi := (811284441620362907 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q4]
private lemma E0Val_5_approx : |E0Val 5 - q5| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 5 (u := (11785 : ℝ) / 10 ^ 6)
    (r := (-10140969467 : ℝ) / 24000000000000000)
    (eu_lo := (988284171118640044 : ℝ) / 10 ^ 18) (eu_hi := (988284171118640045 : ℝ) / 10 ^ 18)
    (er_lo := (1000000422540483728 : ℝ) / 10 ^ 18) (er_hi := (1000000422540483729 : ℝ) / 10 ^ 18)
    (e_lo := (988284588708711769 : ℝ) / 10 ^ 18) (e_hi := (988284588708711772 : ℝ) / 10 ^ 18)
    (s1_lo := (800076796198527742 : ℝ) / 10 ^ 18) (s1_hi := (800076796198527746 : ℝ) / 10 ^ 18)
    (s2_lo := (778519149341587141 : ℝ) / 10 ^ 18) (s2_hi := (778519149341587145 : ℝ) / 10 ^ 18)
    (s3_lo := (772166922817869472 : ℝ) / 10 ^ 18) (s3_hi := (772166922817869477 : ℝ) / 10 ^ 18)
    (s4_lo := (768784428544198458 : ℝ) / 10 ^ 18) (s4_hi := (768784428544198464 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q5]
private lemma E0Val_6_approx : |E0Val 6 - q6| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 6 (u := (14142 : ℝ) / 10 ^ 6)
    (r := (-8439135903 : ℝ) / 125000000000000000)
    (eu_lo := (985957528352941454 : ℝ) / 10 ^ 18) (eu_hi := (985957528352941455 : ℝ) / 10 ^ 18)
    (er_lo := (1000000067513089503 : ℝ) / 10 ^ 18) (er_hi := (1000000067513089504 : ℝ) / 10 ^ 18)
    (e_lo := (985957594917980311 : ℝ) / 10 ^ 18) (e_hi := (985957594917980314 : ℝ) / 10 ^ 18)
    (s1_lo := (763754401439695973 : ℝ) / 10 ^ 18) (s1_hi := (763754401439695977 : ℝ) / 10 ^ 18)
    (s2_lo := (739111078796215399 : ℝ) / 10 ^ 18) (s2_hi := (739111078796215404 : ℝ) / 10 ^ 18)
    (s3_lo := (731878621923849740 : ℝ) / 10 ^ 18) (s3_hi := (731878621923849746 : ℝ) / 10 ^ 18)
    (s4_lo := (728032666890993171 : ℝ) / 10 ^ 18) (s4_hi := (728032666890993177 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q6]
private lemma E0Val_7_approx : |E0Val 7 - q7| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 7 (u := (16499 : ℝ) / 10 ^ 6)
    (r := (1302291290419 : ℝ) / 3000000000000000000)
    (eu_lo := (983636363026543597 : ℝ) / 10 ^ 18) (eu_hi := (983636363026543599 : ℝ) / 10 ^ 18)
    (er_lo := (999999565902997413 : ℝ) / 10 ^ 18) (er_hi := (999999565902997414 : ℝ) / 10 ^ 18)
    (e_lo := (983635936032946771 : ℝ) / 10 ^ 18) (e_hi := (983635936032946775 : ℝ) / 10 ^ 18)
    (s1_lo := (728589173971106934 : ℝ) / 10 ^ 18) (s1_hi := (728589173971106938 : ℝ) / 10 ^ 18)
    (s2_lo := (701219502532442702 : ℝ) / 10 ^ 18) (s2_hi := (701219502532442707 : ℝ) / 10 ^ 18)
    (s3_lo := (693219039673865350 : ℝ) / 10 ^ 18) (s3_hi := (693219039673865356 : ℝ) / 10 ^ 18)
    (s4_lo := (688970492690453130 : ℝ) / 10 ^ 18) (s4_hi := (688970492690453137 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q7]
private lemma E0Val_8_approx : |E0Val 8 - q8| ≤ (5 : ℝ) / 10 ^ 18 := by
  refine E0Val_abs_sub_le 8 (u := (18857 : ℝ) / 10 ^ 6)
    (r := (1929389557 : ℝ) / 23437500000000000)
    (eu_lo := (981319680924153328 : ℝ) / 10 ^ 18) (eu_hi := (981319680924153330 : ℝ) / 10 ^ 18)
    (er_lo := (999999917679382289 : ℝ) / 10 ^ 18) (er_hi := (999999917679382290 : ℝ) / 10 ^ 18)
    (e_lo := (981319600141311022 : ℝ) / 10 ^ 18) (e_hi := (981319600141311026 : ℝ) / 10 ^ 18)
    (s1_lo := (694554732964950977 : ℝ) / 10 ^ 18) (s1_hi := (694554732964950981 : ℝ) / 10 ^ 18)
    (s2_lo := (664798375514504466 : ℝ) / 10 ^ 18) (s2_hi := (664798375514504471 : ℝ) / 10 ^ 18)
    (s3_lo := (656135118467943348 : ℝ) / 10 ^ 18) (s3_hi := (656135118467943354 : ℝ) / 10 ^ 18)
    (s4_lo := (651540883736379593 : ℝ) / 10 ^ 18) (s4_hi := (651540883736379600 : ℝ) / 10 ^ 18)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [L0Val, s1Mid, s2Mid, s3Mid, P73c1, P73c2, P73c3, P73c4, q8]

private lemma pert_bounds_1 :
    |deltaVal 1| ≤ (13 : ℝ) / 10 ^ 15 ∧ |pertErr 1 q1| ≤ (11 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q1]) E0Val_1_approx (Rhi := (1 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q1])
private lemma pert_bounds_2 :
    |deltaVal 2| ≤ (38 : ℝ) / 10 ^ 15 ∧ |pertErr 2 q2| ≤ (13 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q2]) E0Val_2_approx (Rhi := (26 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q2])
private lemma pert_bounds_3 :
    |deltaVal 3| ≤ (98 : ℝ) / 10 ^ 15 ∧ |pertErr 3 q3| ≤ (27 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q3]) E0Val_3_approx (Rhi := (191 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q3])
private lemma pert_bounds_4 :
    |deltaVal 4| ≤ (229 : ℝ) / 10 ^ 15 ∧ |pertErr 4 q4| ≤ (76 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q4]) E0Val_4_approx (Rhi := (802 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q4])
private lemma pert_bounds_5 :
    |deltaVal 5| ≤ (482 : ℝ) / 10 ^ 15 ∧ |pertErr 5 q5| ≤ (199 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q5]) E0Val_5_approx (Rhi := (2447 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q5])
private lemma pert_bounds_6 :
    |deltaVal 6| ≤ (924 : ℝ) / 10 ^ 15 ∧ |pertErr 6 q6| ≤ (454 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q6]) E0Val_6_approx (Rhi := (6088 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q6])
private lemma pert_bounds_7 :
    |deltaVal 7| ≤ (1636 : ℝ) / 10 ^ 15 ∧ |pertErr 7 q7| ≤ (917 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q7]) E0Val_7_approx (Rhi := (13160 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q7])
private lemma pert_bounds_8 :
    |deltaVal 8| ≤ (2712 : ℝ) / 10 ^ 15 ∧ |pertErr 8 q8| ≤ (1682 : ℝ) / 10 ^ 18 :=
  abs_pertErr_le (by decide) (by norm_num [q8]) E0Val_8_approx (Rhi := (25662 : ℝ) / 10 ^ 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [q8])

end PerturbationEnclosures

/-! ### Certified Numerical Bounds for Base `10`, Stochastic Ratio, and Prime Bases -/

section MainNumericalBounds

private noncomputable def linComb10 (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : ℝ :=
  (256 / 900 : ℝ) * x1 - (1565 / 900 : ℝ) * x2 + (4039 / 900 : ℝ) * x3 -
  (5680 / 900 : ℝ) * x4 + (4670 / 900 : ℝ) * x5 - (2221 / 900 : ℝ) * x6 +
  (555 / 900 : ℝ) * x7 - (54 / 900 : ℝ) * x8

/-- Certified high-precision rational enclosure for the base-$10$ dead-end density constant:
$1.31705 \times 10^{-9} < c_{\mathrm{dead}} < 1.31706 \times 10^{-9}$. -/
theorem decimalDeadEndDensity_bounds :
    (131705 : ℝ) / 10 ^ 14 < decimalDeadEndDensity ∧
      decimalDeadEndDensity < (131706 : ℝ) / 10 ^ 14 := by
  let main : ℝ := linComb10 q1 q2 q3 q4 q5 q6 q7 q8
  let c1 : ℝ := linComb10 (q1 * 1) (q2 * 2) (q3 * 3) (q4 * 4) (q5 * 5) (q6 * 6) (q7 * 7) (q8 * 8)
  let c2 : ℝ := linComb10 (q1 * (1 ^ 2 / 2)) (q2 * (2 ^ 2 / 2)) (q3 * (3 ^ 2 / 2))
    (q4 * (4 ^ 2 / 2)) (q5 * (5 ^ 2 / 2)) (q6 * (6 ^ 2 / 2)) (q7 * (7 ^ 2 / 2)) (q8 * (8 ^ 2 / 2))
  let c3 : ℝ := linComb10 (q1 * (1 ^ 3 / 3)) (q2 * (2 ^ 3 / 3)) (q3 * (3 ^ 3 / 3))
    (q4 * (4 ^ 3 / 3)) (q5 * (5 ^ 3 / 3)) (q6 * (6 ^ 3 / 3)) (q7 * (7 ^ 3 / 3)) (q8 * (8 ^ 3 / 3))
  let c4 : ℝ := linComb10 (q1 * (1 ^ 4 / 4)) (q2 * (2 ^ 4 / 4)) (q3 * (3 ^ 4 / 4))
    (q4 * (4 ^ 4 / 4)) (q5 * (5 ^ 4 / 4)) (q6 * (6 ^ 4 / 4)) (q7 * (7 ^ 4 / 4)) (q8 * (8 ^ 4 / 4))
  let Psum : ℝ := linComb10 (pertErr 1 q1) (pertErr 2 q2) (pertErr 3 q3) (pertErr 4 q4)
    (pertErr 5 q5) (pertErr 6 q6) (pertErr 7 q7) (pertErr 8 q8)
  have hdiff :
      decimalDeadEndDensity - main =
        -(c1 * (primeEvenPowTail73 1 - s1Mid)) + -(c2 * (primeEvenPowTail73 2 - s2Mid)) +
        -(c3 * (primeEvenPowTail73 3 - s3Mid)) + -(c4 * primeEvenPowTail73 4) + Psum := by
    rw [decimalDeadEndDensity_eq_linear_comb,
      primesGeSevenEulerProd_pert_eq (a := 1) (by decide) q1,
      primesGeSevenEulerProd_pert_eq (a := 2) (by decide) q2,
      primesGeSevenEulerProd_pert_eq (a := 3) (by decide) q3,
      primesGeSevenEulerProd_pert_eq (a := 4) (by decide) q4,
      primesGeSevenEulerProd_pert_eq (a := 5) (by decide) q5,
      primesGeSevenEulerProd_pert_eq (a := 6) (by decide) q6,
      primesGeSevenEulerProd_pert_eq (a := 7) (by decide) q7,
      primesGeSevenEulerProd_pert_eq (a := 8) (by decide) q8]
    dsimp only [main, c1, c2, c3, c4, Psum, linComb10, linDelta]; push_cast; ring
  have hmain_lo : (131705531 : ℝ) / 10 ^ 17 < main := by
    dsimp only [main, linComb10]; norm_num [q1, q2, q3, q4, q5, q6, q7, q8]
  have hmain_hi : main < (131705532 : ℝ) / 10 ^ 17 := by
    dsimp only [main, linComb10]; norm_num [q1, q2, q3, q4, q5, q6, q7, q8]
  have hc1 : |c1| ≤ (3 : ℝ) / 10 ^ 7 := by
    dsimp only [c1, linComb10]; norm_num [q1, q2, q3, q4, q5, q6, q7, q8]
  have hc2 : |c2| ≤ (22 : ℝ) / 10 ^ 6 := by
    dsimp only [c2, linComb10]; norm_num [q1, q2, q3, q4, q5, q6, q7, q8]
  have hc3 : |c3| ≤ (14 : ℝ) / 10 ^ 4 := by
    dsimp only [c3, linComb10]; norm_num [q1, q2, q3, q4, q5, q6, q7, q8]
  have hc4 : |c4| ≤ (55 : ℝ) / 10 ^ 3 := by
    dsimp only [c4, linComb10]; norm_num [q1, q2, q3, q4, q5, q6, q7, q8]
  have h1 : |-(c1 * (primeEvenPowTail73 1 - s1Mid))| ≤
      ((3 : ℝ) / 10 ^ 7) * ((1 : ℝ) / 10 ^ 14) := by
    rw [abs_neg, abs_mul]; exact mul_le_mul hc1 abs_s1_sub_s1Mid (abs_nonneg _) (by positivity)
  have h2 : |-(c2 * (primeEvenPowTail73 2 - s2Mid))| ≤
      ((22 : ℝ) / 10 ^ 6) * ((4 : ℝ) / 10 ^ 15) := by
    rw [abs_neg, abs_mul]; exact mul_le_mul hc2 abs_s2_sub_s2Mid (abs_nonneg _) (by positivity)
  have h3 : |-(c3 * (primeEvenPowTail73 3 - s3Mid))| ≤
      ((14 : ℝ) / 10 ^ 4) * ((6 : ℝ) / 10 ^ 18) := by
    rw [abs_neg, abs_mul]; exact mul_le_mul hc3 abs_s3_sub_s3Mid (abs_nonneg _) (by positivity)
  have h4 : |-(c4 * primeEvenPowTail73 4)| ≤ ((55 : ℝ) / 10 ^ 3) * ((2441 : ℝ) / 10 ^ 18) := by
    rw [abs_neg, abs_mul, abs_of_nonneg (primeEvenPowTail73_nonneg 4)]
    exact mul_le_mul hc4 primeEvenPowTail73_four_le (primeEvenPowTail73_nonneg 4) (by positivity)
  have hPsum : |Psum| ≤ (35 : ℝ) / 10 ^ 16 := by
    have htri := abs_alt8_le
      ((256 / 900 : ℝ) * pertErr 1 q1) ((1565 / 900 : ℝ) * pertErr 2 q2)
      ((4039 / 900 : ℝ) * pertErr 3 q3) ((5680 / 900 : ℝ) * pertErr 4 q4)
      ((4670 / 900 : ℝ) * pertErr 5 q5) ((2221 / 900 : ℝ) * pertErr 6 q6)
      ((555 / 900 : ℝ) * pertErr 7 q7) ((54 / 900 : ℝ) * pertErr 8 q8)
    have hm : ∀ (w x : ℝ), 0 ≤ w → |w * x| = w * |x| := fun w x hw ↦ by
      rw [abs_mul, abs_of_nonneg hw]
    rw [hm _ _ (by positivity), hm _ _ (by positivity), hm _ _ (by positivity),
      hm _ _ (by positivity), hm _ _ (by positivity), hm _ _ (by positivity),
      hm _ _ (by positivity), hm _ _ (by positivity)] at htri
    have he1 := pert_bounds_1.2; have he2 := pert_bounds_2.2
    have he3 := pert_bounds_3.2; have he4 := pert_bounds_4.2
    have he5 := pert_bounds_5.2; have he6 := pert_bounds_6.2
    have he7 := pert_bounds_7.2; have he8 := pert_bounds_8.2
    have hnum :
        (256 / 900 : ℝ) * ((11 : ℝ) / 10 ^ 18) + (1565 / 900 : ℝ) * ((13 : ℝ) / 10 ^ 18) +
        (4039 / 900 : ℝ) * ((27 : ℝ) / 10 ^ 18) + (5680 / 900 : ℝ) * ((76 : ℝ) / 10 ^ 18) +
        (4670 / 900 : ℝ) * ((199 : ℝ) / 10 ^ 18) + (2221 / 900 : ℝ) * ((454 : ℝ) / 10 ^ 18) +
        (555 / 900 : ℝ) * ((917 : ℝ) / 10 ^ 18) + (54 / 900 : ℝ) * ((1682 : ℝ) / 10 ^ 18) ≤
        (35 : ℝ) / 10 ^ 16 := by norm_num
    dsimp only [Psum, linComb10]; linarith
  have htot : |decimalDeadEndDensity - main| ≤ (37 : ℝ) / 10 ^ 16 := by
    rw [hdiff]
    have htri := abs_add5_le
      (-(c1 * (primeEvenPowTail73 1 - s1Mid))) (-(c2 * (primeEvenPowTail73 2 - s2Mid)))
      (-(c3 * (primeEvenPowTail73 3 - s3Mid))) (-(c4 * primeEvenPowTail73 4)) Psum
    have hsum_le :
        ((3 : ℝ) / 10 ^ 7) * ((1 : ℝ) / 10 ^ 14) + ((22 : ℝ) / 10 ^ 6) * ((4 : ℝ) / 10 ^ 15) +
        ((14 : ℝ) / 10 ^ 4) * ((6 : ℝ) / 10 ^ 18) + ((55 : ℝ) / 10 ^ 3) * ((2441 : ℝ) / 10 ^ 18) +
        (35 : ℝ) / 10 ^ 16 ≤ (37 : ℝ) / 10 ^ 16 := by norm_num
    linarith
  rw [abs_sub_le_iff] at htot
  exact ⟨by linarith, by linarith⟩

/-- The base-$10$ dead-end density constant $c_{\mathrm{dead}}$ is strictly positive (certified via
its explicit rational lower bound). -/
theorem decimalDeadEndDensity_pos_of_bounds : 0 < decimalDeadEndDensity :=
  lt_trans (by norm_num) decimalDeadEndDensity_bounds.1

/-- Four-significant-digit certified enclosure
$1.317 \times 10^{-9} < c_{\mathrm{dead}} < 1.318 \times 10^{-9}$ matching the Abstract and main
theorem display $c_{\mathrm{dead}} \approx 1.3170 \times 10^{-9}$. -/
theorem decimalDeadEndDensity_approx_thm_main :
    (1317 : ℝ) / 10 ^ 12 < decimalDeadEndDensity ∧
      decimalDeadEndDensity < (1318 : ℝ) / 10 ^ 12 := by
  obtain ⟨hlo, hhi⟩ := decimalDeadEndDensity_bounds
  exact ⟨lt_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩

/-- Certified ratio comparison between the Blind Unlimited Model stochastic prediction $\rho P_1$
and the true base-$10$ dead-end density $c_{\mathrm{dead}}$, proving that the stochastic model
overestimates $c_{\mathrm{dead}}$ by a factor between $39600$ and $39700$ (roughly $4 \times 10^4$).
-/
theorem stochastic_prediction_div_decimalDeadEndDensity_bounds :
    (39600 : ℝ) <
        (squarefreeAsymptoticDensity * blindExtinctionProb 1) / decimalDeadEndDensity ∧
      (squarefreeAsymptoticDensity * blindExtinctionProb 1) / decimalDeadEndDensity <
        (39700 : ℝ) := by
  obtain ⟨hp_lo, hp_hi⟩ := blindDeadEndPrediction_bounds
  obtain ⟨hc_lo, hc_hi⟩ := decimalDeadEndDensity_bounds
  have hc_pos : 0 < decimalDeadEndDensity := decimalDeadEndDensity_pos_of_bounds
  constructor
  · rw [lt_div_iff₀ hc_pos]
    calc (39600 : ℝ) * decimalDeadEndDensity
        < (39600 : ℝ) * ((131706 : ℝ) / 10 ^ 14) := by gcongr
      _ < (521818 : ℝ) / 10 ^ 10 := by norm_num
      _ < squarefreeAsymptoticDensity * blindExtinctionProb 1 := hp_lo
  · rw [div_lt_iff₀ hc_pos]
    calc squarefreeAsymptoticDensity * blindExtinctionProb 1
        < (521819 : ℝ) / 10 ^ 10 := hp_hi
      _ < (39700 : ℝ) * ((131705 : ℝ) / 10 ^ 14) := by norm_num
      _ < (39700 : ℝ) * decimalDeadEndDensity := by gcongr

private lemma P_approx_1 : |primesGeSevenEulerProd 1 - q1| ≤ (3 : ℝ) / 10 ^ 14 :=
  (abs_primesGeSevenEulerProd_sub_le (by decide) E0Val_1_approx pert_bounds_1.1
    (by norm_num)).trans (by norm_num)
private lemma P_approx_2 : |primesGeSevenEulerProd 2 - q2| ≤ (8 : ℝ) / 10 ^ 14 :=
  (abs_primesGeSevenEulerProd_sub_le (by decide) E0Val_2_approx pert_bounds_2.1
    (by norm_num)).trans (by norm_num)
private lemma P_approx_3 : |primesGeSevenEulerProd 3 - q3| ≤ (2 : ℝ) / 10 ^ 13 :=
  (abs_primesGeSevenEulerProd_sub_le (by decide) E0Val_3_approx pert_bounds_3.1
    (by norm_num)).trans (by norm_num)
private lemma P_approx_4 : |primesGeSevenEulerProd 4 - q4| ≤ (5 : ℝ) / 10 ^ 13 :=
  (abs_primesGeSevenEulerProd_sub_le (by decide) E0Val_4_approx pert_bounds_4.1
    (by norm_num)).trans (by norm_num)
private lemma P_approx_5 : |primesGeSevenEulerProd 5 - q5| ≤ (1 : ℝ) / 10 ^ 12 :=
  (abs_primesGeSevenEulerProd_sub_le (by decide) E0Val_5_approx pert_bounds_5.1
    (by norm_num)).trans (by norm_num)
private lemma P_approx_6 : |primesGeSevenEulerProd 6 - q6| ≤ (2 : ℝ) / 10 ^ 12 :=
  (abs_primesGeSevenEulerProd_sub_le (by decide) E0Val_6_approx pert_bounds_6.1
    (by norm_num)).trans (by norm_num)

/-- Certified rational enclosure for base-$2$ dead-end density:
$4.13253 \times 10^{-2} < c_{\mathrm{dead}}(2) < 4.13254 \times 10^{-2}$. -/
theorem deadEndDensity_two_bounds :
    (413253 : ℝ) / 10 ^ 7 < deadEndDensity 2 ∧ deadEndDensity 2 < (413254 : ℝ) / 10 ^ 7 := by
  rw [deadEndDensity_two_eq_linear_comb]
  have h1 := abs_sub_le_iff.mp P_approx_1; have h2 := abs_sub_le_iff.mp P_approx_2
  have hlo : (413253 : ℝ) / 10 ^ 7 < (16 / 75 : ℝ) * (q1 - (3 : ℝ) / 10 ^ 14) -
      (161 / 900 : ℝ) * (q2 + (8 : ℝ) / 10 ^ 14) := by norm_num [q1, q2]
  have hhi : (16 / 75 : ℝ) * (q1 + (3 : ℝ) / 10 ^ 14) -
      (161 / 900 : ℝ) * (q2 - (8 : ℝ) / 10 ^ 14) < (413254 : ℝ) / 10 ^ 7 := by norm_num [q1, q2]
  exact ⟨by linarith, by linarith⟩

/-- Certified rational enclosure for base-$3$ dead-end density:
$9.44842 \times 10^{-3} < c_{\mathrm{dead}}(3) < 9.44843 \times 10^{-3}$. -/
theorem deadEndDensity_three_bounds :
    (944842 : ℝ) / 10 ^ 8 < deadEndDensity 3 ∧ deadEndDensity 3 < (944843 : ℝ) / 10 ^ 8 := by
  rw [deadEndDensity_three_eq_linear_comb]
  have h1 := abs_sub_le_iff.mp P_approx_1; have h2 := abs_sub_le_iff.mp P_approx_2
  have h3 := abs_sub_le_iff.mp P_approx_3
  have hlo : (944842 : ℝ) / 10 ^ 8 < (4 / 25 : ℝ) * (q1 - (3 : ℝ) / 10 ^ 14) -
      (46 / 225 : ℝ) * (q2 + (8 : ℝ) / 10 ^ 14) +
      (11 / 225 : ℝ) * (q3 - (2 : ℝ) / 10 ^ 13) := by norm_num [q1, q2, q3]
  have hhi : (4 / 25 : ℝ) * (q1 + (3 : ℝ) / 10 ^ 14) -
      (46 / 225 : ℝ) * (q2 - (8 : ℝ) / 10 ^ 14) +
      (11 / 225 : ℝ) * (q3 + (2 : ℝ) / 10 ^ 13) < (944843 : ℝ) / 10 ^ 8 := by norm_num [q1, q2, q3]
  exact ⟨by linarith, by linarith⟩

/-- Certified rational enclosure for base-$5$ dead-end density:
$8.16352 \times 10^{-5} < c_{\mathrm{dead}}(5) < 8.16353 \times 10^{-5}$. -/
theorem deadEndDensity_five_bounds :
    (816352 : ℝ) / 10 ^ 10 < deadEndDensity 5 ∧ deadEndDensity 5 < (816353 : ℝ) / 10 ^ 10 := by
  rw [deadEndDensity_five_eq_linear_comb]
  have h1 := abs_sub_le_iff.mp P_approx_1; have h2 := abs_sub_le_iff.mp P_approx_2
  have h3 := abs_sub_le_iff.mp P_approx_3; have h4 := abs_sub_le_iff.mp P_approx_4
  have hlo : (816352 : ℝ) / 10 ^ 10 < (8 / 75 : ℝ) * (q1 - (3 : ℝ) / 10 ^ 14) -
      (7 / 25 : ℝ) * (q2 + (8 : ℝ) / 10 ^ 14) + (6 / 25 : ℝ) * (q3 - (2 : ℝ) / 10 ^ 13) -
      (1 / 15 : ℝ) * (q4 + (5 : ℝ) / 10 ^ 13) := by norm_num [q1, q2, q3, q4]
  have hhi : (8 / 75 : ℝ) * (q1 + (3 : ℝ) / 10 ^ 14) -
      (7 / 25 : ℝ) * (q2 - (8 : ℝ) / 10 ^ 14) + (6 / 25 : ℝ) * (q3 + (2 : ℝ) / 10 ^ 13) -
      (1 / 15 : ℝ) * (q4 - (5 : ℝ) / 10 ^ 13) < (816353 : ℝ) / 10 ^ 10 := by
    norm_num [q1, q2, q3, q4]
  exact ⟨by linarith, by linarith⟩

/-- Certified rational enclosure for base-$7$ dead-end density:
$3.08003 \times 10^{-6} < c_{\mathrm{dead}}(7) < 3.08004 \times 10^{-6}$. -/
theorem deadEndDensity_seven_bounds :
    (308003 : ℝ) / 10 ^ 11 < deadEndDensity 7 ∧ deadEndDensity 7 < (308004 : ℝ) / 10 ^ 11 := by
  rw [deadEndDensity_seven_eq_linear_comb]
  have h1 := abs_sub_le_iff.mp P_approx_1; have h2 := abs_sub_le_iff.mp P_approx_2
  have h3 := abs_sub_le_iff.mp P_approx_3; have h4 := abs_sub_le_iff.mp P_approx_4
  have h5 := abs_sub_le_iff.mp P_approx_5; have h6 := abs_sub_le_iff.mp P_approx_6
  have hlo : (308003 : ℝ) / 10 ^ 11 < (2 / 25 : ℝ) * (q1 - (3 : ℝ) / 10 ^ 14) -
      (2093 / 7050 : ℝ) * (q2 + (8 : ℝ) / 10 ^ 14) + (242 / 575 : ℝ) * (q3 - (2 : ℝ) / 10 ^ 13) -
      (7 / 25 : ℝ) * (q4 + (5 : ℝ) / 10 ^ 13) + (14 / 165 : ℝ) * (q5 - (1 : ℝ) / 10 ^ 12) -
      (19 / 2150 : ℝ) * (q6 + (2 : ℝ) / 10 ^ 12) := by norm_num [q1, q2, q3, q4, q5, q6]
  have hhi : (2 / 25 : ℝ) * (q1 + (3 : ℝ) / 10 ^ 14) -
      (2093 / 7050 : ℝ) * (q2 - (8 : ℝ) / 10 ^ 14) + (242 / 575 : ℝ) * (q3 + (2 : ℝ) / 10 ^ 13) -
      (7 / 25 : ℝ) * (q4 - (5 : ℝ) / 10 ^ 13) + (14 / 165 : ℝ) * (q5 + (1 : ℝ) / 10 ^ 12) -
      (19 / 2150 : ℝ) * (q6 - (2 : ℝ) / 10 ^ 12) < (308004 : ℝ) / 10 ^ 11 := by
    norm_num [q1, q2, q3, q4, q5, q6]
  exact ⟨by linarith, by linarith⟩

end MainNumericalBounds

end Papers.arxiv_2602_05095
