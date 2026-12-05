module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Sangjin Lee, Kyunghyun Baek,
   "Dual channel multi-product formulas", arXiv:2602.01713v1, https://arxiv.org/abs/2602.01713v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2602_01713.Defs
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Generator Logarithm and Composition Taylor Expansion

This module formalizes the generator-logarithm expansion and error-operator scaling analysis
from Seung Park, Sangjin Lee, and Kyunghyun Baek, *"Dual channel multi-product formulas"*
(`arXiv:2602.01713`, Appendices A.1 and B.1).

## Main definitions

* `generatorLog`: local Banach-algebra logarithm `t ↦ log (T t)` of a product formula `T`.
* `logCoeff`, `errorOp0`: Taylor coefficients `L_q` of `generatorLog T` at `0` and Hermitian
  error operators `E_q^{(0)} = -i L_q` (Appendix A.1, line 251).
* `pfCoeff`: Taylor coefficients of an analytic operator-valued function at `0`.
* `compTerm`, `errorCoeffD`: composition terms and `s^p`-coefficients `D_{q,p}` arising from
  composing `NormedSpace.expSeries` with the rescaled generator `s⁻¹ • L (s * t)`.
* `unitBlockCount`, `errorBlockCount`, `cFunc`: the `(l, l')`-graded operator polynomials
  `C^{(q)}_{l, l'}` (Appendix A.1, Eq. `eq:c_func` and Eq. `eq:e_q_to_e_nq`).

## Main results

* `isBigO_pow_iff_pfCoeff_eq_zero`: an analytic function `f : ℝ → A` is `O(t^m)` at `0` iff
  its first `m` Taylor coefficients vanish.
* `eventually_exp_generatorLog`, `errorOp0_isSelfAdjoint`, `logCoeff_one`, `logCoeff_eq_zero`:
  every `α`-th order unitary analytic PF admits an analytic generator logarithm
  `L(t) = -i t H + i ∑_{q ≥ α + 1} t^q E_q^{(0)}` with self-adjoint `E_q^{(0)}`.
* `logCoeff_even_eq_zero_of_isSymmetric`: symmetric PFs have `E_q^{(0)} = 0` for all even `q`.
* `foldedPF_pfCoeff_eq`, `foldedPF_dualChannel_pfCoeff_eq`: exact scaling
  `E_{n; q} = ∑_{p=α}^{q-1} n^(-p) D_{q,p}` and
  `Ē_{n; q} = ∑_{p=α}^{q-1} (-1)^p n^(-p) D_{q,p}` (Appendices A.1 & B.1).
* `errorCoeffD_eq_sum_cFunc`, `cFunc_zero_one`, `cFunc_one_one`, `cFunc_zero_two`: explicit
  `C^{(q)}_{l, l'}` decomposition and concrete formulas (Appendix A.1, line 265).
-/

public section

open Filter Topology Asymptotics Finset
open scoped Nat

noncomputable section

namespace Papers.arxiv_2602_01713

section AnalyticHelpers

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The `q`-th Taylor coefficient of `f : ℝ → A` at `0`. -/
def pfCoeff (f : ℝ → A) (q : ℕ) : A :=
  PowerSeries.coeff q (TauCeti.taylorSeries f 0)

/-- The `q`-th Taylor coefficient of `f` equals `p.coeff q` for any power series `p` of `f`
at `0`. -/
theorem pfCoeff_eq_coeff {f : ℝ → A} {p : FormalMultilinearSeries ℝ ℝ A}
    (hp : HasFPowerSeriesAt f p 0) (q : ℕ) :
    pfCoeff f q = p.coeff q :=
  hp.coeff_taylorSeries q

/-- Taylor coefficients depend only on the germ at `0`. -/
theorem pfCoeff_congr {f g : ℝ → A} (h : f =ᶠ[𝓝 (0 : ℝ)] g) (q : ℕ) :
    pfCoeff f q = pfCoeff g q := by
  simp only [pfCoeff, TauCeti.taylorSeries_congr h]

/-- If `f` is analytic at `0` and its first `m` Taylor coefficients vanish, then
`f(t) = O(t^m)` as `t → 0`. -/
theorem isBigO_pow_of_pfCoeff_eq_zero {f : ℝ → A} (hf : AnalyticAt ℝ f 0) {m : ℕ}
    (hcoeff : ∀ q < m, pfCoeff f q = 0) :
    f =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
  obtain ⟨p, hp⟩ := hf
  have hpart : ∀ t : ℝ, p.partialSum m t = 0 := by
    intro t
    rw [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_lt : q < m := Finset.mem_range.mp hq
    have hpc : p.coeff q = 0 := by
      rw [← pfCoeff_eq_coeff hp q]
      exact hcoeff q hq_lt
    have hterm : (p q fun _ ↦ t) = t ^ q • p.coeff q := by
      have hvec : (fun _ : Fin q ↦ t) = fun _ ↦ t • (1 : ℝ) := by ext; simp
      rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    rw [hterm, hpc, smul_zero]
  have hbig := hp.isBigO_sub_partialSum_pow m
  have heq : (fun t : ℝ ↦ f (0 + t) - p.partialSum m t) = f := by
    ext t
    rw [zero_add, hpart t, sub_zero]
  rw [heq] at hbig
  refine hbig.trans (IsBigO.of_bound 1 ?_)
  filter_upwards with t
  simp [norm_pow]

/-- Converse: if `f` is analytic at `0` and `f(t) = O(t^m)` as `t → 0`, then its first `m`
Taylor coefficients vanish. -/
theorem pfCoeff_eq_zero_of_isBigO_pow {f : ℝ → A} (hf : AnalyticAt ℝ f 0) {m : ℕ}
    (hbig : f =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m) :
    ∀ q < m, pfCoeff f q = 0 := by
  obtain ⟨p, hp⟩ := hf
  intro q hqm
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have hpart : ∀ t : ℝ, p.partialSum (q + 1) t = t ^ q • p.coeff q := by
      intro t
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      have hprev : ∑ k ∈ Finset.range q, p k (fun _ ↦ t) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkq : k < q := Finset.mem_range.mp hk
        have hkc : p.coeff k = 0 := by
          rw [← pfCoeff_eq_coeff hp k]
          exact ih k hkq (hkq.trans hqm)
        have hvec : (fun _ : Fin k ↦ t) = fun _ ↦ t • (1 : ℝ) := by ext; simp
        rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        change t ^ k • p.coeff k = 0
        rw [hkc, smul_zero]
      rw [hprev, zero_add]
      have hvec : (fun _ : Fin q ↦ t) = fun _ ↦ t • (1 : ℝ) := by ext; simp
      rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    have hrem : (fun t : ℝ ↦ f t - t ^ q • p.coeff q) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖t‖ ^ (q + 1) := by
      simpa only [zero_add, hpart] using hp.isBigO_sub_partialSum_pow (q + 1)
    have hpow_le : (fun t : ℝ ↦ t ^ m) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖t‖ ^ (q + 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [one_mul, norm_pow, norm_pow, norm_norm]
      exact pow_le_pow_of_le_one (norm_nonneg t) ht.le hqm
    have hterm : (fun t : ℝ ↦ t ^ q • p.coeff q) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖t‖ ^ (q + 1) := by
      have hsub := (hbig.trans hpow_le).sub hrem
      convert hsub using 1
      ext t
      abel
    rw [isBigO_iff] at hterm
    obtain ⟨C, hC⟩ := hterm
    rw [Metric.eventually_nhds_iff] at hC
    obtain ⟨δ, hδ_pos, hδ⟩ := hC
    have hnorm_zero : ‖p.coeff q‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hlt
      push Not at hlt
      let C' : ℝ := max C 0 + 1
      have hC'_pos : 0 < C' := by positivity
      let t : ℝ := min (δ / 2) (‖p.coeff q‖ / (2 * C'))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hlt (by positivity))
      have ht_lt_δ : dist t 0 < δ := by
        rw [dist_zero_right, Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hbound := hδ ht_lt_δ
      rw [norm_smul, norm_pow, norm_pow, norm_norm, Real.norm_of_nonneg ht_pos.le] at hbound
      have hpow_pos : 0 < t ^ q := pow_pos ht_pos q
      have hle : ‖p.coeff q‖ ≤ C * t := by
        have h1 : t ^ q * ‖p.coeff q‖ ≤ t ^ q * (C * t) := by
          calc t ^ q * ‖p.coeff q‖ ≤ C * t ^ (q + 1) := hbound
            _ = t ^ q * (C * t) := by rw [pow_succ]; ring
        exact le_of_mul_le_mul_left h1 hpow_pos
      have ht_le : t ≤ ‖p.coeff q‖ / (2 * C') := min_le_right _ _
      have hC_le : C ≤ C' := by dsimp [C']; linarith [le_max_left C 0]
      have h2 : C * t ≤ C' * (‖p.coeff q‖ / (2 * C')) := by
        calc C * t ≤ C' * t := mul_le_mul_of_nonneg_right hC_le ht_pos.le
          _ ≤ C' * (‖p.coeff q‖ / (2 * C')) := mul_le_mul_of_nonneg_left ht_le hC'_pos.le
      have h3 : C' * (‖p.coeff q‖ / (2 * C')) = ‖p.coeff q‖ / 2 := by
        field_simp [hC'_pos.ne']
      linarith
    rw [pfCoeff_eq_coeff hp q, ← norm_eq_zero]
    exact hnorm_zero

/-- Characterization of `O(t^m)` at `0` for real-analytic functions via vanishing of the first
`m` Taylor coefficients. -/
theorem isBigO_pow_iff_pfCoeff_eq_zero {f : ℝ → A} (hf : AnalyticAt ℝ f 0) (m : ℕ) :
    (f =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m) ↔ ∀ q < m, pfCoeff f q = 0 :=
  ⟨pfCoeff_eq_zero_of_isBigO_pow hf, isBigO_pow_of_pfCoeff_eq_zero hf⟩

/-- Taylor coefficient of a real scalar multiple of an analytic function. -/
theorem pfCoeff_const_smul {f : ℝ → A} (hf : AnalyticAt ℝ f 0) (c : ℝ) (q : ℕ) :
    pfCoeff (fun t ↦ c • f t) q = c • pfCoeff f q := by
  obtain ⟨p, hp⟩ := hf
  have hcf : HasFPowerSeriesAt (c • f) (c • p) 0 := hp.const_smul
  change pfCoeff (c • f) q = c • pfCoeff f q
  rw [pfCoeff_eq_coeff hcf q, pfCoeff_eq_coeff hp q, FormalMultilinearSeries.coeff_smul]

/-- Taylor coefficient of a finite sum of analytic functions. -/
theorem pfCoeff_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → A}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) (q : ℕ) :
    pfCoeff (fun t ↦ ∑ i ∈ s, f i t) q = ∑ i ∈ s, pfCoeff (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change PowerSeries.coeff q (TauCeti.taylorSeries (fun _ : ℝ ↦ (0 : A)) 0) = 0
    rw [TauCeti.taylorSeries_const, PowerSeries.coeff_C]
    split_ifs <;> rfl
  | insert a s ha ih =>
    have hfa : AnalyticAt ℝ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AnalyticAt ℝ (f i) 0 := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hsum : AnalyticAt ℝ (fun t ↦ ∑ i ∈ s, f i t) 0 := by
      have h := Finset.analyticAt_sum s fun i hi ↦ hfs i hi
      convert h using 1
      ext t
      simp
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t
      simp [Finset.sum_insert ha]
    rw [heq, pfCoeff, TauCeti.taylorSeries_add hfa hsum, map_add, Finset.sum_insert ha]
    exact congrArg (pfCoeff (f a) q + ·) (ih hfs)

/-- Taylor coefficient of a difference of analytic functions. -/
theorem pfCoeff_sub {f g : ℝ → A} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (q : ℕ) :
    pfCoeff (fun t ↦ f t - g t) q = pfCoeff f q - pfCoeff g q := by
  have heq : (fun t ↦ f t - g t) = f + ((-1 : ℝ) • g) := by
    ext t
    simp [sub_eq_add_neg]
  have hng : AnalyticAt ℝ ((-1 : ℝ) • g) 0 := hg.const_smul
  rw [heq, pfCoeff, TauCeti.taylorSeries_add hf hng, map_add]
  change pfCoeff f q + pfCoeff (fun t ↦ (-1 : ℝ) • g t) q = pfCoeff f q - pfCoeff g q
  rw [pfCoeff_const_smul hg (-1) q, neg_one_smul, sub_eq_add_neg]

/-- Taylor coefficient of a variable-rescaled analytic function `t ↦ f (c * t)`. -/
theorem pfCoeff_comp_mul {f : ℝ → A} (hf : AnalyticAt ℝ f 0) (c : ℝ) (q : ℕ) :
    pfCoeff (fun t : ℝ ↦ f (c * t)) q = c ^ q • pfCoeff f q := by
  obtain ⟨p, hp⟩ := hf
  let u : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hcomp : HasFPowerSeriesAt (f ∘ u) (p.compContinuousLinearMap u) 0 := by
    have hp0 : HasFPowerSeriesAt f p (u 0) := by simpa [u] using hp
    exact hp0.compContinuousLinearMap
  have hfun : (f ∘ u) = fun t : ℝ ↦ f (c * t) := by
    ext t
    simp [u]
  rw [← hfun, pfCoeff_eq_coeff hcomp q, pfCoeff_eq_coeff hp q,
    FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.compContinuousLinearMap_apply]
  have hvec : (u ∘ (1 : Fin q → ℝ)) = fun _ : Fin q ↦ c • (1 : ℝ) := by
    ext; simp [u]
  rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- Taylor coefficient of a product of analytic functions (Cauchy product). -/
theorem pfCoeff_mul {f g : ℝ → A} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (q : ℕ) :
    pfCoeff (fun t ↦ f t * g t) q =
      ∑ x ∈ Finset.antidiagonal q, pfCoeff f x.1 * pfCoeff g x.2 := by
  change PowerSeries.coeff q (TauCeti.taylorSeries (f * g) 0) = _
  rw [TauCeti.taylorSeries_mul hf hg, PowerSeries.coeff_mul]
  rfl

/-- Applying a continuous `ℝ`-linear map commutes with `pfCoeff`. -/
theorem pfCoeff_clm_comp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (L : A →L[ℝ] B) {f : ℝ → A} (hf : AnalyticAt ℝ f 0) (q : ℕ) :
    pfCoeff (fun t ↦ L (f t)) q = L (pfCoeff f q) := by
  obtain ⟨p, r, hp⟩ := hf
  have hL : HasFPowerSeriesAt (L ∘ f) (L.compFormalMultilinearSeries p) 0 :=
    (L.comp_hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  change pfCoeff (L ∘ f) q = L (pfCoeff f q)
  rw [pfCoeff_eq_coeff hL q, pfCoeff_eq_coeff hp.hasFPowerSeriesAt q, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff, ContinuousLinearMap.compFormalMultilinearSeries_apply']

end AnalyticHelpers

section CompositionExpansion

variable {A : Type*} [CStarAlgebra A]

/-- The single composition contribution `(1 / c.length!) • ∏_{j} L(b_j)` in the Taylor
expansion of `exp (L t)`. -/
def compTerm (L : ℕ → A) {q : ℕ} (c : Composition q) : A :=
  ((c.length ! : ℝ)⁻¹) • (List.ofFn fun j : Fin c.length ↦ L (c.blocksFun j)).prod

/-- The `s^p`-coefficient `D_{q, p}` in the expansion of `exp (s⁻¹ L(s t))`, summing
`compTerm L c` over all compositions `c` of `q` with `q - c.length = p`. -/
def errorCoeffD (L : ℕ → A) (q p : ℕ) : A :=
  ∑ c ∈ Finset.univ.filter (fun c : Composition q ↦ q - c.length = p), compTerm L c

/-- Number of unit blocks (`b_j = 1`, corresponding to `-i H` factors) in a composition `c`. -/
def unitBlockCount {q : ℕ} (c : Composition q) : ℕ :=
  (Finset.univ.filter fun j : Fin c.length ↦ c.blocksFun j = 1).card

/-- Number of higher-order blocks (`b_j > 1`, corresponding to `E^{(0)}` factors) in a
composition `c`. -/
def errorBlockCount {q : ℕ} (c : Composition q) : ℕ :=
  (Finset.univ.filter fun j : Fin c.length ↦ 1 < c.blocksFun j).card

/-- The `(l, l')`-graded operator term `C^{(q)}_{l, l'}` collecting all compositions of `q`
with `l` factors of `H` and `l'` factors of `E^{(0)}` (Appendix A.1, Eq. `eq:c_func`). -/
def cFunc (L : ℕ → A) (q l l' : ℕ) : A :=
  ∑ c ∈ Finset.univ.filter
    (fun c : Composition q ↦ unitBlockCount c = l ∧ errorBlockCount c = l'),
    compTerm L c

/-- For every composition `c` of `q`, `unitBlockCount c + errorBlockCount c = c.length`. -/
theorem unitBlockCount_add_errorBlockCount {q : ℕ} (c : Composition q) :
    unitBlockCount c + errorBlockCount c = c.length := by
  unfold unitBlockCount errorBlockCount
  have hcompl : (Finset.univ.filter fun j : Fin c.length ↦ 1 < c.blocksFun j) =
      (Finset.univ.filter fun j : Fin c.length ↦ c.blocksFun j = 1)ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    have hpos : 1 ≤ c.blocksFun j := c.one_le_blocksFun j
    omega
  rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]

/-- Pulling real scalar factors out of an ordered `List.ofFn` product in an `ℝ`-algebra. -/
private theorem list_prod_ofFn_smul {m : ℕ} (a : Fin m → ℝ) (v : Fin m → A) :
    (List.ofFn fun j : Fin m ↦ a j • v j).prod =
      (∏ j : Fin m, a j) • (List.ofFn v).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ih (fun j ↦ a j.succ) (fun j ↦ v j.succ), smul_mul_smul_comm]

/-- Sum of `c.blocksFun j - 1` across a composition `c` of `q` equals `q - c.length`. -/
theorem sum_blocksFun_sub_one {q : ℕ} (c : Composition q) :
    ∑ j : Fin c.length, (c.blocksFun j - 1) = q - c.length := by
  have h1 : ∀ j : Fin c.length, (c.blocksFun j - 1) + 1 = c.blocksFun j := fun j ↦
    Nat.sub_add_cancel (c.one_le_blocksFun j)
  have hsum : (∑ j : Fin c.length, (c.blocksFun j - 1)) + c.length = q := by
    calc (∑ j : Fin c.length, (c.blocksFun j - 1)) + c.length
        = ∑ j : Fin c.length, ((c.blocksFun j - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ = ∑ j : Fin c.length, c.blocksFun j := Finset.sum_congr rfl fun j _ ↦ h1 j
      _ = q := c.sum_blocksFun
  omega

/-- Scaling `L k ↦ s ^ (k - 1) • L k` scales `compTerm L c` by `s ^ (q - c.length)`. -/
theorem compTerm_scale (L : ℕ → A) (s : ℝ) {q : ℕ} (c : Composition q) :
    compTerm (fun k ↦ s ^ (k - 1) • L k) c = s ^ (q - c.length) • compTerm L c := by
  unfold compTerm
  rw [list_prod_ofFn_smul, Finset.prod_pow_eq_pow_sum, sum_blocksFun_sub_one, smul_comm]

/-- For `c = Composition.ones q`, `compTerm L (Composition.ones q) = (q!)⁻¹ • L 1 ^ q`. -/
theorem compTerm_ones (L : ℕ → A) (q : ℕ) :
    compTerm L (Composition.ones q) = ((q ! : ℝ)⁻¹) • L 1 ^ q := by
  unfold compTerm
  have hlen : (Composition.ones q).length = q := Composition.ones_length q
  have hlist : (List.ofFn fun j : Fin (Composition.ones q).length ↦
      L ((Composition.ones q).blocksFun j)) = List.replicate q (L 1) := by
    refine List.ext_getElem ?_ ?_
    · simp [hlen]
    · intro i h1 h2
      simp [Composition.ones_blocksFun]
  rw [hlist, List.prod_replicate, hlen]

/-- Taylor coefficient of `exp ∘ L` at `0` for any `L : ℝ → A` analytic at `0` with `L 0 = 0`. -/
theorem pfCoeff_exp_comp {L : ℝ → A} (hL : AnalyticAt ℝ L 0) (hL0 : L 0 = 0) (q : ℕ) :
    pfCoeff (fun t : ℝ ↦ NormedSpace.exp (L t)) q =
      ∑ c : Composition q, compTerm (pfCoeff L) c := by
  obtain ⟨p, hp⟩ := hL
  have hexp : HasFPowerSeriesAt (NormedSpace.exp : A → A) (NormedSpace.expSeries ℝ A) (L 0) := by
    rw [hL0]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  have hcomp : HasFPowerSeriesAt (NormedSpace.exp ∘ L) ((NormedSpace.expSeries ℝ A).comp p) 0 :=
    hexp.comp hp
  rw [show (fun t : ℝ ↦ NormedSpace.exp (L t)) = NormedSpace.exp ∘ L from rfl,
    pfCoeff_eq_coeff hcomp q, FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [FormalMultilinearSeries.compAlongComposition_apply, NormedSpace.expSeries_eq_ofScalars]
  unfold compTerm
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  change p (c.blocksFun j) (1 : Fin (c.blocksFun j) → ℝ) = pfCoeff L (c.blocksFun j)
  exact (pfCoeff_eq_coeff hp (c.blocksFun j)).symm

/-- Exact Taylor coefficient of `timeEvolution H` at `0`: `(q!)⁻¹ • (-i H)^q`. -/
theorem pfCoeff_timeEvolution (H : A) (q : ℕ) :
    pfCoeff (timeEvolution H) q = ((q ! : ℝ)⁻¹) • (-(Complex.I • H)) ^ q := by
  let u : ℝ →L[ℝ] A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (-(Complex.I • H))
  have hcomp : HasFPowerSeriesAt (NormedSpace.exp ∘ u)
      ((NormedSpace.expSeries ℝ A).compContinuousLinearMap u) 0 := by
    have hexp : HasFPowerSeriesAt (NormedSpace.exp : A → A) (NormedSpace.expSeries ℝ A) (u 0) := by
      simpa [u] using (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A))
    exact hexp.compContinuousLinearMap
  have hfun : (NormedSpace.exp ∘ u) = timeEvolution H := by
    ext t
    rw [Function.comp_apply, timeEvolution_eq]
    rfl
  rw [← hfun, pfCoeff_eq_coeff hcomp q, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.compContinuousLinearMap_apply]
  have hvec : (u ∘ (1 : Fin q → ℝ)) = fun _ : Fin q ↦ -(Complex.I • H) := by
    ext; simp [u]
  rw [hvec, NormedSpace.expSeries_apply_eq]

/-- Master composition scaling theorem: for `L : ℝ → A` analytic at `0` with `L 0 = 0`,
`L_1 = -i H`, and `L_k = 0` for `2 ≤ k ≤ α` (`α ≥ 1`), the `q`-th Taylor coefficient (`q ≥ 1`)
of `t ↦ exp (s⁻¹ • L (s * t))` (for `s ≠ 0`) equals
`pfCoeff (timeEvolution H) q + ∑ p ∈ Ico α q, s ^ p • errorCoeffD (pfCoeff L) q p`. -/
theorem pfCoeff_exp_scaled_generator {H : A} {α : ℕ} (hα : 1 ≤ α) {L : ℝ → A}
    (hL : AnalyticAt ℝ L 0) (hL0 : L 0 = 0)
    (hL1 : pfCoeff L 1 = -(Complex.I • H))
    (hLvan : ∀ k, 2 ≤ k → k ≤ α → pfCoeff L k = 0)
    {s : ℝ} (hs : s ≠ 0) {q : ℕ} (hq : 1 ≤ q) :
    pfCoeff (fun t : ℝ ↦ NormedSpace.exp (s⁻¹ • L (s * t))) q =
      pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q, s ^ p • errorCoeffD (pfCoeff L) q p := by
  let Ls : ℝ → A := fun t ↦ s⁻¹ • L (s * t)
  have hLs_an : AnalyticAt ℝ Ls 0 := by
    have hmul : AnalyticAt ℝ (fun t : ℝ ↦ s * t) 0 :=
      (s • ContinuousLinearMap.id ℝ ℝ).analyticAt 0
    have hLcomp : AnalyticAt ℝ (fun t : ℝ ↦ L (s * t)) 0 :=
      (by simpa using hL : AnalyticAt ℝ L (s * 0)).comp hmul
    exact hLcomp.const_smul
  have hLs0 : Ls 0 = 0 := by simp [Ls, hL0]
  have hLs_coeff : ∀ k : ℕ, 1 ≤ k → pfCoeff Ls k = s ^ (k - 1) • pfCoeff L k := by
    intro k hk
    have hLcomp : AnalyticAt ℝ (fun t : ℝ ↦ L (s * t)) 0 :=
      (by simpa using hL : AnalyticAt ℝ L (s * 0)).comp
        ((s • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
    have h1 := pfCoeff_const_smul hLcomp s⁻¹ k
    have h2 := pfCoeff_comp_mul hL s k
    change pfCoeff (fun t : ℝ ↦ s⁻¹ • L (s * t)) k = _
    rw [h1, h2, smul_smul]
    congr 1
    cases k with
    | zero => omega
    | succ m =>
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hs, one_mul, Nat.add_sub_cancel]
  rw [pfCoeff_exp_comp hLs_an hLs0 q]
  have hterm_eq : ∀ c : Composition q,
      compTerm (pfCoeff Ls) c = s ^ (q - c.length) • compTerm (pfCoeff L) c := by
    intro c
    have hcongr : compTerm (pfCoeff Ls) c = compTerm (fun k ↦ s ^ (k - 1) • pfCoeff L k) c := by
      unfold compTerm
      congr 1
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext j
      exact hLs_coeff (c.blocksFun j) (c.one_le_blocksFun j)
    rw [hcongr, compTerm_scale]
  simp_rw [hterm_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.ones q))]
  have hones : s ^ (q - (Composition.ones q).length) • compTerm (pfCoeff L) (Composition.ones q) =
      pfCoeff (timeEvolution H) q := by
    rw [Composition.ones_length, Nat.sub_self, pow_zero, one_smul, compTerm_ones, hL1,
      pfCoeff_timeEvolution]
  rw [hones]
  congr 1
  have hvan_small : ∀ c : Composition q, c ≠ Composition.ones q → q - c.length < α →
      compTerm (pfCoeff L) c = 0 := by
    intro c hcne hp_lt
    obtain ⟨b, hb_mem, hb_gt⟩ := Composition.ne_ones_iff.mp hcne
    rw [List.mem_iff_getElem] at hb_mem
    obtain ⟨idx, hidx, rfl⟩ := hb_mem
    let j0 : Fin c.length := ⟨idx, hidx⟩
    have hj0_gt : 1 < c.blocksFun j0 := hb_gt
    have hj0_le : c.blocksFun j0 - 1 ≤ q - c.length := by
      rw [← sum_blocksFun_sub_one]
      exact Finset.single_le_sum (f := fun j : Fin c.length ↦ c.blocksFun j - 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
    have hLj0 : pfCoeff L (c.blocksFun j0) = 0 := hLvan _ (by omega) (by omega)
    unfold compTerm
    have hprod_zero : (List.ofFn fun j : Fin c.length ↦ pfCoeff L (c.blocksFun j)).prod = 0 := by
      refine List.prod_eq_zero ?_
      rw [List.mem_ofFn]
      exact ⟨j0, hLj0⟩
    rw [hprod_zero, smul_zero]
  have hrhs : ∑ p ∈ Finset.Ico α q, s ^ p • errorCoeffD (pfCoeff L) q p =
      ∑ p ∈ Finset.Ico α q,
        ∑ c ∈ Finset.univ.filter (fun c : Composition q ↦ q - c.length = p),
          s ^ (q - c.length) • compTerm (pfCoeff L) c := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [errorCoeffD, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [(Finset.mem_filter.mp hc).2]
  rw [hrhs]
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_subset ?_ ?_
    · intro c hc
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ,
        true_and] at hc
      rcases hc with ⟨p, ⟨hαp, _⟩, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c⟩
      intro heq
      rw [heq, Composition.ones_length, Nat.sub_self] at hαp
      omega
    · intro c hc hnot
      have hcne : c ≠ Composition.ones q := (Finset.mem_erase.mp hc).1
      have hpos : 0 < c.length := c.length_pos_of_pos hq
      have hltq : q - c.length < q := by omega
      have hltα : q - c.length < α := by
        by_contra hge
        push Not at hge
        apply hnot
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨q - c.length, ⟨hge, hltq⟩, rfl⟩
      rw [hvan_small c hcne hltα, smul_zero]
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)

/-- Decomposition of `D_{q, p}` into the `(l, l')`-graded terms `C^{(q)}_{l, l'}`
(Appendix A.1, Eq. `eq:c_func` and Eq. `eq:e_q_to_e_nq`). -/
theorem errorCoeffD_eq_sum_cFunc (L : ℕ → A) {q p : ℕ} (hp : 1 ≤ p) :
    errorCoeffD L q p =
      ∑ l ∈ Finset.range (q + 1), ∑ l' ∈ Finset.Icc 1 q,
        if q - (l + l') = p then cFunc L q l l' else 0 := by
  unfold errorCoeffD cFunc
  -- Reindex the double sum over pairs `(l, l')` with `q - (l + l') = p`.
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (q + 1) ×ˢ Finset.Icc 1 q).filter fun x ↦ q - (x.1 + x.2) = p
  have hdouble :
      (∑ l ∈ Finset.range (q + 1), ∑ l' ∈ Finset.Icc 1 q,
        if q - (l + l') = p then
          ∑ c ∈ Finset.univ.filter
            (fun c : Composition q ↦ unitBlockCount c = l ∧ errorBlockCount c = l'),
            compTerm L c
        else 0) =
      ∑ x ∈ S,
        ∑ c ∈ Finset.univ.filter
          (fun c : Composition q ↦ unitBlockCount c = x.1 ∧ errorBlockCount c = x.2),
          compTerm L c := by
    rw [← Finset.sum_product']
    simp only [S, Finset.sum_filter]
  rw [hdouble, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
      Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    constructor
    · intro hpc
      refine ⟨(unitBlockCount c, errorBlockCount c), ?_, ⟨rfl, rfl⟩⟩
      have hlen : unitBlockCount c + errorBlockCount c = c.length :=
        unitBlockCount_add_errorBlockCount c
      have hcle : c.length ≤ q := c.length_le
      have hcne : c ≠ Composition.ones q := by
        intro heq
        rw [heq, Composition.ones_length, Nat.sub_self] at hpc
        omega
      have herr_pos : 1 ≤ errorBlockCount c := by
        obtain ⟨b, hb_mem, hb_gt⟩ := Composition.ne_ones_iff.mp hcne
        rw [List.mem_iff_getElem] at hb_mem
        obtain ⟨idx, hidx, rfl⟩ := hb_mem
        have hmem : (⟨idx, hidx⟩ : Fin c.length) ∈
            Finset.univ.filter (fun j : Fin c.length ↦ 1 < c.blocksFun j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb_gt
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      refine ⟨⟨by omega, ⟨herr_pos, by omega⟩⟩, ?_⟩
      rw [hlen]
      exact hpc
    · rintro ⟨⟨l, l'⟩, ⟨_, hsub⟩, ⟨hl, hl'⟩⟩
      rw [← unitBlockCount_add_errorBlockCount c, hl, hl']
      exact hsub
  · intro x _ y _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact hne (Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2))

/-- For a symmetric generator (`L_k = 0` for all even `k`), every odd-`p` error operator
`D_{q, p}` vanishes identically (Appendix A.1, line 294). -/
theorem errorCoeffD_odd_eq_zero {L : ℕ → A} (hEven : ∀ k, Even k → L k = 0)
    {q p : ℕ} (hp : Odd p) :
    errorCoeffD L q p = 0 := by
  unfold errorCoeffD
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hpc : q - c.length = p := (Finset.mem_filter.mp hc).2
  have hex_even : ∃ j : Fin c.length, Even (c.blocksFun j) := by
    by_contra hall
    push Not at hall
    have hall_even : ∀ j : Fin c.length, Even (c.blocksFun j - 1) := by
      intro j
      rcases hall j with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hsum_even : Even (∑ j : Fin c.length, (c.blocksFun j - 1)) := by
      have : ∀ (s : Finset (Fin c.length)), Even (∑ j ∈ s, (c.blocksFun j - 1)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hall_even a).add ih
      exact this Finset.univ
    rw [sum_blocksFun_sub_one, hpc] at hsum_even
    exact (Nat.not_even_iff_odd.mpr hp) hsum_even
  rcases hex_even with ⟨j0, hj0⟩
  unfold compTerm
  have hprod_zero : (List.ofFn fun j : Fin c.length ↦ L (c.blocksFun j)).prod = 0 := by
    refine List.prod_eq_zero ?_
    rw [List.mem_ofFn]
    exact ⟨j0, hEven _ hj0⟩
  rw [hprod_zero, smul_zero]

/-! ### Explicit low-order `C^{(q)}_{l, l'}` formulas (Appendix A.1, line 265) -/

/-- `C^{(q)}_{0, 1} = i E^{(0)}_q` for `q ≥ 2` (Appendix A.1, line 265). -/
theorem cFunc_zero_one (L : ℕ → A) {q : ℕ} (hq : 2 ≤ q) :
    cFunc L q 0 1 = L q := by
  unfold cFunc
  have hq_pos : 0 < q := by omega
  let c0 : Composition q := Composition.single q hq_pos
  have hc0_mem : c0 ∈ Finset.univ.filter
      (fun c : Composition q ↦ unitBlockCount c = 0 ∧ errorBlockCount c = 1) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · unfold unitBlockCount
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_)
      have hblk : c0.blocksFun j = q := by
        change (Composition.single q hq_pos).blocks[j.val] = q
        simp [Composition.single_blocks]
      rw [hblk]; omega
    · unfold errorBlockCount
      have hlen : c0.length = 1 := Composition.single_length hq_pos
      have hfilt : (Finset.univ.filter fun j : Fin c0.length ↦ 1 < c0.blocksFun j) = Finset.univ :=
        Finset.filter_true_of_mem fun j _ ↦ by
          have hblk : c0.blocksFun j = q := by
            change (Composition.single q hq_pos).blocks[j.val] = q
            simp [Composition.single_blocks]
          rw [hblk]; omega
      rw [hfilt, Finset.card_univ, Fintype.card_fin, hlen]
  rw [Finset.sum_eq_single c0]
  · unfold compTerm
    have hlen : c0.length = 1 := Composition.single_length hq_pos
    have hlist : (List.ofFn fun j : Fin c0.length ↦ L (c0.blocksFun j)) = [L q] := by
      refine List.ext_getElem ?_ ?_
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_singleton]
        change L ((Composition.single q hq_pos).blocks[i]) = L q
        simp [Composition.single_blocks]
    rw [hlist, hlen]
    simp
  · intro c hc hne
    exfalso
    have hc' := (Finset.mem_filter.mp hc).2
    have hlen : c.length = 1 := by
      have := unitBlockCount_add_errorBlockCount c
      omega
    apply hne
    refine Composition.ext ?_
    have hblocks_len : c.blocks.length = 1 := hlen
    have hblocks_sum : c.blocks.sum = q := c.blocks_sum
    rcases List.length_eq_one_iff.mp hblocks_len with ⟨a, ha⟩
    rw [ha, List.sum_singleton] at hblocks_sum
    rw [ha, hblocks_sum, Composition.single_blocks]
  · intro hnot
    exact absurd hc0_mem hnot

/-- `C^{(q)}_{1, 1} = (1 / 2) • (L_1 * L_{q-1} + L_{q-1} * L_1)`; for `L_1 = -i H` and
`L_{q-1} = i E^{(0)}_{q-1}`, this equals `-(1 / 2) • [H, E^{(0)}_{q-1}] + H * E^{(0)}_{q-1}`
(Appendix A.1, line 265). -/
theorem cFunc_one_one (L : ℕ → A) {q : ℕ} (hq : 3 ≤ q) :
    cFunc L q 1 1 = ((2 : ℝ)⁻¹) • (L 1 * L (q - 1) + L (q - 1) * L 1) := by
  unfold cFunc
  let c₁ : Composition q := ⟨[1, q - 1], by intro x hx; simp at hx; omega, by simp; omega⟩
  let c₂ : Composition q := ⟨[q - 1, 1], by intro x hx; simp at hx; omega, by simp; omega⟩
  have hne : c₁ ≠ c₂ := by
    intro h
    have hblk := congrArg Composition.blocks h
    simp only [c₁, c₂, List.cons.injEq] at hblk
    omega
  have hfilt_eq : Finset.univ.filter
      (fun c : Composition q ↦ unitBlockCount c = 1 ∧ errorBlockCount c = 1) = {c₁, c₂} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hlen : c.blocks.length = 2 := by
        have := unitBlockCount_add_errorBlockCount c
        change c.length = 2
        omega
      rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
      have hsum : a + b = q := by
        have := c.blocks_sum
        rw [hab] at this
        simpa using this
      by_cases ha1 : a = 1
      · left
        refine Composition.ext ?_
        rw [hab, ha1]
        change [1, b] = [1, q - 1]
        have hb : b = q - 1 := by omega
        rw [hb]
      · by_cases hb1 : b = 1
        · right
          refine Composition.ext ?_
          rw [hab, hb1]
          change [a, 1] = [q - 1, 1]
          have ha : a = q - 1 := by omega
          rw [ha]
        · exfalso
          have h0 : unitBlockCount c = 0 := by
            unfold unitBlockCount
            refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_)
            have hmem : c.blocksFun j ∈ c.blocks := List.getElem_mem _
            rw [hab] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> assumption
          omega
    · rintro (rfl | rfl)
      · have hlen1 : c₁.length = 2 := rfl
        constructor
        · unfold unitBlockCount
          have : (Finset.univ.filter fun j : Fin c₁.length ↦ c₁.blocksFun j = 1) =
              {⟨0, by rw [hlen1]; norm_num⟩} := by
            ext ⟨j, hj⟩
            have hj2 : j < 2 := hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.mk.injEq]
            interval_cases j
            · simp [c₁, Composition.blocksFun]
            · simp [c₁, Composition.blocksFun]; omega
          rw [this, Finset.card_singleton]
        · unfold errorBlockCount
          have : (Finset.univ.filter fun j : Fin c₁.length ↦ 1 < c₁.blocksFun j) =
              {⟨1, by rw [hlen1]; norm_num⟩} := by
            ext ⟨j, hj⟩
            have hj2 : j < 2 := hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.mk.injEq]
            interval_cases j
            · simp [c₁, Composition.blocksFun]
            · simp [c₁, Composition.blocksFun]; omega
          rw [this, Finset.card_singleton]
      · have hlen2 : c₂.length = 2 := rfl
        constructor
        · unfold unitBlockCount
          have : (Finset.univ.filter fun j : Fin c₂.length ↦ c₂.blocksFun j = 1) =
              {⟨1, by rw [hlen2]; norm_num⟩} := by
            ext ⟨j, hj⟩
            have hj2 : j < 2 := hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.mk.injEq]
            interval_cases j
            · simp [c₂, Composition.blocksFun]; omega
            · simp [c₂, Composition.blocksFun]
          rw [this, Finset.card_singleton]
        · unfold errorBlockCount
          have : (Finset.univ.filter fun j : Fin c₂.length ↦ 1 < c₂.blocksFun j) =
              {⟨0, by rw [hlen2]; norm_num⟩} := by
            ext ⟨j, hj⟩
            have hj2 : j < 2 := hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.mk.injEq]
            interval_cases j
            · simp [c₂, Composition.blocksFun]; omega
            · simp [c₂, Composition.blocksFun]
          rw [this, Finset.card_singleton]
  rw [hfilt_eq, Finset.sum_pair hne]
  have hc₁ : compTerm L c₁ = ((2 : ℝ)⁻¹) • (L 1 * L (q - 1)) := by
    unfold compTerm
    have hlen : c₁.length = 2 := rfl
    have hlist : (List.ofFn fun j : Fin c₁.length ↦ L (c₁.blocksFun j)) = [L 1, L (q - 1)] := by
      refine List.ext_getElem ?_ ?_
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        have hi : i < 2 := by simpa [hlen] using hi1
        interval_cases i <;> rfl
    rw [hlist, hlen]
    norm_num
  have hc₂ : compTerm L c₂ = ((2 : ℝ)⁻¹) • (L (q - 1) * L 1) := by
    unfold compTerm
    have hlen : c₂.length = 2 := rfl
    have hlist : (List.ofFn fun j : Fin c₂.length ↦ L (c₂.blocksFun j)) = [L (q - 1), L 1] := by
      refine List.ext_getElem ?_ ?_
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        have hi : i < 2 := by simpa [hlen] using hi1
        interval_cases i <;> rfl
    rw [hlist, hlen]
    norm_num
  rw [hc₁, hc₂, smul_add]

/-- Commutator form of `C^{(q)}_{1, 1}` when `L_1 = -i H` and `L_{q-1} = i E`:
`C^{(q)}_{1, 1} = -(1 / 2) • (H * E - E * H) + H * E` (Appendix A.1, line 265). -/
theorem cFunc_one_one_commutator (L : ℕ → A) {H E : A} {q : ℕ} (hq : 3 ≤ q)
    (h1 : L 1 = -(Complex.I • H)) (hq1 : L (q - 1) = Complex.I • E) :
    cFunc L q 1 1 = (-(2 : ℝ)⁻¹) • (H * E - E * H) + H * E := by
  rw [cFunc_one_one L hq, h1, hq1]
  have hHE : (-(Complex.I • H)) * (Complex.I • E) = H * E := by
    rw [neg_mul, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hEH : (Complex.I • E) * (-(Complex.I • H)) = E * H := by
    rw [mul_neg, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [hHE, hEH, smul_add, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  module

/-- Helper characterizing compositions of `q` with `unitBlockCount = 0` and
`errorBlockCount = 2`. -/
private lemma blocks_of_unitBlockCount_zero_errorBlockCount_two {q : ℕ} {c : Composition q}
    (h0 : unitBlockCount c = 0) (h2 : errorBlockCount c = 2) :
    ∃ a b, c.blocks = [a, b] ∧ a + b = q ∧ 2 ≤ a ∧ 2 ≤ b := by
  have hlen : c.blocks.length = 2 := by
    have := unitBlockCount_add_errorBlockCount c
    change c.length = 2
    omega
  rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
  have hsum : a + b = q := by
    have := c.blocks_sum
    rw [hab] at this
    simpa using this
  have hne1 : ∀ x ∈ c.blocks, x ≠ 1 := by
    intro x hx hx1
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨idx, hidx, rfl⟩
    have hmem : (⟨idx, hidx⟩ : Fin c.length) ∈
        Finset.univ.filter (fun j : Fin c.length ↦ c.blocksFun j = 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx1
    have hpos : 0 < unitBlockCount c := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have ha_pos : 1 ≤ a := c.blocks_pos (hab ▸ List.mem_cons_self)
  have hb_pos : 1 ≤ b := c.blocks_pos (hab ▸ List.mem_cons_of_mem a List.mem_cons_self)
  have ha_ne : a ≠ 1 := hne1 a (hab ▸ List.mem_cons_self)
  have hb_ne : b ≠ 1 := hne1 b (hab ▸ List.mem_cons_of_mem a List.mem_cons_self)
  exact ⟨a, b, hab, hsum, by omega, by omega⟩

/-- `C^{(q)}_{0, 2} = (1 / 2) • ∑_{q'=2}^{q-2} L_{q'} * L_{q - q'}` (Appendix A.1, line 265). -/
theorem cFunc_zero_two (L : ℕ → A) {q : ℕ} :
    cFunc L q 0 2 =
      ((2 : ℝ)⁻¹) • ∑ q' ∈ Finset.Icc 2 (q - 2), L q' * L (q - q') := by
  unfold cFunc
  let f : (q' : ℕ) → q' ∈ Finset.Icc 2 (q - 2) → Composition q := fun q' hq' ↦
    ⟨[q', q - q'], by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hmem := Finset.mem_Icc.mp hq'
      rcases hx with rfl | rfl <;> omega,
      by
        have hmem := Finset.mem_Icc.mp hq'
        simp only [List.sum_cons, List.sum_nil, add_zero]
        omega⟩
  have hsum : ∑ c ∈ Finset.univ.filter
        (fun c : Composition q ↦ unitBlockCount c = 0 ∧ errorBlockCount c = 2),
        compTerm L c =
      ∑ q' ∈ Finset.Icc 2 (q - 2), ((2 : ℝ)⁻¹) • (L q' * L (q - q')) := by
    symm
    refine Finset.sum_nbij' (fun q' ↦ if h : q' ∈ Finset.Icc 2 (q - 2) then f q' h
      else Composition.ones q)
      (fun c ↦ c.blocks.headD 0) ?_ ?_ ?_ ?_ ?_
    · intro q' hq'
      simp only [hq', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem := Finset.mem_Icc.mp hq'
      constructor
      · unfold unitBlockCount
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_)
        rcases j with ⟨jv, hjv⟩
        have hj2 : jv < 2 := hjv
        interval_cases jv <;> simp [f, Composition.blocksFun] <;> omega
      · unfold errorBlockCount
        have hfilt : (Finset.univ.filter fun j : Fin (f q' hq').length ↦
            1 < (f q' hq').blocksFun j) = Finset.univ := by
          refine Finset.filter_true_of_mem fun j _ ↦ ?_
          rcases j with ⟨jv, hjv⟩
          have hj2 : jv < 2 := hjv
          interval_cases jv <;> simp [f, Composition.blocksFun] <;> omega
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
        rfl
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      obtain ⟨a, b, hab, hsum, ha2, hb2⟩ :=
        blocks_of_unitBlockCount_zero_errorBlockCount_two hc'.1 hc'.2
      rw [hab, List.headD_cons, Finset.mem_Icc]
      omega
    · intro q' hq'
      simp only [hq', ↓reduceDIte]
      rfl
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      obtain ⟨a, b, hab, hsum, ha2, hb2⟩ :=
        blocks_of_unitBlockCount_zero_errorBlockCount_two hc'.1 hc'.2
      have ha_mem : c.blocks.headD 0 ∈ Finset.Icc 2 (q - 2) := by
        rw [hab, List.headD_cons, Finset.mem_Icc]
        omega
      simp only [ha_mem, ↓reduceDIte]
      refine Composition.ext ?_
      change [c.blocks.headD 0, q - c.blocks.headD 0] = c.blocks
      rw [hab, List.headD_cons]
      have hba : q - a = b := by omega
      rw [hba]
    · intro q' hq'
      simp only [hq', ↓reduceDIte]
      unfold compTerm
      have hlen : (f q' hq').length = 2 := rfl
      have hlist : (List.ofFn fun j : Fin (f q' hq').length ↦ L ((f q' hq').blocksFun j)) =
          [L q', L (q - q')] := by
        refine List.ext_getElem ?_ ?_
        · simp [hlen]
        · intro i hi1 hi2
          simp only [List.getElem_ofFn]
          have hi : i < 2 := by simpa [hlen] using hi1
          interval_cases i <;> rfl
      rw [hlist, hlen]
      norm_num
  rw [hsum, Finset.smul_sum]

end CompositionExpansion

section GeneratorLog

variable {A : Type*} [CStarAlgebra A]

/-- Local generator logarithm `L(t) = log (T(t))` of a product formula `T`
(Appendix A.1, line 251). -/
def generatorLog (T : ℝ → A) (t : ℝ) : A :=
  NormedSpace.log (T t)

/-- The `q`-th Taylor coefficient `L_q` of `generatorLog T` at `0`. -/
def logCoeff (T : ℝ → A) (q : ℕ) : A :=
  pfCoeff (generatorLog T) q

/-- The `q`-th Hermitian error generator `E^{(0)}_q = -i L_q` (Appendix A.1, line 251). -/
def errorOp0 (T : ℝ → A) (q : ℕ) : A :=
  (-Complex.I) • logCoeff T q

/-- Recovery of `L_q = i E^{(0)}_q`. -/
theorem logCoeff_eq_I_smul_errorOp0 (T : ℝ → A) (q : ℕ) :
    logCoeff T q = Complex.I • errorOp0 T q := by
  unfold errorOp0
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- For any product formula `T`, `generatorLog T` is real-analytic at `0`. -/
theorem generatorLog_analyticAt {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) : AnalyticAt ℝ (generatorLog T) 0 := by
  have hlog : AnalyticAt ℝ (NormedSpace.log : A → A) (T 0) := by
    rw [hT.apply_zero]
    exact NormedSpace.analyticAt_log_one ℝ A
  exact AnalyticAt.comp (g := NormedSpace.log) (f := T) hlog hT.analyticAt_zero

/-- At `t = 0`, `generatorLog T 0 = 0`. -/
theorem generatorLog_zero {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) : generatorLog T 0 = 0 := by
  simp [generatorLog, hT.apply_zero]

/-- Near `t = 0`, `exp (generatorLog T t) = T t` (Appendix A.1, line 251). -/
theorem eventually_exp_generatorLog {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), NormedSpace.exp (generatorLog T t) = T t := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hcont : Tendsto T (𝓝 (0 : ℝ)) (𝓝 (1 : A)) := by
    simpa only [hT.apply_zero] using hT.analyticAt_zero.continuousAt.tendsto
  exact hcont.eventually (NormedSpace.eventually_exp_log A)

/-- Near `t = 0`, `generatorLog T t` is skew-adjoint (`(L(t))† = -L(t)`), reflecting unitarity
of `T(t)`. -/
theorem eventually_star_generatorLog {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), star (generatorLog T t) = -generatorLog T t := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hexp := eventually_exp_generatorLog hT
  have hLcont : Tendsto (fun t : ℝ ↦ -generatorLog T t) (𝓝 (0 : ℝ)) (𝓝 (0 : A)) := by
    have h1 := (generatorLog_analyticAt hT).continuousAt.tendsto
    rw [generatorLog_zero hT] at h1
    simpa using h1.neg
  have hlogexp := hLcont.eventually (NormedSpace.eventually_log_exp A)
  filter_upwards [hexp, hlogexp] with t ht hle
  have hu := hT.mem_unitary t
  rw [Unitary.mem_iff] at hu
  -- Since `exp (L t) = T t`, `exp (-L t)` is the inverse of `T t`, hence equals `star (T t)`.
  have hinv : NormedSpace.exp (-generatorLog T t) * T t = 1 := by
    rw [← ht, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  have hstar_eq : star (T t) = NormedSpace.exp (-generatorLog T t) := by
    calc star (T t) = 1 * star (T t) := (one_mul _).symm
      _ = (NormedSpace.exp (-generatorLog T t) * T t) * star (T t) := by rw [hinv]
      _ = NormedSpace.exp (-generatorLog T t) * (T t * star (T t)) := mul_assoc _ _ _
      _ = NormedSpace.exp (-generatorLog T t) := by rw [hu.2, mul_one]
  calc star (generatorLog T t) = NormedSpace.log (star (T t)) := by
        simp [generatorLog, NormedSpace.star_log]
    _ = NormedSpace.log (NormedSpace.exp (-generatorLog T t)) := by rw [hstar_eq]
    _ = -generatorLog T t := hle

/-- Every error operator `E^{(0)}_q` is self-adjoint (Hermitian) (Appendix A.1, line 254). -/
theorem errorOp0_isSelfAdjoint {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) (q : ℕ) : IsSelfAdjoint (errorOp0 T q) := by
  have hL := generatorLog_analyticAt hT
  have hstar_coeff : star (logCoeff T q) = -logCoeff T q := by
    have h1 : pfCoeff (fun t ↦ star (generatorLog T t)) q = star (logCoeff T q) :=
      pfCoeff_clm_comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap hL q
    have h2 : pfCoeff (fun t ↦ -generatorLog T t) q = -logCoeff T q := by
      have hneg := pfCoeff_const_smul hL (-1 : ℝ) q
      change pfCoeff (fun t ↦ (-1 : ℝ) • generatorLog T t) q = (-1 : ℝ) • logCoeff T q at hneg
      simpa only [neg_one_smul] using hneg
    rw [← h1, ← h2]
    exact pfCoeff_congr (eventually_star_generatorLog hT) q
  rw [IsSelfAdjoint, errorOp0, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    hstar_coeff, smul_neg, neg_smul]

/-- Near `t = 0`, `generatorLog T t - (-i t H) = O(t^(α + 1))`. -/
theorem generatorLog_sub_isBigO {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) :
    (fun t : ℝ ↦ generatorLog T t - t • (-(Complex.I • H))) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (α + 1) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hlog_fps : HasFPowerSeriesAt (NormedSpace.log : A → A) (NormedSpace.logSeries ℝ A) 1 :=
    (NormedSpace.log_hasFPowerSeriesOnBall ℝ A).hasFPowerSeriesAt
  have hlip : (fun p : A × A ↦ NormedSpace.log p.1 - NormedSpace.log p.2) =O[𝓝 (1, 1)]
      fun p : A × A ↦ p.1 - p.2 := by
    have hdiff := hlog_fps.isBigO_image_sub_norm_mul_norm_sub
    have hlin : ∀ u : A, NormedSpace.logSeries ℝ A 1 (fun _ ↦ u) = u := by
      intro u
      simp
    have h1 : (fun p : A × A ↦ NormedSpace.log p.1 - NormedSpace.log p.2 - (p.1 - p.2)) =O[𝓝 (1, 1)]
        fun p : A × A ↦ p.1 - p.2 := by
      refine (hdiff.congr (fun p ↦ by simp [hlin]) fun _ ↦ rfl).trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds ((1, 1) : A × A) zero_lt_one] with p hp
      rw [Metric.mem_ball, dist_eq_norm] at hp
      rw [one_mul, norm_mul, norm_norm, norm_norm]
      calc ‖p - (1, 1)‖ * ‖p.1 - p.2‖ ≤ 1 * ‖p.1 - p.2‖ :=
            mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)
        _ = ‖p.1 - p.2‖ := one_mul _
    have hid : (fun p : A × A ↦ p.1 - p.2) =O[𝓝 (1, 1)] fun p : A × A ↦ p.1 - p.2 :=
      isBigO_refl _ _
    simpa using h1.add hid
  have hpair : Tendsto (fun t : ℝ ↦ (T t, timeEvolution H t)) (𝓝 (0 : ℝ)) (𝓝 (1, 1)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa only [hT.apply_zero] using hT.analyticAt_zero.continuousAt.tendsto
    · simpa only [timeEvolution_zero] using (timeEvolution_analyticAt H 0).continuousAt.tendsto
  have hcomp : (fun t : ℝ ↦ NormedSpace.log (T t) - NormedSpace.log (timeEvolution H t)) =O[𝓝 0]
      fun t : ℝ ↦ T t - timeEvolution H t :=
    hlip.comp_tendsto hpair
  have hlogU : ∀ᶠ t in 𝓝 (0 : ℝ), NormedSpace.log (timeEvolution H t) = t • (-(Complex.I • H)) := by
    have hlin_tendsto : Tendsto (fun t : ℝ ↦ t • (-(Complex.I • H))) (𝓝 (0 : ℝ)) (𝓝 (0 : A)) := by
      have hcont : Continuous (fun t : ℝ ↦ t • (-(Complex.I • H))) :=
        continuous_id.smul continuous_const
      simpa only [zero_smul] using hcont.tendsto (0 : ℝ)
    filter_upwards [hlin_tendsto.eventually (NormedSpace.eventually_log_exp A)] with t ht
    rw [timeEvolution_eq]
    exact ht
  have hev : (fun t : ℝ ↦ generatorLog T t - t • (-(Complex.I • H))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ NormedSpace.log (T t) - NormedSpace.log (timeEvolution H t) := by
    filter_upwards [hlogU] with t ht
    simp [generatorLog, ht]
  exact (hcomp.trans hT.isBigO_sub).congr' hev.symm EventuallyEq.rfl

private theorem pfCoeff_smul_id (v : A) (q : ℕ) :
    pfCoeff (fun t : ℝ ↦ t • v) q = if q = 1 then v else 0 := by
  let u : ℝ →L[ℝ] A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hfun : (fun t : ℝ ↦ t • v) = u := rfl
  rw [hfun, pfCoeff_eq_coeff (u.hasFPowerSeriesAt 0) q, FormalMultilinearSeries.coeff]
  rcases q with _ | _ | q
  · simp [u]
  · simp [u]
  · simp [u]

/-- The `0`-th Taylor coefficient of `generatorLog T` is `0`. -/
theorem logCoeff_zero {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) : logCoeff T 0 = 0 := by
  have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ t • (-(Complex.I • H))) 0 :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (-(Complex.I • H))).analyticAt 0
  have h := pfCoeff_eq_zero_of_isBigO_pow
    ((generatorLog_analyticAt hT).sub hlin_an) (generatorLog_sub_isBigO hT) 0 (Nat.succ_pos α)
  change pfCoeff (fun t : ℝ ↦ generatorLog T t - t • (-(Complex.I • H))) 0 = 0 at h
  rw [pfCoeff_sub (generatorLog_analyticAt hT) hlin_an 0, pfCoeff_smul_id] at h
  simpa [logCoeff] using h

/-- The `1`-st Taylor coefficient of `generatorLog T` is `-i H`. -/
theorem logCoeff_one {H : A} {α : ℕ} (hα : 1 ≤ α) {T : ℝ → A}
    (hT : IsProductFormula H α T) : logCoeff T 1 = -(Complex.I • H) := by
  have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ t • (-(Complex.I • H))) 0 :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (-(Complex.I • H))).analyticAt 0
  have h := pfCoeff_eq_zero_of_isBigO_pow
    ((generatorLog_analyticAt hT).sub hlin_an) (generatorLog_sub_isBigO hT) 1 (by omega)
  change pfCoeff (fun t : ℝ ↦ generatorLog T t - t • (-(Complex.I • H))) 1 = 0 at h
  rw [pfCoeff_sub (generatorLog_analyticAt hT) hlin_an 1, pfCoeff_smul_id] at h
  simp only [↓reduceIte] at h
  exact sub_eq_zero.mp h

/-- For an `α`-th order product formula, `logCoeff T q = 0` for all `2 ≤ q ≤ α`. -/
theorem logCoeff_eq_zero {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) {q : ℕ} (hq2 : 2 ≤ q) (hqα : q ≤ α) :
    logCoeff T q = 0 := by
  have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ t • (-(Complex.I • H))) 0 :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (-(Complex.I • H))).analyticAt 0
  have h := pfCoeff_eq_zero_of_isBigO_pow
    ((generatorLog_analyticAt hT).sub hlin_an) (generatorLog_sub_isBigO hT) q (by omega)
  change pfCoeff (fun t : ℝ ↦ generatorLog T t - t • (-(Complex.I • H))) q = 0 at h
  rw [pfCoeff_sub (generatorLog_analyticAt hT) hlin_an q, pfCoeff_smul_id] at h
  have hne : q ≠ 1 := by omega
  simpa [logCoeff, hne] using h

/-- For a symmetric product formula `T(-t)† = T(t)`, all even-index generator coefficients
vanish (`L_q = 0` and `E^{(0)}_q = 0` for even `q`) (Appendix A.1, line 294). -/
theorem logCoeff_even_eq_zero_of_isSymmetric {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) (hSym : IsSymmetricPF T) {q : ℕ} (hq : Even q) :
    logCoeff T q = 0 := by
  have hL := generatorLog_analyticAt hT
  have hodd_germ : ∀ᶠ t in 𝓝 (0 : ℝ), generatorLog T (-t) = -generatorLog T t := by
    filter_upwards [eventually_star_generatorLog hT] with t ht
    have hsym_t : star (T t) = T (-t) := by
      have := hSym.apply (-t)
      rw [dualChannel_apply, neg_neg] at this
      exact this
    calc generatorLog T (-t) = NormedSpace.log (star (T t)) := by rw [generatorLog, ← hsym_t]
      _ = star (generatorLog T t) := (NormedSpace.star_log (T t)).symm
      _ = -generatorLog T t := ht
  have h1 : pfCoeff (fun t ↦ generatorLog T (-t)) q = (-1 : ℝ) ^ q • logCoeff T q := by
    change pfCoeff (fun t ↦ generatorLog T (-t)) q = (-1 : ℝ) ^ q • pfCoeff (generatorLog T) q
    simpa only [neg_one_mul] using pfCoeff_comp_mul hL (-1) q
  have h2 : pfCoeff (fun t ↦ -generatorLog T t) q = -logCoeff T q := by
    change pfCoeff (fun t ↦ -generatorLog T t) q = -pfCoeff (generatorLog T) q
    simpa only [neg_one_smul] using pfCoeff_const_smul hL (-1 : ℝ) q
  have heq : (-1 : ℝ) ^ q • logCoeff T q = -logCoeff T q := by
    rw [← h1, ← h2]
    exact pfCoeff_congr hodd_germ q
  rw [hq.neg_one_pow, one_smul] at heq
  have htwo : (2 : ℝ) • logCoeff T q = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr heq
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Folding an analytic product formula is real-analytic at `0`. -/
theorem foldedPF_analyticAt {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) (n : ℕ) : AnalyticAt ℝ (foldedPF T n) 0 := by
  have heq : foldedPF T n = fun t : ℝ ↦ (T ((n : ℝ)⁻¹ * t)) ^ n := by
    ext t
    rw [foldedPF_eq, div_eq_inv_mul]
  rw [heq]
  have hmul : AnalyticAt ℝ (fun t : ℝ ↦ (n : ℝ)⁻¹ * t) 0 :=
    ((n : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ).analyticAt 0
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ T ((n : ℝ)⁻¹ * t)) 0 :=
    (by simpa using hT.analyticAt_zero : AnalyticAt ℝ T ((n : ℝ)⁻¹ * 0)).comp hmul
  exact hcomp.pow n

/-- Near `t = 0`, `T^n(t / n) = exp (n • L(t / n))` (Appendix A.1, Eq. `eq:e0_nq`). -/
theorem eventually_foldedPF_eq_exp_scaled {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      foldedPF T n t = NormedSpace.exp (((n : ℝ)⁻¹)⁻¹ • generatorLog T ((n : ℝ)⁻¹ * t)) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hdiv : Tendsto (fun t : ℝ ↦ (n : ℝ)⁻¹ * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (continuous_const_mul (n : ℝ)⁻¹).tendsto (0 : ℝ)
  filter_upwards [hdiv.eventually (eventually_exp_generatorLog hT)] with t ht
  have hn_inv : ((n : ℝ)⁻¹)⁻¹ = (n : ℝ) := inv_inv (n : ℝ)
  rw [hn_inv, Nat.cast_smul_eq_nsmul ℝ n, NormedSpace.exp_nsmul, ht, foldedPF_eq, div_eq_inv_mul]

/-- Near `t = 0`, `T̄^n(t / n) = exp ((-n) • L(-(t / n)))` (Appendix B.1, line 332). -/
theorem eventually_foldedPF_dualChannel_eq_exp_scaled {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      foldedPF (dualChannel T) n t =
        NormedSpace.exp ((-(n : ℝ)⁻¹)⁻¹ • generatorLog T ((-(n : ℝ)⁻¹) * t)) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hdiv : Tendsto (fun t : ℝ ↦ (-(n : ℝ)⁻¹) * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (continuous_const_mul (-(n : ℝ)⁻¹)).tendsto (0 : ℝ)
  filter_upwards [hdiv.eventually (eventually_exp_generatorLog hT),
    hdiv.eventually (eventually_star_generatorLog hT)] with t ht hstar
  have hn_inv : (-(n : ℝ)⁻¹)⁻¹ = -(n : ℝ) := by rw [inv_neg, inv_inv]
  rw [hn_inv, neg_smul, Nat.cast_smul_eq_nsmul ℝ n, ← smul_neg, NormedSpace.exp_nsmul,
    ← hstar, ← NormedSpace.star_exp, ht, foldedPF_eq, dualChannel_apply]
  have harg : -(t / (n : ℝ)) = -(n : ℝ)⁻¹ * t := by ring
  rw [harg]

/-- Taylor coefficient expansion of `T^n(t / n)` for `q ≥ 1` and `n ≥ 1`:
`E_{n; q} = ∑_{p=α}^{q-1} n^(-p) D_{q, p}` (Appendix A.1, Eq. `eq:e_q_to_e_nq`). -/
theorem foldedPF_pfCoeff_eq {H : A} {α : ℕ} (hα : 1 ≤ α) {T : ℝ → A}
    (hT : IsProductFormula H α T) {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) :
    pfCoeff (foldedPF T n) q =
      pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q, ((n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p := by
  have hs : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [pfCoeff_congr (eventually_foldedPF_eq_exp_scaled hT n) q]
  exact pfCoeff_exp_scaled_generator hα (generatorLog_analyticAt hT) (generatorLog_zero hT)
    (logCoeff_one hα hT) (fun k hk2 hkα ↦ logCoeff_eq_zero hT hk2 hkα) hs hq

/-- Taylor coefficient expansion of `T̄^n(t / n)` for `q ≥ 1` and `n ≥ 1`:
`Ē_{n; q} = ∑_{p=α}^{q-1} (-1)^p n^(-p) D_{q, p}` (Appendix B.1, line 337). -/
theorem foldedPF_dualChannel_pfCoeff_eq {H : A} {α : ℕ} (hα : 1 ≤ α) {T : ℝ → A}
    (hT : IsProductFormula H α T) {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) :
    pfCoeff (foldedPF (dualChannel T) n) q =
      pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q, (-(n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p := by
  have hs : -(n : ℝ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  rw [pfCoeff_congr (eventually_foldedPF_dualChannel_eq_exp_scaled hT n) q]
  exact pfCoeff_exp_scaled_generator hα (generatorLog_analyticAt hT) (generatorLog_zero hT)
    (logCoeff_one hα hT) (fun k hk2 hkα ↦ logCoeff_eq_zero hT hk2 hkα) hs hq

/-- At `q = 0`, `foldedPF T n` has Taylor coefficient `1`. -/
theorem foldedPF_pfCoeff_zero {H : A} {α : ℕ} {T : ℝ → A}
    (hT : IsProductFormula H α T) (n : ℕ) :
    pfCoeff (foldedPF T n) 0 = 1 := by
  obtain ⟨p, hp⟩ := foldedPF_analyticAt hT n
  rw [pfCoeff_eq_coeff hp 0, FormalMultilinearSeries.coeff, hp.coeff_zero, foldedPF_eq, zero_div,
    hT.apply_zero, one_pow]

/-- Averaged dual-channel Taylor coefficient for `q ≥ 1`: all odd-`p` terms cancel
(Appendix B.1, line 341). -/
theorem avg_foldedPF_pfCoeff_eq {H : A} {α : ℕ} (hα : 1 ≤ α) (hH : IsSelfAdjoint H)
    {T : ℝ → A} (hT : IsProductFormula H α T) {n : ℕ} (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) :
    pfCoeff (fun t ↦ (1 / 2 : ℝ) • (foldedPF T n t + foldedPF (dualChannel T) n t)) q =
      pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q,
          (((1 + (-1 : ℝ) ^ p) / 2) * ((n : ℝ)⁻¹) ^ p) • errorCoeffD (logCoeff T) q p := by
  have h1 := foldedPF_analyticAt hT n
  have h2 := foldedPF_analyticAt (hT.dualChannel hH) n
  have hsum : AnalyticAt ℝ (fun t ↦ foldedPF T n t + foldedPF (dualChannel T) n t) 0 := h1.add h2
  rw [pfCoeff_const_smul hsum]
  change (1 / 2 : ℝ) • PowerSeries.coeff q
      (TauCeti.taylorSeries (foldedPF T n + foldedPF (dualChannel T) n) 0) = _
  rw [TauCeti.taylorSeries_add h1 h2, map_add]
  change (1 / 2 : ℝ) • (pfCoeff (foldedPF T n) q + pfCoeff (foldedPF (dualChannel T) n) q) = _
  rw [foldedPF_pfCoeff_eq hα hT hn hq, foldedPF_dualChannel_pfCoeff_eq hα hT hn hq]
  have hadd :
      (pfCoeff (timeEvolution H) q +
          ∑ p ∈ Finset.Ico α q, ((n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p) +
        (pfCoeff (timeEvolution H) q +
          ∑ p ∈ Finset.Ico α q, (-(n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p) =
      (2 : ℝ) • pfCoeff (timeEvolution H) q +
        ∑ p ∈ Finset.Ico α q,
          ((1 + (-1 : ℝ) ^ p) * ((n : ℝ)⁻¹) ^ p) • errorCoeffD (logCoeff T) q p := by
    rw [two_smul, add_add_add_comm, ← Finset.sum_add_distrib]
    have hsum_eq :
        ∑ p ∈ Finset.Ico α q,
          (((n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p +
            (-(n : ℝ)⁻¹) ^ p • errorCoeffD (logCoeff T) q p) =
        ∑ p ∈ Finset.Ico α q,
          ((1 + (-1 : ℝ) ^ p) * ((n : ℝ)⁻¹) ^ p) • errorCoeffD (logCoeff T) q p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← add_smul, neg_eq_neg_one_mul, mul_pow]
      congr 1
      ring
    rw [hsum_eq]
  rw [hadd, smul_add, smul_smul, Finset.smul_sum]
  have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h12, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

end GeneratorLog

end Papers.arxiv_2602_01713

end
