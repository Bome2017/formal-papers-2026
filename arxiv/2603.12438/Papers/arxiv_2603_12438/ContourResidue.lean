module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Analysis.Contour.Residue.Basic

import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Contour Integral and Residue Primitives for Mellin--Barnes Integrals

This module develops Cauchy contour-integral primitives and exact simple-pole residue
evaluations used in the Mellin--Barnes and $q$-deformed Mellin--Barnes integral formalizations
for `arXiv:2603.12438v1` (verified under standard Lean axioms).

## Main definitions

* `Papers.arxiv_2603_12438.poleCircleIntegral`: small-circle Cauchy contour integral around a
  single isolated pole, normalized by $(2\pi\mathrm{i})^{-1}$.
* `Papers.arxiv_2603_12438.multiPoleContourIntegral`: iterated multivariable contour integral
  around a tuple of simple poles.
* `Papers.arxiv_2603_12438.localLogQ`: local holomorphic branch of $\log_q x$ around a
  $q$-lattice pole $a_0 q^m$.

## Main results

* `Papers.arxiv_2603_12438.poleCircleIntegral_eq_residue`,
  `Papers.arxiv_2603_12438.circleIntegral_eq_sum_poleCircleIntegral`,
  `Papers.arxiv_2603_12438.poleCircleIntegral_mul_analyticAt`,
  `Papers.arxiv_2603_12438.multiPoleContourIntegral_prod_eq`: residue bridges and iterated
  factorization for multivariable contour integrals.
* `Papers.arxiv_2603_12438.meromorphicAt_gamma`,
  `Papers.arxiv_2603_12438.residue_gamma_neg_nat`,
  `Papers.arxiv_2603_12438.poleCircleIntegral_gamma_sub`: meromorphy of $\Gamma$ and exact
  simple-pole residues of $\Gamma(x)$ at $-m$ and $\Gamma(x - a_0)$ at $a_0 - m$.
* `Papers.arxiv_2603_12438.poleCircleIntegral_inv_qPochhammerInf_mul_id`: exact simple-pole
  residue of $((a_0 / w; q)_\infty w)^{-1}$ at $w = a_0 q^m$.
* `Papers.arxiv_2603_12438.localLogQ_at_pole`, `Papers.arxiv_2603_12438.analyticAt_localLogQ`,
  `Papers.arxiv_2603_12438.localLogQ_eq_log_div_of_pos`: evaluation, analyticity, and
  agreement with the principal branch $\log x / \log q$ near $a_0 q^m$ for $q \in (0, \infty)$,
  $q \neq 1$.
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Filter Metric Set Topology
open scoped Real

/-! ### Single-pole Cauchy contour integral primitives -/

/-- Small-circle Cauchy contour integral around `z₀`, normalized by `(2 * π * I)⁻¹`. -/
@[expose]
noncomputable def poleCircleIntegral (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ))
    (fun r : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, r), f z))

private lemma two_pi_I_ne_zero' : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Two functions agreeing on a punctured neighborhood of `z₀` have equal small-circle Cauchy
contour integrals around `z₀`. -/
theorem poleCircleIntegral_congr_nhdsNE {f g : ℂ → ℂ} {z₀ : ℂ} (h : f =ᶠ[𝓝[≠] z₀] g) :
    poleCircleIntegral f z₀ = poleCircleIntegral g z₀ := by
  rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hfg⟩ := h
  have hev : (fun r : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, r), f z)) =ᶠ[𝓝[>] 0]
      (fun r : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, r), g z)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    congr 1
    refine circleIntegral.integral_congr hr.1.le fun z hz ↦ ?_
    rw [Metric.mem_sphere] at hz
    exact hfg (hz.trans_lt hr.2)
      (fun hzz₀ ↦ hr.1.ne (by rw [hzz₀, dist_self] at hz; exact hz))
  exact congrArg Filter.lim (Filter.map_congr hev)

/-- Two functions agreeing on a neighborhood of `z₀` have equal small-circle Cauchy contour
integrals around `z₀`. -/
theorem poleCircleIntegral_congr_nhds {f g : ℂ → ℂ} {z₀ : ℂ} (h : f =ᶠ[𝓝 z₀] g) :
    poleCircleIntegral f z₀ = poleCircleIntegral g z₀ :=
  poleCircleIntegral_congr_nhdsNE (h.filter_mono nhdsWithin_le_nhds)

/-- For a function meromorphic at `z₀`, the small-circle Cauchy integral `poleCircleIntegral f z₀`
equals `TauCeti.Contour.residue f z₀`. -/
theorem poleCircleIntegral_eq_residue {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    poleCircleIntegral f z₀ = TauCeti.Contour.residue f z₀ := by
  have han : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ f z := hf.eventually_analyticAt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at han
  obtain ⟨δ, hδ, hfa⟩ := han
  have htend :
      Tendsto
        (fun r : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, r), f z))
        (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.Contour.residue f z₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hcirc := TauCeti.Contour.circleIntegral_eq_residue (Metric.mem_ball_self hr.1) hf
      fun z hz hzz₀ ↦ hfa ((Metric.mem_closedBall.mp hz).trans_lt hr.2) hzz₀
    rw [hcirc, inv_mul_cancel_left₀ two_pi_I_ne_zero']
  exact htend.limUnder_eq

/-- Circle residue theorem written in terms of `poleCircleIntegral`. -/
theorem circleIntegral_eq_sum_poleCircleIntegral {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hf : MeromorphicOn f (Metric.closedBall c R))
    (hS : (S : Set ℂ) ⊆ Metric.ball c R)
    (hsupp : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt f z < 0 → z ∈ S) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(c, R), f z) =
      ∑ z₀ ∈ S, poleCircleIntegral f z₀ := by
  rw [TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S hf hS hsupp,
    inv_mul_cancel_left₀ two_pi_I_ne_zero']
  refine Finset.sum_congr rfl fun z₀ hz₀ ↦ ?_
  exact (poleCircleIntegral_eq_residue
    (hf z₀ (Metric.ball_subset_closedBall (hS hz₀)))).symm

/-- Constant scalar multiplication commutes with `poleCircleIntegral` for meromorphic functions. -/
theorem poleCircleIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (z₀ : ℂ) (hf : MeromorphicAt f z₀) :
    poleCircleIntegral (fun z ↦ c * f z) z₀ = c * poleCircleIntegral f z₀ := by
  have hcm : MeromorphicAt (fun z ↦ c * f z) z₀ := hf.const_smul c
  rw [poleCircleIntegral_eq_residue hcm, poleCircleIntegral_eq_residue hf,
    TauCeti.Contour.residue_const_mul]

/-- Analytic right-multiplier extraction at an at-most-simple pole for `poleCircleIntegral`. -/
theorem poleCircleIntegral_mul_analyticAt {φ f : ℂ → ℂ} {z₀ : ℂ} (hφ : AnalyticAt ℂ φ z₀)
    (hf : MeromorphicAt f z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    poleCircleIntegral (fun z ↦ f z * φ z) z₀ = poleCircleIntegral f z₀ * φ z₀ := by
  obtain ⟨q, hq_an, hq_eq⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hf hord
  have hmul_eq : (fun z ↦ f z * φ z) =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ (-1 : ℤ) • (q z * φ z) := by
    filter_upwards [hq_eq] with z hz
    simp only [smul_eq_mul] at hz ⊢
    rw [hz, mul_assoc]
  have hres_f : TauCeti.Contour.residue f z₀ = q z₀ := by
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hq_an hq_eq
    simpa only [sub_self, neg_neg, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, iteratedDeriv_zero] using h
  have hres_mul : TauCeti.Contour.residue (fun z ↦ f z * φ z) z₀ = q z₀ * φ z₀ := by
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl
      (hq_an.mul hφ) hmul_eq
    simpa only [sub_self, neg_neg, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, iteratedDeriv_zero, Pi.mul_apply] using h
  have hfm : MeromorphicAt (fun z ↦ f z * φ z) z₀ := hf.mul hφ.meromorphicAt
  rw [poleCircleIntegral_eq_residue hfm, poleCircleIntegral_eq_residue hf, hres_mul, hres_f]

/-- Analytic left-multiplier extraction at an at-most-simple pole for `poleCircleIntegral`. -/
theorem poleCircleIntegral_analyticAt_mul {φ f : ℂ → ℂ} {z₀ : ℂ} (hφ : AnalyticAt ℂ φ z₀)
    (hf : MeromorphicAt f z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    poleCircleIntegral (fun z ↦ φ z * f z) z₀ = φ z₀ * poleCircleIntegral f z₀ := by
  simp_rw [mul_comm (φ _) (f _)]
  rw [poleCircleIntegral_mul_analyticAt hφ hf hord, mul_comm]

/-! ### Multivariable iterated contour integral -/

/-- Iterated multivariable small-circle Cauchy contour integral around `z : Fin n → ℂ`. -/
@[expose]
noncomputable def multiPoleContourIntegral :
    {n : ℕ} → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | 0, F, _ => F ![]
  | _ + 1, F, z =>
      poleCircleIntegral
        (fun x₀ ↦ multiPoleContourIntegral (fun xs ↦ F (Fin.cons x₀ xs)) (Fin.tail z))
        (z 0)

private lemma cons_update_eq_update_succ {n : ℕ} (x₀ w : ℂ) (xs : Fin n → ℂ) (j : Fin n) :
    (Fin.cons x₀ (Function.update xs j w) : Fin (n + 1) → ℂ) =
      Function.update (β := fun _ ↦ ℂ) (Fin.cons x₀ xs) j.succ w := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · intro k
    simp only [Fin.cons_succ, Function.update, eq_rec_constant, Fin.succ_inj]

private lemma cons_tail_eq_update_zero {n : ℕ} (z : Fin (n + 1) → ℂ) (x₀ : ℂ) :
    Fin.cons x₀ (Fin.tail z) = Function.update z 0 x₀ := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cons_zero, Function.update_self]
  · intro k
    simp only [Fin.cons_succ, Fin.tail, Function.update_of_ne (Fin.succ_ne_zero k)]

/-- Iterated factorization of a multivariable contour integral when `G` is separately analytic on
an open product neighborhood `Set.pi Set.univ U` of `z` and each factor `p i` has at most a
simple pole at `z i`. -/
theorem multiPoleContourIntegral_prod_eq {n : ℕ} (G : (Fin n → ℂ) → ℂ) (p : Fin n → ℂ → ℂ)
    (z : Fin n → ℂ) (U : Fin n → Set ℂ) (hU_open : ∀ i, IsOpen (U i)) (hzU : ∀ i, z i ∈ U i)
    (hG : ∀ x ∈ Set.pi Set.univ U, ∀ i : Fin n,
      AnalyticAt ℂ (fun w ↦ G (Function.update x i w)) (x i))
    (hp_mero : ∀ i, MeromorphicAt (p i) (z i))
    (hp_ord : ∀ i, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (p i) (z i)) :
    multiPoleContourIntegral (fun x ↦ G x * ∏ i : Fin n, p i (x i)) z =
      G z * ∏ i : Fin n, poleCircleIntegral (p i) (z i) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim z ![]]
    simp only [multiPoleContourIntegral, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | succ n ih =>
    dsimp only [multiPoleContourIntegral]
    have hinner : ∀ x₀ ∈ U 0,
        multiPoleContourIntegral
          (fun xs ↦ G (Fin.cons x₀ xs) *
            ∏ i : Fin (n + 1), p i ((Fin.cons x₀ xs : Fin (n + 1) → ℂ) i))
          (Fin.tail z) =
          p 0 x₀ * (G (Fin.cons x₀ (Fin.tail z)) *
            ∏ j : Fin n, poleCircleIntegral (fun w ↦ p j.succ w) (z j.succ)) := by
      intro x₀ hx₀
      have hsplit :
          (fun xs : Fin n → ℂ ↦
            G (Fin.cons x₀ xs) *
              ∏ i : Fin (n + 1), p i ((Fin.cons x₀ xs : Fin (n + 1) → ℂ) i)) =
            fun xs : Fin n → ℂ ↦
              (p 0 x₀ * G (Fin.cons x₀ xs)) * ∏ j : Fin n, p j.succ (xs j) := by
        ext xs
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hsplit]
      have hG_sub : ∀ xs ∈ Set.pi Set.univ (fun j : Fin n ↦ U j.succ), ∀ j : Fin n,
          AnalyticAt ℂ (fun w ↦ p 0 x₀ * G (Fin.cons x₀ (Function.update xs j w))) (xs j) := by
        intro xs hxs j
        have hmem : Fin.cons x₀ xs ∈ Set.pi Set.univ U := by
          intro i _
          refine Fin.cases ?_ ?_ i
          · exact hx₀
          · intro k
            exact hxs k (Set.mem_univ k)
        have hGj := hG (Fin.cons x₀ xs) hmem j.succ
        simp only [Fin.cons_succ] at hGj
        have heq : (fun w ↦ p 0 x₀ * G (Fin.cons x₀ (Function.update xs j w))) =
            fun w ↦ p 0 x₀ * G (Function.update (Fin.cons x₀ xs) j.succ w) := by
          ext w
          rw [cons_update_eq_update_succ]
        rw [heq]
        exact analyticAt_const.mul hGj
      have hIH := ih (fun xs ↦ p 0 x₀ * G (Fin.cons x₀ xs)) (fun j ↦ p j.succ) (Fin.tail z)
        (fun j ↦ U j.succ) (fun j ↦ hU_open j.succ) (fun j ↦ hzU j.succ) hG_sub
        (fun j ↦ hp_mero j.succ) (fun j ↦ hp_ord j.succ)
      simpa only [Fin.tail, mul_assoc] using hIH
    have hev :
        (fun x₀ ↦
          multiPoleContourIntegral
            (fun xs ↦ G (Fin.cons x₀ xs) *
              ∏ i : Fin (n + 1), p i ((Fin.cons x₀ xs : Fin (n + 1) → ℂ) i))
            (Fin.tail z)) =ᶠ[𝓝 (z 0)]
          fun x₀ ↦ p 0 x₀ * (G (Fin.cons x₀ (Fin.tail z)) *
            ∏ j : Fin n, poleCircleIntegral (fun w ↦ p j.succ w) (z j.succ)) := by
      filter_upwards [(hU_open 0).mem_nhds (hzU 0)] with x₀ hx₀
      exact hinner x₀ hx₀
    rw [poleCircleIntegral_congr_nhds hev]
    have hz_mem : z ∈ Set.pi Set.univ U := fun i _ ↦ hzU i
    have hG0 : AnalyticAt ℂ (fun x₀ ↦ G (Fin.cons x₀ (Fin.tail z))) (z 0) := by
      have h0 := hG z hz_mem 0
      have heq : (fun x₀ ↦ G (Fin.cons x₀ (Fin.tail z))) =
          fun x₀ ↦ G (Function.update z 0 x₀) := by
        ext x₀
        rw [cons_tail_eq_update_zero]
      rw [heq]
      exact h0
    have hφ : AnalyticAt ℂ (fun x₀ ↦ G (Fin.cons x₀ (Fin.tail z)) *
        ∏ j : Fin n, poleCircleIntegral (fun w ↦ p j.succ w) (z j.succ)) (z 0) :=
      hG0.mul analyticAt_const
    rw [poleCircleIntegral_mul_analyticAt hφ (hp_mero 0) (hp_ord 0)]
    simp only [Fin.cons_self_tail, Fin.prod_univ_succ]
    ring

/-! ### Gamma pole orders and residue formulas -/

/-- The complement of the nonpositive integers in `ℂ` is open. -/
theorem isOpen_compl_neg_nat : IsOpen {z : ℂ | ∀ k : ℕ, z ≠ -(k : ℂ)} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + 1)
  have hsub :
      Metric.ball z 1 ∩ ⋂ k : Fin N, {w : ℂ | w ≠ -(k.1 : ℂ)} ⊆
        {w : ℂ | ∀ k : ℕ, w ≠ -(k : ℂ)} := by
    intro w hw k hwk
    rw [Set.mem_inter_iff, Set.mem_iInter] at hw
    by_cases hk : k < N
    · exact hw.2 ⟨k, hk⟩ hwk
    · have hle : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hk
      have hdist : dist w z < 1 := Metric.mem_ball.mp hw.1
      have hnorm_w : ‖w‖ < ‖z‖ + 1 := by
        have hle_norm : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add w z
        rw [← dist_eq_norm] at hle_norm
        linarith
      have hnorm_k : ‖w‖ = (k : ℝ) := by
        rw [hwk, norm_neg, Complex.norm_natCast]
      exact absurd (hnorm_w.trans hN) (by rw [hnorm_k]; exact not_lt.mpr hle)
  refine Filter.mem_of_superset (Filter.inter_mem (Metric.ball_mem_nhds z one_pos) ?_) hsub
  refine Filter.iInter_mem.mpr fun k ↦ isOpen_ne.mem_nhds (hz k.1)

private lemma hasDerivAt_inv_gamma_neg_nat (m : ℕ) :
    HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) ((-1 : ℂ) ^ m * m.factorial) (-(m : ℂ)) := by
  let q : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹
  have hq : Differentiable ℂ q := Complex.differentiable_one_div_Gamma
  have he : q = fun s ↦ s * q (s + 1) :=
    funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  change HasDerivAt q ((-1 : ℂ) ^ m * m.factorial) (-(m : ℂ))
  induction m with
  | zero =>
    have hd := (hasDerivAt_id (0 : ℂ)).mul
      ((hq ((0 : ℂ) + 1)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const 1))
    rw [he]
    convert hd using 1
    · funext s; rfl
    · simp [q, Complex.Gamma_one]
    · simp
  | succ m ih =>
    have hp : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
    have hi : HasDerivAt q ((-1 : ℂ) ^ m * m.factorial) (-((m + 1 : ℕ) : ℂ) + 1) := by
      rw [hp]
      exact ih
    have hd := (hasDerivAt_id (-((m + 1 : ℕ) : ℂ))).mul
      (hi.comp (-((m + 1 : ℕ) : ℂ)) ((hasDerivAt_id _).add_const 1))
    have hqm : q (-(m : ℂ)) = 0 := by
      dsimp only [q]
      rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]
    simp only [Function.comp_def, Pi.mul_def, id_eq, hp, hqm, one_mul, mul_one, zero_add] at hd
    rw [he]
    convert hd using 1
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- `x ↦ Complex.Gamma (x - a)` is analytic at `z` whenever `z - a` is not a nonpositive
integer. -/
theorem analyticAt_gamma_sub {a z : ℂ} (hz : ∀ k : ℕ, z - a ≠ -(k : ℂ)) :
    AnalyticAt ℂ (fun x ↦ Complex.Gamma (x - a)) z := by
  have hinv_an : AnalyticAt ℂ (fun s ↦ (Complex.Gamma s)⁻¹) (z - a) :=
    Complex.differentiable_one_div_Gamma.analyticAt (z - a)
  have hinv_ne : (Complex.Gamma (z - a))⁻¹ ≠ 0 := inv_ne_zero (Complex.Gamma_ne_zero hz)
  have hgamma_an : AnalyticAt ℂ Complex.Gamma (z - a) :=
    (hinv_an.inv hinv_ne).congr (Filter.Eventually.of_forall fun _ ↦ inv_inv _)
  have hsub : AnalyticAt ℂ (fun x : ℂ ↦ x - a) z := by fun_prop
  exact AnalyticAt.comp (f := fun x : ℂ ↦ x - a) hgamma_an hsub

/-- `x ↦ (Complex.Gamma (x - a))⁻¹` is analytic everywhere on `ℂ`. -/
theorem analyticAt_inv_gamma_sub (a z : ℂ) :
    AnalyticAt ℂ (fun x ↦ (Complex.Gamma (x - a))⁻¹) z := by
  have hsub : AnalyticAt ℂ (fun x : ℂ ↦ x - a) z := by fun_prop
  exact AnalyticAt.comp (f := fun x : ℂ ↦ x - a)
    (Complex.differentiable_one_div_Gamma.analyticAt (z - a)) hsub

/-- `Complex.Gamma` is meromorphic everywhere on `ℂ`. -/
theorem meromorphicAt_gamma (z : ℂ) : MeromorphicAt Complex.Gamma z := by
  have hinv : MeromorphicAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) z :=
    (Complex.differentiable_one_div_Gamma.analyticAt z).meromorphicAt
  simpa only [Pi.inv_def, inv_inv] using hinv.inv

/-- Translated Gamma function `x ↦ Complex.Gamma (x - a₀)` is meromorphic everywhere on `ℂ`. -/
theorem meromorphicAt_gamma_sub (a₀ z : ℂ) :
    MeromorphicAt (fun x ↦ Complex.Gamma (x - a₀)) z := by
  let t : ℂ → ℂ := fun x ↦ x - a₀
  have ht : AnalyticAt ℂ t z := by fun_prop
  exact (meromorphicAt_gamma (t z)).comp_analyticAt ht

/-- At `-(m : ℂ)`, `Complex.Gamma` has at most a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_gamma (m : ℕ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Complex.Gamma (-(m : ℂ)) := by
  have hd := hasDerivAt_inv_gamma_neg_nat m
  have hd_ne : (-1 : ℂ) ^ m * (m.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hdiv : Complex.Gamma = fun s : ℂ ↦ (1 : ℂ) / (Complex.Gamma s)⁻¹ := by
    ext s
    rw [one_div, inv_inv]
  rw [hdiv, TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one analyticAt_const one_ne_zero
    (Complex.differentiable_one_div_Gamma.analyticAt _)
    (by rw [Complex.Gamma_neg_nat_eq_zero, inv_zero])
    (by rw [hd.deriv]; exact hd_ne)]
  exact le_rfl

/-- Residue of `Complex.Gamma` at `-(m : ℂ)` is `(-1)^m / m!`. -/
theorem residue_gamma_neg_nat (m : ℕ) :
    TauCeti.Contour.residue Complex.Gamma (-(m : ℂ)) = (-1 : ℂ) ^ m / (m.factorial : ℂ) := by
  have hd := hasDerivAt_inv_gamma_neg_nat m
  have hd_ne : (-1 : ℂ) ^ m * (m.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hinv : (fun s : ℂ ↦ ((Complex.Gamma s)⁻¹)⁻¹) = Complex.Gamma :=
    funext fun s ↦ inv_inv _
  rw [← hinv, TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero
    (Complex.differentiable_one_div_Gamma.analyticAt _)
    (by rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]) (by rw [hd.deriv]; exact hd_ne),
    hd.deriv, mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]

/-- At `a₀ - (m : ℂ)`, `x ↦ Complex.Gamma (x - a₀)` has at most a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_gamma_sub (a₀ : ℂ) (m : ℕ) :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun x ↦ Complex.Gamma (x - a₀)) (a₀ - (m : ℂ)) := by
  rw [show (fun x ↦ Complex.Gamma (x - a₀)) = Complex.Gamma ∘ (· - a₀) from rfl,
    meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt,
    show a₀ - (m : ℂ) - a₀ = -(m : ℂ) by ring]
  exact neg_one_le_meromorphicOrderAt_gamma m

/-- Small-circle Cauchy integral of `x ↦ Complex.Gamma (x - a₀)` around `a₀ - (m : ℂ)` is
`(-1)^m / m!`. -/
theorem poleCircleIntegral_gamma_sub (a₀ : ℂ) (m : ℕ) :
    poleCircleIntegral (fun x ↦ Complex.Gamma (x - a₀)) (a₀ - (m : ℂ)) =
      (-1 : ℂ) ^ m / (m.factorial : ℂ) := by
  have hd0 := hasDerivAt_inv_gamma_neg_nat m
  have hsub : HasDerivAt (fun x : ℂ ↦ x - a₀) 1 (a₀ - (m : ℂ)) :=
    (hasDerivAt_id (a₀ - (m : ℂ))).sub_const a₀
  have hd0' : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      ((-1 : ℂ) ^ m * m.factorial) ((a₀ - (m : ℂ)) - a₀) := by
    simpa only [sub_sub_cancel_left] using hd0
  have hd : HasDerivAt (fun x : ℂ ↦ (Complex.Gamma (x - a₀))⁻¹)
      ((-1 : ℂ) ^ m * m.factorial) (a₀ - (m : ℂ)) := by
    simpa only [Function.comp_def, mul_one] using hd0'.comp (a₀ - (m : ℂ)) hsub
  have hd_ne : (-1 : ℂ) ^ m * (m.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hinv : (fun x : ℂ ↦ ((Complex.Gamma (x - a₀))⁻¹)⁻¹) =
      fun x : ℂ ↦ Complex.Gamma (x - a₀) := funext fun _ ↦ inv_inv _
  rw [poleCircleIntegral_eq_residue (meromorphicAt_gamma_sub a₀ (a₀ - (m : ℂ))), ← hinv,
    TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero (analyticAt_inv_gamma_sub a₀ (a₀ - (m : ℂ)))
      (by rw [show a₀ - (m : ℂ) - a₀ = -(m : ℂ) by ring, Complex.Gamma_neg_nat_eq_zero, inv_zero])
      (by rw [hd.deriv]; exact hd_ne),
    hd.deriv, mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]

/-! ### Infinite $q$-Pochhammer analyticity and residue formulas -/

/-- For `‖q‖ < 1` and `x ≠ 0`, `w ↦ (a / w; q)_∞` is analytic at `x`. -/
theorem analyticAt_qPochhammerInf_div {q a : ℂ} (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    AnalyticAt ℂ (fun w ↦ TauCeti.qPochhammerInf (a / w) q) x :=
  ((TauCeti.differentiable_qPochhammerInf_left hq).analyticAt _).comp
    (analyticAt_const.div analyticAt_id hx)

/-- For `‖q‖ < 1`, `w ↦ (a * w; q)_∞` is analytic everywhere on `ℂ`. -/
theorem analyticAt_qPochhammerInf_mul {q a : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    AnalyticAt ℂ (fun w ↦ TauCeti.qPochhammerInf (a * w) q) x :=
  ((TauCeti.differentiable_qPochhammerInf_left hq).analyticAt _).comp
    (analyticAt_const.mul analyticAt_id)

/-- For `‖q‖ < 1`, the set `{w : ℂ | w ≠ 0 ∧ (a / w; q)_∞ ≠ 0}` is open. -/
theorem isOpen_qPochhammerInf_div_ne_zero {q a : ℂ} (hq : ‖q‖ < 1) :
    IsOpen {w : ℂ | w ≠ 0 ∧ TauCeti.qPochhammerInf (a / w) q ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hcont : ContinuousAt (fun u ↦ TauCeti.qPochhammerInf (a / u) q) w :=
    (analyticAt_qPochhammerInf_div hq hw.1).continuousAt
  exact Filter.inter_mem (isOpen_ne.mem_nhds hw.1) (hcont.eventually_ne hw.2)

/-- For `‖q‖ < 1` and `x ≠ 0`, `w ↦ ((a₀ / w; q)_∞ * w)⁻¹` is meromorphic at `x`. -/
theorem meromorphicAt_inv_qPochhammerInf_mul_id {q a₀ : ℂ} (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    MeromorphicAt (fun w ↦ (TauCeti.qPochhammerInf (a₀ / w) q * w)⁻¹) x :=
  ((analyticAt_qPochhammerInf_div hq hx).mul analyticAt_id).meromorphicAt.inv

private lemma qPochhammerInf_mul_id_factorization {q a₀ : ℂ} (hq : ‖q‖ < 1) (m : ℕ) {w : ℂ}
    (hw : w ≠ 0) :
    TauCeti.qPochhammerInf (a₀ / w) q * w =
      (w - a₀ * q ^ m) *
        (TauCeti.qPochhammer (a₀ / w) q m *
          TauCeti.qPochhammerInf (a₀ * q ^ (m + 1) / w) q) := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a₀ / w) m,
    TauCeti.qPochhammerInf_eq_mul_shift hq (a₀ / w * q ^ m)]
  have h1 : (1 - a₀ / w * q ^ m) * w = w - a₀ * q ^ m := by
    rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hw]
  have h2 : a₀ / w * q ^ m * q = a₀ * q ^ (m + 1) / w := by
    rw [pow_succ]
    ring
  rw [h2]
  calc TauCeti.qPochhammer (a₀ / w) q m *
        ((1 - a₀ / w * q ^ m) * TauCeti.qPochhammerInf (a₀ * q ^ (m + 1) / w) q) * w
      = ((1 - a₀ / w * q ^ m) * w) *
          (TauCeti.qPochhammer (a₀ / w) q m *
            TauCeti.qPochhammerInf (a₀ * q ^ (m + 1) / w) q) := by ring
    _ = _ := by rw [h1]

private lemma qPochhammer_q_zpow_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k hk heq
  have hsub : q ^ (-(m : ℤ)) * q ^ k * q ^ (m - k) = 1 := by
    rw [← zpow_natCast q k, ← zpow_natCast q (m - k), ← zpow_add₀ hq₀, ← zpow_add₀ hq₀]
    have hexp : -(m : ℤ) + (k : ℤ) + ((m - k : ℕ) : ℤ) = 0 := by omega
    rw [hexp, zpow_zero]
  rw [heq, one_mul] at hsub
  have hnorm := congrArg norm hsub
  rw [norm_pow, norm_one] at hnorm
  have hlt : ‖q‖ ^ (m - k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.sub_ne_zero_of_lt hk)
  exact hlt.ne hnorm

private lemma qPochhammerInf_mul_id_cofactor_ne_zero {q a₀ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (ha₀ : a₀ ≠ 0) (m : ℕ) :
    AnalyticAt ℂ (fun w ↦ TauCeti.qPochhammerInf (a₀ / w) q * w) (a₀ * q ^ m) ∧
      TauCeti.qPochhammerInf (a₀ / (a₀ * q ^ m)) q * (a₀ * q ^ m) = 0 ∧
      deriv (fun w ↦ TauCeti.qPochhammerInf (a₀ / w) q * w) (a₀ * q ^ m) =
        TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q ∧
      TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q ≠ 0 := by
  set x₀ : ℂ := a₀ * q ^ m
  have hx₀ : x₀ ≠ 0 := mul_ne_zero ha₀ (pow_ne_zero m hq₀)
  let h : ℂ → ℂ := fun w ↦ TauCeti.qPochhammerInf (a₀ / w) q * w
  let H : ℂ → ℂ := fun w ↦
    TauCeti.qPochhammer (a₀ / w) q m * TauCeti.qPochhammerInf (a₀ * q ^ (m + 1) / w) q
  have hh_an : AnalyticAt ℂ h x₀ := (analyticAt_qPochhammerInf_div hq hx₀).mul analyticAt_id
  have hH_an : AnalyticAt ℂ H x₀ := by
    have hprod : AnalyticAt ℂ (fun w ↦ ∏ k ∈ Finset.range m, (1 - (a₀ / w) * q ^ k)) x₀ :=
      Finset.analyticAt_fun_prod _ fun k _ ↦
        analyticAt_const.sub ((analyticAt_const.div analyticAt_id hx₀).mul analyticAt_const)
    have hq_prod : ∀ w, TauCeti.qPochhammer (a₀ / w) q m =
        ∏ k ∈ Finset.range m, (1 - (a₀ / w) * q ^ k) :=
      fun w ↦ TauCeti.qPochhammer_def (a₀ / w) q m
    dsimp only [H]
    simp_rw [hq_prod]
    exact hprod.mul (analyticAt_qPochhammerInf_div hq hx₀)
  have hev : h =ᶠ[𝓝 x₀] fun w ↦ (w - x₀) * H w := by
    filter_upwards [isOpen_ne.mem_nhds hx₀] with w hw
    exact qPochhammerInf_mul_id_factorization hq m hw
  have hh0 : h x₀ = 0 := by
    dsimp only [h]
    rw [qPochhammerInf_mul_id_factorization hq m hx₀, sub_self, zero_mul]
  have hd_lin : HasDerivAt (fun w ↦ w - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have hd_prod : HasDerivAt (fun w ↦ (w - x₀) * H w) (1 * H x₀ + (x₀ - x₀) * deriv H x₀) x₀ :=
    hd_lin.mul hH_an.differentiableAt.hasDerivAt
  simp only [one_mul, sub_self, zero_mul, add_zero] at hd_prod
  have hderiv : deriv h x₀ = H x₀ := (hd_prod.congr_of_eventuallyEq hev).deriv
  have hHx₀ : H x₀ = TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q := by
    have ha_div : a₀ / x₀ = q ^ (-(m : ℤ)) := by
      dsimp only [x₀]
      rw [_root_.zpow_neg, zpow_natCast, div_mul_cancel_left₀ ha₀]
    have ha_succ : a₀ * q ^ (m + 1) / x₀ = q := by
      dsimp only [x₀]
      rw [pow_succ, ← mul_assoc, mul_div_cancel_left₀ _ hx₀]
    dsimp only [H]
    rw [ha_div, ha_succ]
  have hH_ne : TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q ≠ 0 :=
    mul_ne_zero (qPochhammer_q_zpow_neg_ne_zero hq hq₀ m)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  exact ⟨hh_an, hh0, hderiv.trans hHx₀, hH_ne⟩

/-- At `w = a₀ * q ^ m`, `w ↦ ((a₀ / w; q)_∞ * w)⁻¹` has at most a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_inv_qPochhammerInf_mul_id {q a₀ : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (ha₀ : a₀ ≠ 0) (m : ℕ) :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w ↦ (TauCeti.qPochhammerInf (a₀ / w) q * w)⁻¹) (a₀ * q ^ m) := by
  obtain ⟨hh_an, hh0, hderiv, hne⟩ :=
    qPochhammerInf_mul_id_cofactor_ne_zero hq hq₀ ha₀ m
  have hdiv : (fun w ↦ (TauCeti.qPochhammerInf (a₀ / w) q * w)⁻¹) =
      fun w ↦ (1 : ℂ) / (TauCeti.qPochhammerInf (a₀ / w) q * w) := by
    ext w
    rw [one_div]
  rw [hdiv, TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one analyticAt_const one_ne_zero hh_an
    hh0 (by rw [hderiv]; exact hne)]
  exact le_rfl

/-- Small-circle Cauchy integral of `w ↦ ((a₀ / w; q)_∞ * w)⁻¹` around `w = a₀ * q ^ m` is
`((q^{-m}; q)_m * (q; q)_∞)⁻¹`. -/
theorem poleCircleIntegral_inv_qPochhammerInf_mul_id {q a₀ : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (ha₀ : a₀ ≠ 0) (m : ℕ) :
    poleCircleIntegral (fun w ↦ (TauCeti.qPochhammerInf (a₀ / w) q * w)⁻¹) (a₀ * q ^ m) =
      (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q)⁻¹ := by
  have hx₀ : a₀ * q ^ m ≠ 0 := mul_ne_zero ha₀ (pow_ne_zero m hq₀)
  obtain ⟨hh_an, hh0, hderiv, hne⟩ :=
    qPochhammerInf_mul_id_cofactor_ne_zero hq hq₀ ha₀ m
  rw [poleCircleIntegral_eq_residue (meromorphicAt_inv_qPochhammerInf_mul_id hq hx₀),
    TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hh_an hh0 (by rw [hderiv]; exact hne),
    hderiv]

/-! ### Local holomorphic base-$q$ logarithm branch and constant-base complex power -/

/-- Local holomorphic branch of $\log_q x$ around $x = a_0 q^m$, defined by
$\log a_0 / \log q + m + \log(x / (a_0 q^m)) / \log q$. -/
@[expose]
noncomputable def localLogQ (q a₀ : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  Complex.log a₀ / Complex.log q + (m : ℂ) + Complex.log (x / (a₀ * q ^ m)) / Complex.log q

/-- Value of `localLogQ q a₀ m` at the pole `a₀ * q ^ m`. -/
theorem localLogQ_at_pole {q a₀ : ℂ} (hq₀ : q ≠ 0) (ha₀ : a₀ ≠ 0) (m : ℕ) :
    localLogQ q a₀ m (a₀ * q ^ m) = Complex.log a₀ / Complex.log q + (m : ℂ) := by
  rw [localLogQ, div_self (mul_ne_zero ha₀ (pow_ne_zero m hq₀)), Complex.log_one, zero_div,
    add_zero]

private lemma differentiableOn_log_slitPlane :
    DifferentiableOn ℂ Complex.log Complex.slitPlane := by
  intro z hz
  have hd := Complex.hasDerivAt_log_sub_logTaylor 0 (z := z - 1) (by rw [add_sub_cancel]; exact hz)
  have ht1 : Complex.logTaylor 1 = fun _ ↦ 0 := by
    funext w
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply, Nat.cast_zero,
      div_zero, add_zero]
  have h1 : DifferentiableAt ℂ (fun u ↦ Complex.log (1 + u)) (z - 1) := by
    refine hd.differentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [ht1, sub_zero]
  have h2 : DifferentiableAt ℂ (fun x ↦ Complex.log (1 + (x - 1))) z :=
    h1.comp z (differentiableAt_id.sub_const 1)
  exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    simp only [add_sub_cancel])).differentiableWithinAt

/-- `localLogQ q a₀ m` is analytic at `a₀ * q ^ m` whenever `q ≠ 0` and `a₀ ≠ 0`. -/
theorem analyticAt_localLogQ {q a₀ : ℂ} (hq₀ : q ≠ 0) (ha₀ : a₀ ≠ 0) (m : ℕ) :
    AnalyticAt ℂ (localLogQ q a₀ m) (a₀ * q ^ m) := by
  have hlog_an : AnalyticAt ℂ Complex.log (1 : ℂ) :=
    differentiableOn_log_slitPlane.analyticAt
      (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hdiv_an : AnalyticAt ℂ (fun x ↦ x / (a₀ * q ^ m)) (a₀ * q ^ m) := by fun_prop
  have h1 : (a₀ * q ^ m) / (a₀ * q ^ m) = (1 : ℂ) :=
    div_self (mul_ne_zero ha₀ (pow_ne_zero m hq₀))
  have hlog_an' : AnalyticAt ℂ Complex.log ((a₀ * q ^ m) / (a₀ * q ^ m)) := by rwa [h1]
  have hcomp : AnalyticAt ℂ (fun x ↦ Complex.log (x / (a₀ * q ^ m))) (a₀ * q ^ m) :=
    AnalyticAt.comp (f := fun x ↦ x / (a₀ * q ^ m)) hlog_an' hdiv_an
  have hdivq : AnalyticAt ℂ (fun x ↦ Complex.log (x / (a₀ * q ^ m)) / Complex.log q)
      (a₀ * q ^ m) := by
    simpa only [div_eq_mul_inv] using hcomp.fun_mul analyticAt_const
  exact analyticAt_const.fun_add hdivq

private lemma mul_ofReal_pos_mem_slitPlane {a : ℂ} {r : ℝ} (ha : a ∈ Complex.slitPlane)
    (hr : 0 < r) : a * (r : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at ha ⊢
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_add]
  rcases ha with hre | him
  · exact Or.inl (mul_pos hre hr)
  · exact Or.inr (mul_ne_zero him hr.ne')

/-- For `q_re > 0`, `q_re ≠ 1`, and `a₀ ∈ Complex.slitPlane`, `localLogQ (q_re : ℂ) a₀ m` agrees
with the principal branch `x ↦ Complex.log x / Complex.log (q_re : ℂ)` on a neighborhood of
`a₀ * (q_re : ℂ) ^ m`. -/
theorem localLogQ_eq_log_div_of_pos {q_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re ≠ 1) {a₀ : ℂ}
    (ha₀ : a₀ ∈ Complex.slitPlane) (m : ℕ) :
    localLogQ (q_re : ℂ) a₀ m =ᶠ[𝓝 (a₀ * (q_re : ℂ) ^ m)]
      fun x ↦ Complex.log x / Complex.log (q_re : ℂ) := by
  set q : ℂ := (q_re : ℂ)
  set x₀ : ℂ := a₀ * q ^ m
  have ha₀_ne : a₀ ≠ 0 := Complex.slitPlane_ne_zero ha₀
  have hqm_pos : 0 < q_re ^ m := pow_pos hq0 m
  have hqm_cast : q ^ m = ((q_re ^ m : ℝ) : ℂ) := by
    dsimp only [q]
    norm_cast
  have hx₀_slit : x₀ ∈ Complex.slitPlane := by
    dsimp only [x₀]
    rw [hqm_cast]
    exact mul_ofReal_pos_mem_slitPlane ha₀ hqm_pos
  have hx₀_ne : x₀ ≠ 0 := Complex.slitPlane_ne_zero hx₀_slit
  have him_lt : -Real.pi < (Complex.log x₀).im ∧ (Complex.log x₀).im < Real.pi := by
    rw [Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg x₀,
      Complex.arg_lt_pi_iff.mpr (Or.imp le_of_lt id (Complex.mem_slitPlane_iff.mp hx₀_slit))⟩
  have ht_log :
      Tendsto (fun x : ℂ ↦ Complex.log x₀ + Complex.log (x / x₀)) (𝓝 x₀)
        (𝓝 (Complex.log x₀)) := by
    have hdiv : Tendsto (fun x : ℂ ↦ x / x₀) (𝓝 x₀) (𝓝 1) := by
      rw [← div_self hx₀_ne]
      exact (continuous_id.div_const x₀).tendsto x₀
    have hlog1 : Tendsto (fun x : ℂ ↦ Complex.log (x / x₀)) (𝓝 x₀) (𝓝 (Complex.log 1)) :=
      (differentiableOn_log_slitPlane.continuousOn.continuousAt
        (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).tendsto.comp hdiv
    simpa only [Complex.log_one, add_zero] using tendsto_const_nhds.add hlog1
  have him_cont :
      Tendsto (fun x : ℂ ↦ (Complex.log x₀ + Complex.log (x / x₀)).im) (𝓝 x₀)
        (𝓝 (Complex.log x₀).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp ht_log
  have hev_im : ∀ᶠ x in 𝓝 x₀,
      (Complex.log x₀ + Complex.log (x / x₀)).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    him_cont.eventually (isOpen_Ioo.mem_nhds him_lt)
  have hev_ne : ∀ᶠ x in 𝓝 x₀, x ≠ 0 := isOpen_ne.mem_nhds hx₀_ne
  have hlog_x₀ : Complex.log x₀ = Complex.log a₀ + (m : ℂ) * Complex.log q := by
    dsimp only [x₀]
    rw [hqm_cast, Complex.log_mul_ofReal (q_re ^ m) hqm_pos a₀ ha₀_ne, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_log hq0.le]
    ring
  have hlog_q_ne : Complex.log q ≠ 0 := by
    dsimp only [q]
    rw [← Complex.ofReal_log hq0.le, Complex.ofReal_ne_zero]
    exact Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
  filter_upwards [hev_im, hev_ne] with x hx_im hx_ne
  have hexp_eq : Complex.exp (Complex.log x₀ + Complex.log (x / x₀)) = x := by
    rw [Complex.exp_add, Complex.exp_log hx₀_ne, Complex.exp_log (div_ne_zero hx_ne hx₀_ne),
      mul_div_cancel₀ _ hx₀_ne]
  have hlog_sum : Complex.log x = Complex.log x₀ + Complex.log (x / x₀) := by
    conv_lhs => rw [← hexp_eq]
    exact Complex.log_exp hx_im.1 hx_im.2.le
  have hlog_div : Complex.log (x / x₀) = Complex.log x - Complex.log x₀ := by
    linear_combination -hlog_sum
  dsimp only [localLogQ]
  rw [show x / (a₀ * q ^ m) = x / x₀ from rfl, hlog_div, hlog_x₀, sub_div, add_div,
    mul_div_cancel_right₀ _ hlog_q_ne]
  ring

/-- Constant-base complex power `x ↦ c ^ f x` is analytic at `x₀` when `c ≠ 0` and `f` is analytic
at `x₀`. -/
theorem analyticAt_cpow_const_left {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} {x₀ : ℂ}
    (hf : AnalyticAt ℂ f x₀) :
    AnalyticAt ℂ (fun x ↦ c ^ f x) x₀ := by
  have heq : (fun x ↦ c ^ f x) = fun x ↦ Complex.exp (Complex.log c * f x) :=
    funext fun x ↦ Complex.cpow_def_of_ne_zero hc (f x)
  rw [heq]
  exact analyticAt_cexp.comp (analyticAt_const.mul hf)

end Papers.arxiv_2603_12438

