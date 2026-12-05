module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.WeightedCounting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Card

/-!
# Finite-Graph Hoeffding Sampling

Elementary finite-product Hoeffding concentration for inhomogeneous random graphs `G(V, Q)`,
cut-norm realization by finite simple graphs, and asymptotic sampling thresholds supporting
Section 6 (`prop:sharpness` and `prop:fixeddensity`) of Jun Yue's *"Linear hereditary
quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».sampleSimpleGraph`: Simple graph realized by an indicator map on
  off-diagonal unordered vertex pairs `{e : Sym2 V // ¬ e.IsDiag}`.
* `Papers.«arxiv-2610.39317».pairCoeff`: Multiplicity `∈ {0, 1, 2}` of an unordered pair in a
  product rectangle `A × B`.
* `Papers.«arxiv-2610.39317».sum_offDiag_pair_eq`: Off-diagonal sum over `A × B` rewritten in
  terms of `{e : Sym2 V // ¬ e.IsDiag}`.
* `Papers.«arxiv-2610.39317».exists_simpleGraph_cutNorm_sub_le`: Existence of a finite simple
  graph within cut-norm tolerance `ε` of a target graphon `K` via Hoeffding's inequality and a
  union bound over vertex subsets.
* `Papers.«arxiv-2610.39317».hoeffding_threshold_nat`: Existence of arbitrarily large multiples
  `n` of `M` satisfying size lower bounds and the union-bound threshold.

## Source correspondence

Random-graph cut-norm approximation (`G(n, q)` and inhomogeneous `K_j`) in Section 6
(`prop:sharpness` and `prop:fixeddensity`) of
`linear_quasirandomness_clean.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section BernoulliHoeffding

private lemma denom_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ℝ) :
    0 < (1 - q) + q * Real.exp x := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · norm_num
  · have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    positivity

private lemma hoeffding_phi_le_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.log ((1 - q) + q * Real.exp t) - q * t ≤ t ^ 2 / 8 := by
  let d : ℝ → ℝ := fun x ↦ (1 - q) + q * Real.exp x
  let u : ℝ → ℝ := fun x ↦ (q * Real.exp x) / d x
  let ψ : ℝ → ℝ := fun x ↦ u x - q - x / 4
  let g : ℝ → ℝ := fun x ↦ Real.log (d x) - q * x - x ^ 2 / 8
  have hd_pos : ∀ x, 0 < d x := denom_pos hq0 hq1
  have hd_deriv : ∀ x, HasDerivAt d (q * Real.exp x) x := fun x ↦
    ((Real.hasDerivAt_exp x).const_mul q).const_add (1 - q)
  have hqe_deriv : ∀ x, HasDerivAt (fun s ↦ q * Real.exp s) (q * Real.exp x) x := fun x ↦
    (Real.hasDerivAt_exp x).const_mul q
  have hu_deriv : ∀ x, HasDerivAt u (u x * (1 - u x)) x := fun x ↦ by
    have hq := (hqe_deriv x).div (hd_deriv x) (hd_pos x).ne'
    have heq :
        (q * Real.exp x * d x - q * Real.exp x * (q * Real.exp x)) / d x ^ 2 =
          u x * (1 - u x) := by
      have hne : d x ≠ 0 := (hd_pos x).ne'
      dsimp only [u]
      field_simp [hne]
    rwa [heq] at hq
  have hψ_deriv : ∀ x, HasDerivAt ψ (u x * (1 - u x) - 1 / 4) x := fun x ↦
    (((hu_deriv x).sub_const q).sub ((hasDerivAt_id x).div_const 4)).congr_deriv (by ring)
  have hψ_antitone : Antitone ψ :=
    antitone_of_hasDerivAt_nonpos hψ_deriv
      (fun x ↦ show u x * (1 - u x) - 1 / 4 ≤ 0 by nlinarith [sq_nonneg (u x - 1 / 2)])
  have hψ0 : ψ 0 = 0 := by
    have hd0 : d 0 = 1 := by simp [d]
    simp [ψ, u, hd0]
  have hψ_nonpos : ∀ x, 0 ≤ x → ψ x ≤ 0 := fun x hx ↦ hψ0 ▸ hψ_antitone hx
  have hg_deriv : ∀ x, HasDerivAt g (ψ x) x := fun x ↦ by
    have hsq : HasDerivAt (fun s ↦ s ^ 2 / 8) (x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 8 using 1
      ring
    exact ((((hd_deriv x).log (hd_pos x).ne').sub
      ((hasDerivAt_id x).const_mul q)).sub hsq).congr_deriv (by simp only [ψ, u]; ring)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt).continuousOn
  have hg_antitone : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
      (fun x _ ↦ (hg_deriv x).hasDerivWithinAt)
      (fun x hx ↦ hψ_nonpos x (by rw [interior_Ici] at hx; exact hx.le))
  have hg0 : g 0 = 0 := by
    have hd0 : d 0 = 1 := by simp [d]
    simp [g, hd0]
  have hgt : g t ≤ g 0 := hg_antitone (Set.mem_Ici.mpr le_rfl) ht ht
  rw [hg0] at hgt
  dsimp only [g, d] at hgt
  linarith

private lemma hoeffding_phi_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    Real.log ((1 - q) + q * Real.exp t) - q * t ≤ t ^ 2 / 8 := by
  by_cases ht : 0 ≤ t
  · exact hoeffding_phi_le_nonneg hq0 hq1 ht
  · have ht' : 0 ≤ -t := by linarith
    have hq0' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hq1' : 1 - q ≤ 1 := by linarith
    have hphi := hoeffding_phi_le_nonneg hq0' hq1' ht'
    have hmul : (1 - q) + q * Real.exp t =
        Real.exp t * ((1 - (1 - q)) + (1 - q) * Real.exp (-t)) := by
      calc (1 - q) + q * Real.exp t
          = Real.exp t * q + Real.exp t * ((1 - q) * Real.exp (-t)) := by
            rw [← mul_assoc, mul_comm (Real.exp t) (1 - q), mul_assoc, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero, mul_one]
            ring
        _ = Real.exp t * ((1 - (1 - q)) + (1 - q) * Real.exp (-t)) := by ring
    have hpos2 : 0 < (1 - (1 - q)) + (1 - q) * Real.exp (-t) := denom_pos hq0' hq1' (-t)
    rw [hmul, Real.log_mul (Real.exp_pos t).ne' hpos2.ne', Real.log_exp]
    have hsq : (-t) ^ 2 / 8 = t ^ 2 / 8 := by ring
    linarith

private lemma hoeffding_bernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    (1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q)) ≤ Real.exp (t ^ 2 / 8) := by
  have hphi := hoeffding_phi_le hq0 hq1 t
  have hlog : Real.log ((1 - q) + q * Real.exp t) ≤ q * t + t ^ 2 / 8 := by linarith
  have hexp_le : (1 - q) + q * Real.exp t ≤ Real.exp (q * t + t ^ 2 / 8) := by
    calc (1 - q) + q * Real.exp t
        = Real.exp (Real.log ((1 - q) + q * Real.exp t)) :=
          (Real.exp_log (denom_pos hq0 hq1 t)).symm
      _ ≤ Real.exp (q * t + t ^ 2 / 8) := Real.exp_le_exp.mpr hlog
  calc (1 - q) * Real.exp (-t * q) + q * Real.exp (t * (1 - q))
      = Real.exp (-t * q) * ((1 - q) + q * Real.exp t) := by
        have hex : Real.exp (t * (1 - q)) = Real.exp (-t * q) * Real.exp t := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hex]
        ring
    _ ≤ Real.exp (-t * q) * Real.exp (q * t + t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring

end BernoulliHoeffding

section FiniteProductChernoff

private def edgeCoinWeight {E : Type*} [Fintype E] (Q : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then Q e else 1 - Q e

private lemma edgeCoinWeight_nonneg {E : Type*} [Fintype E] {Q : E → ℝ}
    (hQ : ∀ e, Q e ∈ Set.Icc (0 : ℝ) 1) (ω : E → Bool) :
    0 ≤ edgeCoinWeight Q ω := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact (hQ e).1
  · linarith [(hQ e).2]

private lemma sum_edgeCoinWeight_eq_one {E : Type*} [Fintype E] [DecidableEq E] (Q : E → ℝ) :
    ∑ ω : E → Bool, edgeCoinWeight Q ω = 1 := by
  have h : ∏ e : E, ∑ b : Bool, (if b then Q e else 1 - Q e) = 1 :=
    Finset.prod_eq_one fun e _ ↦ by simp
  rw [Finset.prod_univ_sum (fun _ : E ↦ (Finset.univ : Finset Bool))
    (fun e b ↦ if b then Q e else 1 - Q e)] at h
  change (∑ ω ∈ Fintype.piFinset (fun _ : E ↦ (Finset.univ : Finset Bool)),
    edgeCoinWeight Q ω) = 1 at h
  rwa [Fintype.piFinset_univ] at h

private lemma sum_edgeCoinWeight_exp_sum_le {E : Type*} [Fintype E] [DecidableEq E]
    {Q : E → ℝ} (hQ : ∀ e, Q e ∈ Set.Icc (0 : ℝ) 1) (c : E → ℝ) (t : ℝ) :
    ∑ ω : E → Bool, edgeCoinWeight Q ω *
        Real.exp (t * ∑ e : E, c e * ((if ω e then (1 : ℝ) else 0) - Q e)) ≤
      Real.exp (t ^ 2 * (∑ e : E, c e ^ 2) / 8) := by
  have hterm : ∀ ω : E → Bool,
      edgeCoinWeight Q ω * Real.exp (t * ∑ e : E, c e * ((if ω e then (1 : ℝ) else 0) - Q e)) =
        ∏ e : E, (if ω e then Q e else 1 - Q e) *
          Real.exp (t * c e * ((if ω e then (1 : ℝ) else 0) - Q e)) := fun ω ↦ by
    rw [Finset.mul_sum, Real.exp_sum, edgeCoinWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    congr 1
    ring_nf
  simp_rw [hterm]
  have hprod := Finset.prod_univ_sum (fun _ : E ↦ (Finset.univ : Finset Bool))
    (fun e b ↦ (if b then Q e else 1 - Q e) *
      Real.exp (t * c e * ((if b then (1 : ℝ) else 0) - Q e)))
  change (∏ e : E, ∑ b : Bool, (if b then Q e else 1 - Q e) *
      Real.exp (t * c e * ((if b then (1 : ℝ) else 0) - Q e))) =
    ∑ ω ∈ Fintype.piFinset (fun _ : E ↦ (Finset.univ : Finset Bool)),
      ∏ e : E, (if ω e then Q e else 1 - Q e) *
        Real.exp (t * c e * ((if ω e then (1 : ℝ) else 0) - Q e)) at hprod
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  have hfac : ∀ e : E,
      (∑ b : Bool, (if b then Q e else 1 - Q e) *
        Real.exp (t * c e * ((if b then (1 : ℝ) else 0) - Q e))) ≤
        Real.exp ((t * c e) ^ 2 / 8) := fun e ↦ by
    have hsum_bool :
        (∑ b : Bool, (if b then Q e else 1 - Q e) *
          Real.exp (t * c e * ((if b then (1 : ℝ) else 0) - Q e))) =
          (1 - Q e) * Real.exp (-(t * c e) * Q e) + Q e * Real.exp ((t * c e) * (1 - Q e)) := by
      simp
      ring_nf
    rw [hsum_bool]
    exact hoeffding_bernoulli (hQ e).1 (hQ e).2 (t * c e)
  calc ∏ e : E, ∑ b : Bool, (if b then Q e else 1 - Q e) *
          Real.exp (t * c e * ((if b then (1 : ℝ) else 0) - Q e))
      ≤ ∏ e : E, Real.exp ((t * c e) ^ 2 / 8) := by
        refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) (fun e _ ↦ hfac e)
        refine Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ (Real.exp_pos _).le
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hQ e).2]
        · simp only [↓reduceIte]; exact (hQ e).1
    _ = Real.exp (∑ e : E, (t * c e) ^ 2 / 8) := (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (t ^ 2 * (∑ e : E, c e ^ 2) / 8) := by
        congr 1
        rw [← Finset.sum_div, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ by ring

private lemma sum_edgeCoinWeight_gt_le {E : Type*} [Fintype E] [DecidableEq E]
    {Q : E → ℝ} (hQ : ∀ e, Q e ∈ Set.Icc (0 : ℝ) 1) (c : E → ℝ)
    {V η : ℝ} (hV : 0 < V) (hη : 0 ≤ η) (hcV : ∑ e : E, c e ^ 2 ≤ V) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : E → Bool ↦ η < ∑ e : E, c e * ((if ω e then (1 : ℝ) else 0) - Q e)),
        edgeCoinWeight Q ω ≤
      Real.exp (-2 * η ^ 2 / V) := by
  let S : (E → Bool) → ℝ := fun ω ↦ ∑ e : E, c e * ((if ω e then (1 : ℝ) else 0) - Q e)
  let t : ℝ := 4 * η / V
  have ht : 0 ≤ t := by positivity
  have hexp_bound : ∀ ω ∈ Finset.univ.filter (fun ω ↦ η < S ω),
      edgeCoinWeight Q ω ≤ Real.exp (-t * η) * (edgeCoinWeight Q ω * Real.exp (t * S ω)) := by
    intro ω hω
    have hS : η < S ω := (Finset.mem_filter.mp hω).2
    have h1 : 1 ≤ Real.exp (-t * η) * Real.exp (t * S ω) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hmul : t * η ≤ t * S ω := mul_le_mul_of_nonneg_left hS.le ht
      linarith
    calc edgeCoinWeight Q ω
        ≤ edgeCoinWeight Q ω * (Real.exp (-t * η) * Real.exp (t * S ω)) :=
          le_mul_of_one_le_right (edgeCoinWeight_nonneg hQ ω) h1
      _ = Real.exp (-t * η) * (edgeCoinWeight Q ω * Real.exp (t * S ω)) := by ring
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ η < S ω), edgeCoinWeight Q ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ η < S ω),
          Real.exp (-t * η) * (edgeCoinWeight Q ω * Real.exp (t * S ω)) :=
        Finset.sum_le_sum hexp_bound
    _ = Real.exp (-t * η) * ∑ ω ∈ Finset.univ.filter (fun ω ↦ η < S ω),
          edgeCoinWeight Q ω * Real.exp (t * S ω) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-t * η) * ∑ ω : E → Bool, edgeCoinWeight Q ω * Real.exp (t * S ω) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ ↦
          mul_nonneg (edgeCoinWeight_nonneg hQ ω) (Real.exp_pos _).le
    _ ≤ Real.exp (-t * η) * Real.exp (t ^ 2 * (∑ e : E, c e ^ 2) / 8) :=
        mul_le_mul_of_nonneg_left (sum_edgeCoinWeight_exp_sum_le hQ c t) (Real.exp_pos _).le
    _ ≤ Real.exp (-t * η) * Real.exp (t ^ 2 * V / 8) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcV (sq_nonneg t)) (by norm_num)
    _ = Real.exp (-2 * η ^ 2 / V) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        field_simp [hV.ne']
        ring

private lemma sum_union_le_add_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_add_of_nonneg (t i) (s.biUnion t) hf).trans (add_le_add le_rfl ih)

private lemma sum_edgeCoinWeight_abs_gt_le {E : Type*} [Fintype E] [DecidableEq E]
    {Q : E → ℝ} (hQ : ∀ e, Q e ∈ Set.Icc (0 : ℝ) 1) (c : E → ℝ)
    {V η : ℝ} (hV : 0 < V) (hη : 0 ≤ η) (hcV : ∑ e : E, c e ^ 2 ≤ V) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : E → Bool ↦ η < |∑ e : E, c e * ((if ω e then (1 : ℝ) else 0) - Q e)|),
        edgeCoinWeight Q ω ≤
      2 * Real.exp (-2 * η ^ 2 / V) := by
  let S : (E → Bool) → ℝ := fun ω ↦ ∑ e : E, c e * ((if ω e then (1 : ℝ) else 0) - Q e)
  let Fpos := Finset.univ.filter fun ω : E → Bool ↦ η < S ω
  let Fneg := Finset.univ.filter fun ω : E → Bool ↦ η < -S ω
  have hsub : Finset.univ.filter (fun ω : E → Bool ↦ η < |S ω|) ⊆ Fpos ∪ Fneg := by
    intro ω hω
    have hlt : η < |S ω| := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_union]
    rcases lt_abs.mp hlt with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hneg_sum : ∑ ω ∈ Fneg, edgeCoinWeight Q ω ≤ Real.exp (-2 * η ^ 2 / V) := by
    have hSneg : ∀ ω, -S ω = ∑ e : E, (-c e) * ((if ω e then (1 : ℝ) else 0) - Q e) := fun ω ↦ by
      simp [S, Finset.sum_neg_distrib]
    have hFneg : Fneg = Finset.univ.filter
        (fun ω : E → Bool ↦ η < ∑ e : E, (-c e) * ((if ω e then (1 : ℝ) else 0) - Q e)) := by
      ext ω
      simp [Fneg, hSneg]
    rw [hFneg]
    refine sum_edgeCoinWeight_gt_le hQ (-c) hV hη ?_
    simpa [neg_sq] using hcV
  have hpos_sum : ∑ ω ∈ Fpos, edgeCoinWeight Q ω ≤ Real.exp (-2 * η ^ 2 / V) :=
    sum_edgeCoinWeight_gt_le hQ c hV hη hcV
  calc ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool ↦ η < |S ω|), edgeCoinWeight Q ω
      ≤ ∑ ω ∈ Fpos ∪ Fneg, edgeCoinWeight Q ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ edgeCoinWeight_nonneg hQ ω
    _ ≤ (∑ ω ∈ Fpos, edgeCoinWeight Q ω) + ∑ ω ∈ Fneg, edgeCoinWeight Q ω :=
        sum_union_le_add_of_nonneg Fpos Fneg (edgeCoinWeight_nonneg hQ)
    _ ≤ Real.exp (-2 * η ^ 2 / V) + Real.exp (-2 * η ^ 2 / V) := add_le_add hpos_sum hneg_sum
    _ = 2 * Real.exp (-2 * η ^ 2 / V) := by ring

end FiniteProductChernoff

section GraphCutNormSampling

/-- Simple graph on `V` determined by a Boolean edge-indicator map `ω` on non-diagonal
unordered vertex pairs `{e : Sym2 V // ¬ e.IsDiag}`. -/
def sampleSimpleGraph {V : Type*} (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) : SimpleGraph V where
  Adj x y := ∃ h : x ≠ y, ω ⟨s(x, y), fun hd ↦ h (Sym2.mk_isDiag_iff.mp hd)⟩ = true
  symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Decidability of adjacency in `sampleSimpleGraph`. -/
instance instDecidableRelSampleSimpleGraph {V : Type*} [DecidableEq V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) : DecidableRel (sampleSimpleGraph ω).Adj :=
  fun x y ↦
    if h : x = y then
      isFalse fun h' ↦ h'.1 h
    else
      decidable_of_iff
        (ω ⟨s(x, y), fun hd ↦ h (Sym2.mk_isDiag_iff.mp hd)⟩ = true)
        ⟨fun hw ↦ ⟨h, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩

/-- Multiplicity `∈ {0, 1, 2}` of an unordered pair `s(a, b)` in the ordered product `A × B`. -/
def pairCoeff {V : Type*} [DecidableEq V] (A B : Finset V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ (if a ∈ A ∧ b ∈ B then (1 : ℝ) else 0) +
    (if b ∈ A ∧ a ∈ B then 1 else 0), fun _a _b ↦ add_comm _ _⟩ e

@[simp]
theorem pairCoeff_mk {V : Type*} [DecidableEq V] (A B : Finset V) (a b : V) :
    pairCoeff A B s(a, b) = (if a ∈ A ∧ b ∈ B then (1 : ℝ) else 0) +
      (if b ∈ A ∧ a ∈ B then 1 else 0) :=
  rfl

private lemma pairCoeff_sq_le_four {V : Type*} [DecidableEq V] (A B : Finset V) (e : Sym2 V) :
    pairCoeff A B e ^ 2 ≤ 4 := by
  induction e using Sym2.ind with
  | _ a b =>
    have h0 : 0 ≤ pairCoeff A B s(a, b) := by simp only [pairCoeff_mk]; split_ifs <;> norm_num
    have h2 : pairCoeff A B s(a, b) ≤ 2 := by simp only [pairCoeff_mk]; split_ifs <;> norm_num
    nlinarith

private lemma card_nonDiag_sym2 {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card {e : Sym2 V // ¬ e.IsDiag} = (Fintype.card V).choose 2 := by
  have h : Fintype.card {e : Sym2 V // ¬ e.IsDiag} =
      Fintype.card (Sym2.diagSetᶜ : Set (Sym2 V)) :=
    Fintype.card_congr
      { toFun := fun e ↦ ⟨e.1, by simp [Sym2.diagSet_eq_setOfPred_isDiag]⟩
        invFun := fun e ↦ ⟨e.1, by simpa [Sym2.diagSet_eq_setOfPred_isDiag] using e.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [h, Sym2.card_diagSet_compl]

private lemma sum_offDiag_pairCoeff_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) :
    ∑ e : {e : Sym2 V // ¬ e.IsDiag}, pairCoeff A B e.1 ^ 2 ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
  have h1 : ∑ e : {e : Sym2 V // ¬ e.IsDiag}, pairCoeff A B e.1 ^ 2 ≤
      ∑ _e : {e : Sym2 V // ¬ e.IsDiag}, (4 : ℝ) :=
    Finset.sum_le_sum fun e _ ↦ pairCoeff_sq_le_four A B e.1
  have h2 : (∑ _e : {e : Sym2 V // ¬ e.IsDiag}, (4 : ℝ)) =
      4 * ((Fintype.card V).choose 2 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, card_nonDiag_sym2, nsmul_eq_mul, mul_comm]
  have hchoose : 2 * (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
    rw [Nat.choose_two_right]
    nlinarith [Nat.mul_div_le (Fintype.card V * (Fintype.card V - 1)) 2,
      Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)]
  have hchooseR : 2 * ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hchoose
  linarith

/-- Sum of a symmetric off-diagonal kernel `f : Sym2 V → ℝ` over `A × B` rewritten in terms of
unordered off-diagonal pairs `{e : Sym2 V // ¬ e.IsDiag}`. -/
theorem sum_offDiag_pair_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (f : Sym2 V → ℝ) :
    (∑ x ∈ A, ∑ y ∈ B, if x = y then (0 : ℝ) else f s(x, y)) =
      ∑ e : {e : Sym2 V // ¬ e.IsDiag}, pairCoeff A B e.1 * f e.1 := by
  let S : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2)
  let T : Finset (Sym2 V) := Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag)
  have hL : (∑ x ∈ A, ∑ y ∈ B, if x = y then (0 : ℝ) else f s(x, y)) =
      ∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hA : ∑ x ∈ A, ∑ y ∈ B, (if x = y then (0 : ℝ) else f s(x, y)) =
        ∑ x : V, ∑ y : V,
          if x ≠ y then (if x ∈ A ∧ y ∈ B then f s(x, y) else 0) else 0 := by
      have hsub : ∀ x : V,
          (∑ y ∈ B, if x = y then (0 : ℝ) else f s(x, y)) =
            ∑ y : V, if y ∈ B then (if x = y then 0 else f s(x, y)) else 0 := by
        intro x
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
      have houter : (∑ x ∈ A, ∑ y ∈ B, if x = y then (0 : ℝ) else f s(x, y)) =
          ∑ x : V, if x ∈ A then
            (∑ y : V, if y ∈ B then (if x = y then 0 else f s(x, y)) else 0) else 0 := by
        simp_rw [hsub]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      rw [houter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ B <;> by_cases hxy : x = y <;> simp [hy, hxy]
      · simp only [hx, ↓reduceIte]
        exact (Finset.sum_eq_zero fun y _ ↦ by by_cases hxy : x = y <;> simp [hxy]).symm
    exact hA
  have hswap : (∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0)) =
      ∑ p ∈ S, (if p.2 ∈ A ∧ p.1 ∈ B then f s(p.1, p.2) else 0) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro p _
      simp only [Sym2.eq_swap]
  have htwoL : 2 * (∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0)) =
      ∑ p ∈ S, pairCoeff A B s(p.1, p.2) * f s(p.1, p.2) := by
    calc 2 * (∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0))
        = (∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0)) +
            ∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0) := two_mul _
      _ = (∑ p ∈ S, (if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0)) +
            ∑ p ∈ S, (if p.2 ∈ A ∧ p.1 ∈ B then f s(p.1, p.2) else 0) := by
          rw [← hswap]
      _ = ∑ p ∈ S, ((if p.1 ∈ A ∧ p.2 ∈ B then f s(p.1, p.2) else 0) +
            (if p.2 ∈ A ∧ p.1 ∈ B then f s(p.1, p.2) else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ p ∈ S, pairCoeff A B s(p.1, p.2) * f s(p.1, p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [pairCoeff, Sym2.lift_mk]
          split_ifs <;> ring
  have hmap : ∀ p ∈ S, s(p.1, p.2) ∈ T := fun p hp ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hp ⊢
    exact hp
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := T)
    (g := fun p : V × V ↦ s(p.1, p.2)) hmap (fun p ↦ pairCoeff A B s(p.1, p.2) * f s(p.1, p.2))
  have hfib_eval : ∀ e ∈ T,
      (∑ p ∈ S.filter (fun p : V × V ↦ s(p.1, p.2) = e),
        pairCoeff A B s(p.1, p.2) * f s(p.1, p.2)) =
        2 * (pairCoeff A B e * f e) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        exact he
      have hpair : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hne_pair : (a, b) ≠ (b, a) := fun h ↦ hab (congrArg Prod.fst h)
      rw [hpair, Finset.sum_pair hne_pair]
      simp only [Sym2.eq_swap]
      ring
  have hR : ∑ p ∈ S, pairCoeff A B s(p.1, p.2) * f s(p.1, p.2) =
      2 * ∑ e : {e : Sym2 V // ¬ e.IsDiag}, pairCoeff A B e.1 * f e.1 := by
    rw [← hfib, Finset.sum_congr rfl hfib_eval, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_coe_sort T]
    refine Fintype.sum_equiv
      { toFun := fun e ↦ ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
        invFun := fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
      _ _ (fun _ ↦ rfl)
  rw [hL]
  linarith

private lemma edgePairCount_sampleSimpleGraph {V : Type*} [DecidableEq V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (A B : Finset V) :
    (edgePairCount (sampleSimpleGraph ω) A B : ℝ) =
      ∑ x ∈ A, ∑ y ∈ B,
        if h : x = y then 0
        else if ω ⟨s(x, y), fun hd ↦ h (Sym2.mk_isDiag_iff.mp hd)⟩ then (1 : ℝ) else 0 := by
  rw [edgePairCount_def]
  let e : {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ (sampleSimpleGraph ω).Adj p.1 p.2} ≃
      ↥((A ×ˢ B).filter fun p : V × V ↦ (sampleSimpleGraph ω).Adj p.1 p.2) :=
    { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.2.1, p.2.2.1⟩,
        p.2.2.2⟩⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1,
        (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Nat.card {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ (sampleSimpleGraph ω).Adj p.1 p.2} =
      ((A ×ˢ B).filter fun p : V × V ↦ (sampleSimpleGraph ω).Adj p.1 p.2).card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · simp [sampleSimpleGraph, hxy]
  · simp only [hxy, ↓reduceDIte]
    cases hω : ω ⟨s(x, y), fun hd ↦ hxy (Sym2.mk_isDiag_iff.mp hd)⟩
    · simp [sampleSimpleGraph, hω]
    · simp [sampleSimpleGraph, hxy, hω]

/-- Existence of a finite simple graph whose adjacency graphon approximates a given graphon `K`
within `ε` in cut norm, proved by Hoeffding's inequality and a union bound over rectangles. -/
theorem exists_simpleGraph_cutNorm_sub_le {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (K : Graphon V (uniformOn Set.univ)) {ε : ℝ} (hε : 0 < ε)
    (hn_diag : 2 / ε ≤ (Fintype.card V : ℝ))
    (hprob : 2 * (4 : ℝ) ^ Fintype.card V *
      Real.exp (-ε ^ 2 * (Fintype.card V : ℝ) ^ 2 / 4) < 1) :
    ∃ (G : SimpleGraph V) (dec : DecidableRel G.Adj),
      let _inst : DecidableRel G.Adj := dec
      cutNorm (uniformOn Set.univ) ((adjGraphon G).toSymmKernel - K.toSymmKernel) ≤ ε := by
  classical
  let E := {e : Sym2 V // ¬ e.IsDiag}
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let Qsym : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦ K x y, fun x y ↦ K.symm x y⟩
  let Q : E → ℝ := fun e ↦ Qsym e.1
  have hQ_mem : ∀ e : E, Q e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ x y => exact K.mem_Icc x y
  let η : ℝ := ε * (n : ℝ) ^ 2 / 2
  have hη : 0 ≤ η := by positivity
  have hV : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  let S : (Finset V × Finset V) → (E → Bool) → ℝ := fun p ω ↦
    ∑ e : E, pairCoeff p.1 p.2 e.1 * ((if ω e then (1 : ℝ) else 0) - Q e)
  let badPair : (Finset V × Finset V) → Finset (E → Bool) := fun p ↦
    Finset.univ.filter fun ω : E → Bool ↦ η < |S p ω|
  let badAll : Finset (E → Bool) :=
    (Finset.univ : Finset (Finset V × Finset V)).biUnion badPair
  have hbad_pair : ∀ p : Finset V × Finset V,
      ∑ ω ∈ badPair p, edgeCoinWeight Q ω ≤ 2 * Real.exp (-ε ^ 2 * (n : ℝ) ^ 2 / 4) := by
    intro p
    have hle := sum_edgeCoinWeight_abs_gt_le hQ_mem (fun e : E ↦ pairCoeff p.1 p.2 e.1)
      hV hη (sum_offDiag_pairCoeff_sq_le p.1 p.2)
    have hexp : -2 * η ^ 2 / (2 * (n : ℝ) ^ 2) = -ε ^ 2 * (n : ℝ) ^ 2 / 4 := by
      dsimp only [η]
      field_simp [hn_ne]
      ring
    rwa [hexp] at hle
  have hbad_all : ∑ ω ∈ badAll, edgeCoinWeight Q ω < 1 := by
    have hcard_pairs : ((Finset.univ : Finset (Finset V × Finset V)).card : ℝ) = (4 : ℝ) ^ n := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset]
      push_cast
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    calc ∑ ω ∈ badAll, edgeCoinWeight Q ω
        ≤ ∑ p : Finset V × Finset V, ∑ ω ∈ badPair p, edgeCoinWeight Q ω :=
          sum_biUnion_le_sum_of_nonneg Finset.univ badPair (edgeCoinWeight_nonneg hQ_mem)
      _ ≤ ∑ _p : Finset V × Finset V, (2 * Real.exp (-ε ^ 2 * (n : ℝ) ^ 2 / 4)) :=
          Finset.sum_le_sum fun p _ ↦ hbad_pair p
      _ = (4 : ℝ) ^ n * (2 * Real.exp (-ε ^ 2 * (n : ℝ) ^ 2 / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_pairs]
      _ = 2 * (4 : ℝ) ^ n * Real.exp (-ε ^ 2 * (n : ℝ) ^ 2 / 4) := by ring
      _ < 1 := hprob
  have hex_good : ∃ ω : E → Bool, ω ∉ badAll := by
    by_contra hnone
    push Not at hnone
    have hfull : badAll = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
    rw [hfull, sum_edgeCoinWeight_eq_one] at hbad_all
    exact lt_irrefl 1 hbad_all
  obtain ⟨ω, hω⟩ := hex_good
  have hgood : ∀ A B : Finset V, |S (A, B) ω| ≤ η := by
    intro A B
    have hnot : ω ∉ badPair (A, B) := fun hm ↦
      hω (Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_univ _, hm⟩)
    simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  refine ⟨sampleSimpleGraph ω, instDecidableRelSampleSimpleGraph ω, ?_⟩
  let _inst : DecidableRel (sampleSimpleGraph ω).Adj := instDecidableRelSampleSimpleGraph ω
  refine cutNorm_le _ fun A_set _ B_set _ ↦ ?_
  let A : Finset V := A_set.toFinite.toFinset
  let B : Finset V := B_set.toFinite.toFinset
  have hA_coe : (A : Set V) = A_set := A_set.toFinite.coe_toFinset
  have hB_coe : (B : Set V) = B_set := B_set.toFinite.coe_toFinset
  rw [← hA_coe, ← hB_coe, SymmKernel.rectIntegral_uniformOn_univ]
  have hsum_num :
      ∑ x ∈ A, ∑ y ∈ B, ((adjGraphon (sampleSimpleGraph ω)).toSymmKernel - K.toSymmKernel) x y =
        (edgePairCount (sampleSimpleGraph ω) A B : ℝ) - ∑ x ∈ A, ∑ y ∈ B, K x y := by
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel, adjGraphon_apply,
      Finset.sum_sub_distrib]
    congr 1
    rw [edgePairCount_sampleSimpleGraph]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [sampleSimpleGraph, hxy]
    · simp only [hxy, ↓reduceDIte]
      cases hωe : ω ⟨s(x, y), fun hd ↦ hxy (Sym2.mk_isDiag_iff.mp hd)⟩
      · simp [sampleSimpleGraph, hωe]
      · simp [sampleSimpleGraph, hxy, hωe]
  have hS_eq : S (A, B) ω =
      (edgePairCount (sampleSimpleGraph ω) A B : ℝ) -
        ∑ x ∈ A, ∑ y ∈ B, if x = y then 0 else K x y := by
    let f : Sym2 V → ℝ := fun e ↦
      if h : ¬ e.IsDiag then (if ω ⟨e, h⟩ then (1 : ℝ) else 0) - Qsym e else 0
    have hS' : S (A, B) ω = ∑ e : E, pairCoeff A B e.1 * f e.1 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [f, Q, e.2]
    rw [hS', ← sum_offDiag_pair_eq A B f, edgePairCount_sampleSimpleGraph, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [hxy]
    · have hnd : ¬ s(x, y).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hxy
      simp [hxy, f, hnd, Qsym]
  have hdiag_le : |∑ x ∈ A, ∑ y ∈ B, (if x = y then K x y else 0)| ≤ (n : ℝ) := by
    calc |∑ x ∈ A, ∑ y ∈ B, (if x = y then K x y else 0)|
        ≤ ∑ x ∈ A, |∑ y ∈ B, (if x = y then K x y else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, |if x = y then K x y else 0| :=
          Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ A, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hxB : x ∈ B
          · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx.symm])
              (fun hx ↦ absurd hxB hx)]
            simp only [↓reduceIte, abs_of_nonneg (K.nonneg x x)]
            exact K.le_one x x
          · have hzero : ∑ y ∈ B, |if x = y then K x y else 0| = 0 :=
              Finset.sum_eq_zero fun y hy ↦ by
                have hne : x ≠ y := fun h ↦ hxB (h ▸ hy)
                simp [hne]
            rw [hzero]
            exact zero_le_one
      _ = (A.card : ℝ) := by simp
      _ ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ A
  have hdiff_split :
      (edgePairCount (sampleSimpleGraph ω) A B : ℝ) - ∑ x ∈ A, ∑ y ∈ B, K x y =
        S (A, B) ω - ∑ x ∈ A, ∑ y ∈ B, (if x = y then K x y else 0) := by
    rw [hS_eq]
    have hsplit : ∑ x ∈ A, ∑ y ∈ B, K x y =
        (∑ x ∈ A, ∑ y ∈ B, (if x = y then 0 else K x y)) +
          ∑ x ∈ A, ∑ y ∈ B, (if x = y then K x y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    linarith
  have h1n : (n : ℝ) / (n : ℝ) ^ 2 ≤ ε / 2 := by
    have hn_diag' : 2 / ε ≤ (n : ℝ) := hn_diag
    have hinv : (n : ℝ)⁻¹ ≤ ε / 2 := by
      have h2 : 2 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_diag'
      rw [inv_le_iff_one_le_mul₀ hn_pos]
      linarith
    have heq : (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ)⁻¹ := by field_simp [hn_ne]
    rwa [heq]
  rw [hsum_num, abs_div, abs_of_pos (sq_pos_of_pos hn_pos), hdiff_split]
  calc |S (A, B) ω - ∑ x ∈ A, ∑ y ∈ B, (if x = y then K x y else 0)| / (n : ℝ) ^ 2
      ≤ (|S (A, B) ω| + |∑ x ∈ A, ∑ y ∈ B, (if x = y then K x y else 0)|) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
    _ ≤ (η + n) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (add_le_add (hgood A B) hdiag_le) (sq_nonneg _)
    _ = ε / 2 + n / (n : ℝ) ^ 2 := by
        dsimp only [η]
        field_simp [hn_ne]
    _ ≤ ε / 2 + ε / 2 := add_le_add_right h1n (ε / 2)
    _ = ε := by ring

/-- Existence of an arbitrarily large multiple `n` of `M` exceeding `N₀`, `C`, and `2 / ε`
such that the Hoeffding union-bound failure probability `2 * 4^n * exp(-ε^2 n^2 / 4)` is `< 1`. -/
theorem hoeffding_threshold_nat {ε : ℝ} (hε : 0 < ε) (M N₀ : ℕ) (hM : 0 < M) (C : ℝ) :
    ∃ n : ℕ, N₀ < n ∧ 0 < n ∧ M ∣ n ∧ C ≤ (n : ℝ) ∧ 2 / ε ≤ (n : ℝ) ∧
      2 * (4 : ℝ) ^ n * Real.exp (-ε ^ 2 * (n : ℝ) ^ 2 / 4) < 1 := by
  let B : ℝ := max (max (N₀ + 1 : ℝ) 1)
    (max C (max (2 / ε) (4 * (Real.log 4 + 1) / ε ^ 2)))
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let n : ℕ := M * k
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hk_ge_B : B ≤ (n : ℝ) := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := by
      dsimp only [n]
      push_cast
      exact le_mul_of_one_le_left (Nat.cast_nonneg k) hM1
    exact hk.le.trans hkn
  have hN0_le : (N₀ + 1 : ℝ) ≤ (n : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hk_ge_B
  have h1_le : (1 : ℝ) ≤ (n : ℝ) :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hk_ge_B
  have hC_le : C ≤ (n : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk_ge_B
  have h2ε_le : 2 / ε ≤ (n : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hk_ge_B
  have hlog_le : 4 * (Real.log 4 + 1) / ε ^ 2 ≤ (n : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hk_ge_B
  have h4n : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.exp_nat_mul]
  have harg : (n : ℝ) * Real.log 4 + (-ε ^ 2 * (n : ℝ) ^ 2 / 4) ≤ -1 := by
    have hmul : 4 * (Real.log 4 + 1) ≤ ε ^ 2 * (n : ℝ) :=
      (div_le_iff₀' (sq_pos_of_pos hε)).mp hlog_le
    have hdiff : Real.log 4 - ε ^ 2 * (n : ℝ) / 4 ≤ -1 := by linarith
    rw [show (n : ℝ) * Real.log 4 + (-ε ^ 2 * (n : ℝ) ^ 2 / 4) =
      (n : ℝ) * (Real.log 4 - ε ^ 2 * (n : ℝ) / 4) by ring]
    nlinarith
  have hprob : 2 * (4 : ℝ) ^ n * Real.exp (-ε ^ 2 * (n : ℝ) ^ 2 / 4) < 1 := by
    rw [h4n, mul_assoc, ← Real.exp_add]
    have h1 : Real.exp ((n : ℝ) * Real.log 4 + (-ε ^ 2 * (n : ℝ) ^ 2 / 4)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr harg
    have h3 : 2 * (Real.exp 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith [Real.exp_neg 1]
  exact ⟨n, by exact_mod_cast hN0_le, by exact_mod_cast h1_le,
    dvd_mul_right M k, hC_le, h2ε_le, hprob⟩

end GraphCutNormSampling

end Papers.arxiv_2610_39317

end
