module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, "Proximity operator
   of the weighted squared $\ell_{2,\infty}$ norm with applications", arXiv:2609.30237,
   https://arxiv.org/abs/2609.30237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30237.Defs

/-!
# Proximity Operator of the Weighted Squared $\ell_{2,\infty}$ Norm (Convex Case)

Unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Section 2.1 of *Proximity operator of the weighted squared $\ell_{2,\infty}$ norm
with applications* (`arXiv:2609.30237`):

- Properness, lower semicontinuity, and epigraph convexity of the extended-real weighted squared
  $\ell_{2,\infty}$ norm `z ↦ (weightedL2InftySq ω z : EReal)`.
- Nonnegativity and trivial zero-input maximizers of the simplex auxiliary objective
  `convexAuxObj`.
- Proposition 2.1 (`proximalMap_weightedL2InftySq_eq`): characterization of `prox_{λ f}(x)` via
  a maximizer `pBar` of `convexAuxObj` over `Optimization.stdSimplex (Fin N)`.
- Proposition 2.2 (`convexThresholdPred_last`, `convexThresholdIdx_spec`,
  `convexSimplexSol_mem_stdSimplex`, `isMaxOn_convexAuxObj_convexSimplexSol`): closed-form
  active-set solution of the auxiliary simplex problem, together with the explicit closed-form
  proximity operator `proximalMap_weightedL2InftySq_zero` and
  `proximalMap_weightedL2InftySq_closed_form`.

## Main declarations

- `Papers.arxiv_2609_30237.isProper_weightedL2InftySq`,
  `Papers.arxiv_2609_30237.lowerSemicontinuous_weightedL2InftySq`,
  `Papers.arxiv_2609_30237.convex_epigraph_weightedL2InftySq`.
- `Papers.arxiv_2609_30237.convexAuxObj_nonneg_of_mem_stdSimplex`,
  `Papers.arxiv_2609_30237.isMaxOn_convexAuxObj_of_eq_zero`.
- `Papers.arxiv_2609_30237.proximalMap_weightedL2InftySq_eq`.
- `Papers.arxiv_2609_30237.convexThresholdPred_last`,
  `Papers.arxiv_2609_30237.convexThresholdIdx_spec`,
  `Papers.arxiv_2609_30237.convexSimplexSol_mem_stdSimplex`,
  `Papers.arxiv_2609_30237.isMaxOn_convexAuxObj_convexSimplexSol`.
- `Papers.arxiv_2609_30237.proximalMap_weightedL2InftySq_zero`,
  `Papers.arxiv_2609_30237.proximalMap_weightedL2InftySq_closed_form`.

## Source correspondence

Corresponds to `main_prox.tex`, Section 2.1 (`arXiv:2609.30237`):
- Proposition 2.1 (`\label{prox_conv_1}`, lines 132–167): `proximalMap_weightedL2InftySq_eq`.
- Remark on $\alpha = 0$ (line 168): `isMaxOn_convexAuxObj_of_eq_zero`,
  `proximalMap_weightedL2InftySq_zero`.
- Proposition 2.2 (`\label{p_convex}`,
  lines 169–221): `convexThresholdPred_last`, `convexThresholdIdx_spec`,
  `convexSimplexSol_mem_stdSimplex`, `isMaxOn_convexAuxObj_convexSimplexSol`,
  `proximalMap_weightedL2InftySq_closed_form`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_30237

/-! ### Basic properties of `weightedL2InftySq` and `convexAuxObj` -/

section BasicProperties

/-- The extended-real weighted squared $\ell_{2,\infty}$ functional is proper. -/
theorem isProper_weightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) :
    TauCeti.IsProper (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) :=
  TauCeti.isProper_coe (weightedL2InftySq ω)

/-- The extended-real weighted squared $\ell_{2,\infty}$ functional is lower semicontinuous. -/
theorem lowerSemicontinuous_weightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) :
    LowerSemicontinuous (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_weightedL2InftySq ω)).lowerSemicontinuous

/-- When all weights `ω i` are nonnegative, the extended-real epigraph of `weightedL2InftySq ω`
is convex. -/
theorem convex_epigraph_weightedL2InftySq {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 ≤ ω i) :
    Convex ℝ {p : BlockSpace N n × ℝ | (weightedL2InftySq ω p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  dsimp only [mem_ofPred_eq] at hp hq ⊢
  rw [EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := (convexOn_weightedL2InftySq (n := n) hω).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  calc weightedL2InftySq ω (a • p.1 + b • q.1)
      ≤ a * weightedL2InftySq ω p.1 + b * weightedL2InftySq ω q.1 := hconv
    _ ≤ a * p.2 + b * q.2 := by gcongr

/-- On the probability simplex, `convexAuxObj α lam p` is nonnegative whenever `α ≥ 0` and
`lam > 0`. -/
theorem convexAuxObj_nonneg_of_mem_stdSimplex {N : ℕ} {α lam : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hlam : ∀ i, 0 < lam i)
    {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ Optimization.stdSimplex (Fin N)) :
    0 ≤ convexAuxObj α lam p := by
  rw [convexAuxObj_def]
  have hp_nonneg : ∀ i, 0 ≤ p i := (Optimization.mem_stdSimplex_iff.1 hp).1
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hden : 0 < 1 + 2 * lam i * p i := by nlinarith [hlam i, hp_nonneg i]
  exact div_nonneg (mul_nonneg (hα i) (hp_nonneg i)) hden.le

/-- When `α = 0`, every point of the probability simplex maximizes `convexAuxObj α lam`. -/
theorem isMaxOn_convexAuxObj_of_eq_zero {N : ℕ} {α lam : Fin N → ℝ} (hα : ∀ i, α i = 0) :
    ∀ p ∈ Optimization.stdSimplex (Fin N),
      IsMaxOn (convexAuxObj α lam) (Optimization.stdSimplex (Fin N)) p := by
  intro p _ q _
  simp [convexAuxObj_def, hα]

end BasicProperties

/-! ### Proposition 2.1: Proximal characterization via the auxiliary simplex problem -/

section Proposition21

private lemma single_block_quad_complete {n : ℕ} {w l p : ℝ} (hl : 0 < l) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (xi yi : EuclideanSpace ℝ (Fin n)) :
    p * w * ‖yi‖ ^ 2 + ‖xi - yi‖ ^ 2 / (2 * l) =
      ((1 + 2 * (l * w) * p) / (2 * l)) *
          ‖yi - (1 / (1 + 2 * (l * w) * p)) • xi‖ ^ 2 +
        (w * ‖xi‖ ^ 2) * p / (1 + 2 * (l * w) * p) := by
  set d := 1 + 2 * (l * w) * p
  have hprod : 0 ≤ (l * w) * p := mul_nonneg (mul_nonneg hl.le hw) hp
  have hd : 0 < d := by dsimp [d]; linarith
  have hsub1 : ‖xi - yi‖ ^ 2 = ‖xi‖ ^ 2 - 2 * ⟪xi, yi⟫ + ‖yi‖ ^ 2 :=
    norm_sub_sq_real xi yi
  have hsub2 : ‖yi - (1 / d) • xi‖ ^ 2 =
      ‖yi‖ ^ 2 - 2 * (1 / d) * ⟪xi, yi⟫ + (1 / d) ^ 2 * ‖xi‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm yi xi, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
  rw [hsub1, hsub2]
  have hd_ne : d ≠ 0 := hd.ne'
  have hl_ne : l ≠ 0 := hl.ne'
  have hd_def : d = 1 + 2 * (l * w) * p := rfl
  field_simp
  rw [hd_def]
  ring

private lemma convexAuxObj_le_sum_weighted_sq_add_dist {N n : ℕ} {ω : Fin N → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {lam : ℝ≥0} (hlam : 0 < lam) (x y : BlockSpace N n)
    {p : EuclideanSpace ℝ (Fin N)} (hp : ∀ i, 0 ≤ p i) :
    convexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ (lam : ℝ) * ω i) p ≤
      ∑ i : Fin N, p i * (ω i * ‖y i‖ ^ 2) + ‖x - y‖ ^ 2 / (2 * (lam : ℝ)) := by
  have hl : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  rw [convexAuxObj_def, blockSpace_norm_sq, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomp := single_block_quad_complete hl (hp i) (hω i) (x i) (y i)
  have hnonneg :
      0 ≤ ((1 + 2 * ((lam : ℝ) * ω i) * p i) / (2 * (lam : ℝ))) *
        ‖y i - (1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i‖ ^ 2 := by
    have hd : 0 ≤ 1 + 2 * ((lam : ℝ) * ω i) * p i := by
      have : 0 ≤ (lam : ℝ) * ω i * p i := mul_nonneg (mul_nonneg hl.le (hω i)) (hp i)
      linarith
    positivity
  have hlin : p i * ω i * ‖y i‖ ^ 2 + ‖(x - y) i‖ ^ 2 / (2 * (lam : ℝ)) =
      p i * (ω i * ‖y i‖ ^ 2) + ‖x i - y i‖ ^ 2 / (2 * (lam : ℝ)) := by
    simp [mul_assoc]
  linarith

private lemma convexAuxObj_eq_sum_weighted_sq_add_dist {N n : ℕ} {ω : Fin N → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {lam : ℝ≥0} (hlam : 0 < lam) (x : BlockSpace N n)
    {p : EuclideanSpace ℝ (Fin N)} (hp : ∀ i, 0 ≤ p i) :
    convexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ (lam : ℝ) * ω i) p =
      ∑ i : Fin N,
          p i * (ω i *
            ‖((1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i)‖ ^ 2) +
        ‖x - WithLp.toLp 2 (fun i ↦
            (1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i)‖ ^ 2 / (2 * (lam : ℝ)) := by
  have hl : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  rw [convexAuxObj_def, blockSpace_norm_sq, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set yp : BlockSpace N n :=
    WithLp.toLp 2 (fun j ↦ (1 / (1 + 2 * ((lam : ℝ) * ω j) * p j)) • x j)
  have hcomp := single_block_quad_complete hl (hp i) (hω i) (x i) (yp i)
  have hyp : yp i = (1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i := rfl
  rw [hyp, sub_self, norm_zero] at hcomp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hcomp
  have hlin : p i * ω i * ‖(1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i‖ ^ 2 +
        ‖(x - yp) i‖ ^ 2 / (2 * (lam : ℝ)) =
      p i * (ω i * ‖(1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i‖ ^ 2) +
        ‖x i - (1 / (1 + 2 * ((lam : ℝ) * ω i) * p i)) • x i‖ ^ 2 / (2 * (lam : ℝ)) := by
    simp only [PiLp.sub_apply, hyp]; ring
  linarith

private lemma rat_diff_eq (α L a b t : ℝ) (ha : 1 + 2 * L * a ≠ 0)
    (htab : 1 + 2 * L * ((1 - t) * a + t * b) ≠ 0) :
    α * ((1 - t) * a + t * b) / (1 + 2 * L * ((1 - t) * a + t * b)) -
        α * a / (1 + 2 * L * a) =
      t * ((b - a) * α / ((1 + 2 * L * a) * (1 + 2 * L * ((1 - t) * a + t * b)))) := by
  rw [div_sub_div _ _ htab ha, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero htab ha) (mul_ne_zero ha htab)]
  ring

private lemma first_order_opt_convexAuxObj {N : ℕ} {α lam : Fin N → ℝ}
    (hlam : ∀ i, 0 < lam i) {pBar p : EuclideanSpace ℝ (Fin N)}
    (hpBar : pBar ∈ Optimization.stdSimplex (Fin N))
    (hp : p ∈ Optimization.stdSimplex (Fin N))
    (hmax : IsMaxOn (convexAuxObj α lam) (Optimization.stdSimplex (Fin N)) pBar) :
    ∑ i : Fin N, (p i - pBar i) * (α i / (1 + 2 * lam i * pBar i) ^ 2) ≤ 0 := by
  have hpBar_nn : ∀ i, 0 ≤ pBar i := (Optimization.mem_stdSimplex_iff.1 hpBar).1
  have hp_nn : ∀ i, 0 ≤ p i := (Optimization.mem_stdSimplex_iff.1 hp).1
  let f : ℕ → ℝ := fun k ↦
    ∑ i : Fin N,
      let t : ℝ := 1 / ((k : ℝ) + 1)
      (p i - pBar i) * α i /
        ((1 + 2 * lam i * pBar i) * (1 + 2 * lam i * ((1 - t) * pBar i + t * p i)))
  have hf_nonpos : ∀ k : ℕ, f k ≤ 0 := by
    intro k
    set t : ℝ := 1 / ((k : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht_le
    have hpt_mem : (1 - t) • pBar + t • p ∈ Optimization.stdSimplex (Fin N) :=
      Optimization.convex_stdSimplex hpBar hp h1t ht_pos.le (sub_add_cancel 1 t)
    have hle : convexAuxObj α lam ((1 - t) • pBar + t • p) ≤ convexAuxObj α lam pBar :=
      hmax hpt_mem
    have hdiff : convexAuxObj α lam ((1 - t) • pBar + t • p) - convexAuxObj α lam pBar =
        t * f k := by
      simp only [convexAuxObj_def, f, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hden1 : 0 < 1 + 2 * lam i * pBar i := by nlinarith [hlam i, hpBar_nn i]
      have hden2 : 0 < 1 + 2 * lam i * ((1 - t) * pBar i + t * p i) := by
        have hcomb : 0 ≤ (1 - t) * pBar i + t * p i := by nlinarith [hpBar_nn i, hp_nn i]
        nlinarith [hlam i]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [rat_diff_eq (α i) (lam i) (pBar i) (p i) t hden1.ne' hden2.ne']
    have htf : t * f k ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right htf ht_pos
  have ht_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hterm_lim : ∀ i : Fin N, Tendsto (fun k : ℕ ↦
      let t : ℝ := 1 / ((k : ℝ) + 1)
      (p i - pBar i) * α i /
        ((1 + 2 * lam i * pBar i) * (1 + 2 * lam i * ((1 - t) * pBar i + t * p i))))
      atTop (𝓝 ((p i - pBar i) * (α i / (1 + 2 * lam i * pBar i) ^ 2))) := by
    intro i
    have hden1 : 0 < 1 + 2 * lam i * pBar i := by nlinarith [hlam i, hpBar_nn i]
    have hnum : Tendsto (fun _ : ℕ ↦ (p i - pBar i) * α i) atTop (𝓝 ((p i - pBar i) * α i)) :=
      tendsto_const_nhds
    have harg : Tendsto (fun k : ℕ ↦
        (1 - (1 : ℝ) / ((k : ℝ) + 1)) * pBar i + ((1 : ℝ) / ((k : ℝ) + 1)) * p i)
        atTop (𝓝 ((1 - 0) * pBar i + 0 * p i)) :=
      ((tendsto_const_nhds.sub ht_lim).mul tendsto_const_nhds).add
        (ht_lim.mul tendsto_const_nhds)
    have hden_lim : Tendsto (fun k : ℕ ↦
        (1 + 2 * lam i * pBar i) *
          (1 + 2 * lam i * ((1 - (1 : ℝ) / ((k : ℝ) + 1)) * pBar i +
            ((1 : ℝ) / ((k : ℝ) + 1)) * p i)))
        atTop (𝓝 ((1 + 2 * lam i * pBar i) ^ 2)) := by
      convert tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul harg)) using 2
      ring
    have hne : (1 + 2 * lam i * pBar i) ^ 2 ≠ 0 := pow_ne_zero 2 hden1.ne'
    convert hnum.div hden_lim hne using 2
    exact mul_div_assoc' _ _ _
  have hf_lim : Tendsto f atTop
      (𝓝 (∑ i : Fin N, (p i - pBar i) * (α i / (1 + 2 * lam i * pBar i) ^ 2))) := by
    change Tendsto (fun k : ℕ ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), _) atTop
      (𝓝 (∑ i ∈ (Finset.univ : Finset (Fin N)), _))
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm_lim a).add ih
  exact le_of_tendsto' hf_lim hf_nonpos

private lemma weightedL2InftySq_le_sum_of_isMaxOn {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {lam : ℝ≥0} (hlam : 0 < lam) (x : BlockSpace N n)
    {pBar : EuclideanSpace ℝ (Fin N)} (hpBar : pBar ∈ Optimization.stdSimplex (Fin N))
    (hmax : IsMaxOn
      (convexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ (lam : ℝ) * ω i))
      (Optimization.stdSimplex (Fin N)) pBar) :
    weightedL2InftySq ω
        (WithLp.toLp 2 (fun i : Fin N ↦
          (1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)) ≤
      ∑ i : Fin N, pBar i * (ω i *
        ‖((1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)‖ ^ 2) := by
  classical
  have hl : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hlamVec : ∀ i, 0 < (lam : ℝ) * ω i := fun i ↦ mul_pos hl (hω i)
  have hpBar_nn : ∀ i, 0 ≤ pBar i := (Optimization.mem_stdSimplex_iff.1 hpBar).1
  rw [weightedL2InftySq_le_iff]
  intro i₀
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have he₀ : e₀ ∈ Optimization.stdSimplex (Fin N) := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [e₀]
      by_cases h : i = i₀ <;> simp [h]
    · simp [e₀]
  have hfo := first_order_opt_convexAuxObj hlamVec hpBar he₀ hmax
  have hterm : ∀ i : Fin N,
      (ω i * ‖x i‖ ^ 2) / (1 + 2 * ((lam : ℝ) * ω i) * pBar i) ^ 2 =
        ω i * ‖((1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)‖ ^ 2 := by
    intro i
    have hd : 0 < 1 + 2 * ((lam : ℝ) * ω i) * pBar i := by nlinarith [hlamVec i, hpBar_nn i]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp
  simp only [hterm, sub_mul, Finset.sum_sub_distrib, sub_nonpos] at hfo
  have he₀_sum : ∑ i : Fin N, e₀ i * (ω i *
      ‖((1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)‖ ^ 2) =
      ω i₀ * ‖((1 / (1 + 2 * ((lam : ℝ) * ω i₀) * pBar i₀)) • x i₀)‖ ^ 2 := by
    simp [e₀, Pi.single_apply]
  dsimp only
  linarith [hfo, he₀_sum]

/-- **Proposition 2.1**: For `f(x) = max_i ω_i ‖x_i‖^2` with `ω_i > 0` and
`λ > 0`, `prox_{λ f}(x) = (x_i / (1 + 2 λ_i pBar_i))_{i=1}^N`, where `λ_i = λ ω_i` and `pBar`
maximizes `convexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ λ * ω i)` over `Δ_N`. -/
theorem proximalMap_weightedL2InftySq_eq {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {lam : ℝ≥0} (hlam : 0 < lam) (x : BlockSpace N n)
    {pBar : EuclideanSpace ℝ (Fin N)} (hpBar_mem : pBar ∈ Optimization.stdSimplex (Fin N))
    (hpBar_max : IsMaxOn
      (convexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ (lam : ℝ) * ω i))
      (Optimization.stdSimplex (Fin N)) pBar) :
    TauCeti.proximalMap (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) lam x =
      WithLp.toLp 2 (fun i : Fin N ↦ (1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i) := by
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_weightedL2InftySq ω)
    (convex_epigraph_weightedL2InftySq (fun i ↦ (hω i).le))
    (lowerSemicontinuous_weightedL2InftySq ω) hlam,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro y
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam, dist_eq_norm,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hpBar_nn : ∀ i, 0 ≤ pBar i := (Optimization.mem_stdSimplex_iff.1 hpBar_mem).1
  have hpBar_sum : ∑ i : Fin N, pBar i = 1 := (Optimization.mem_stdSimplex_iff.1 hpBar_mem).2
  set yBar : BlockSpace N n :=
    WithLp.toLp 2 (fun i : Fin N ↦ (1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)
  have hB : weightedL2InftySq ω yBar ≤
      ∑ i : Fin N, pBar i * (ω i *
        ‖((1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)‖ ^ 2) :=
    weightedL2InftySq_le_sum_of_isMaxOn hω hlam x hpBar_mem hpBar_max
  have hA_eq := convexAuxObj_eq_sum_weighted_sq_add_dist
    (fun i ↦ (hω i).le) hlam x hpBar_nn
  have hA_le := convexAuxObj_le_sum_weighted_sq_add_dist
    (fun i ↦ (hω i).le) hlam x y hpBar_nn
  have hC : ∑ i : Fin N, pBar i * (ω i * ‖y i‖ ^ 2) ≤ weightedL2InftySq ω y := by
    calc ∑ i : Fin N, pBar i * (ω i * ‖y i‖ ^ 2)
        ≤ ∑ i : Fin N, pBar i * weightedL2InftySq ω y :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (le_weightedL2InftySq ω y i) (hpBar_nn i)
      _ = (∑ i : Fin N, pBar i) * weightedL2InftySq ω y := (Finset.sum_mul ..).symm
      _ = weightedL2InftySq ω y := by rw [hpBar_sum, one_mul]
  calc weightedL2InftySq ω yBar + ‖x - yBar‖ ^ 2 / (2 * (lam : ℝ))
      ≤ ∑ i : Fin N, pBar i * (ω i *
            ‖((1 / (1 + 2 * ((lam : ℝ) * ω i) * pBar i)) • x i)‖ ^ 2) +
          ‖x - yBar‖ ^ 2 / (2 * (lam : ℝ)) := by gcongr
    _ = convexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ (lam : ℝ) * ω i) pBar := hA_eq.symm
    _ ≤ ∑ i : Fin N, pBar i * (ω i * ‖y i‖ ^ 2) + ‖x - y‖ ^ 2 / (2 * (lam : ℝ)) := hA_le
    _ ≤ weightedL2InftySq ω y + ‖x - y‖ ^ 2 / (2 * (lam : ℝ)) := by gcongr

end Proposition21

/-! ### Proposition 2.2: Closed-form solution of the auxiliary simplex problem -/

section Proposition22

/-- The last index `N - 1` always satisfies `convexThresholdPred` when `α (σ (N - 1)) > 0`. -/
theorem convexThresholdPred_last {N : ℕ} [NeZero N] {α lam : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)}
    (hα_pos : 0 < α (σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩)) :
    convexThresholdPred α lam σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
  have hfilter :
      Finset.univ.filter (fun j : Fin N ↦ (last : ℕ) ≤ (σ.symm j : ℕ)) = {σ last} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, last]
    constructor
    · intro hle
      have hlt : (σ.symm j : ℕ) < N := (σ.symm j).isLt
      have heq : σ.symm j = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp; omega)
      exact σ.symm.injective (by simp [heq])
    · rintro rfl; simp
  change ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (last : ℕ) ≤ (σ.symm j : ℕ)),
      Real.sqrt (α j) / lam j <
    (2 + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (last : ℕ) ≤ (σ.symm j : ℕ)), 1 / lam j) *
      Real.sqrt (α (σ last))
  rw [hfilter, Finset.sum_singleton, Finset.sum_singleton]
  have hsqrt : 0 < Real.sqrt (α (σ last)) := Real.sqrt_pos.2 hα_pos
  have hexp : (2 + 1 / lam (σ last)) * Real.sqrt (α (σ last)) =
      2 * Real.sqrt (α (σ last)) + Real.sqrt (α (σ last)) / lam (σ last) := by ring
  linarith

/-- `convexThresholdIdx` is the minimum index in `Fin N` satisfying `convexThresholdPred`. -/
theorem convexThresholdIdx_spec {N : ℕ} [NeZero N] {α lam : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)}
    (hα_pos : 0 < α (σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩)) :
    convexThresholdPred α lam σ (convexThresholdIdx α lam σ) ∧
      ∀ i < convexThresholdIdx α lam σ, ¬ convexThresholdPred α lam σ i := by
  classical
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
  have hne : (Finset.univ.filter (convexThresholdPred α lam σ)).Nonempty :=
    ⟨last, Finset.mem_filter.2 ⟨Finset.mem_univ _, convexThresholdPred_last hα_pos⟩⟩
  have hk_eq : convexThresholdIdx α lam σ =
      (Finset.univ.filter (convexThresholdPred α lam σ)).min' hne := by
    change (if h : (Finset.univ.filter (convexThresholdPred α lam σ)).Nonempty then
      (Finset.univ.filter (convexThresholdPred α lam σ)).min' h else last) = _
    split_ifs
    rfl
  rw [hk_eq]
  refine ⟨(Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun i hi hpred ↦ ?_⟩
  exact not_lt_of_ge
    (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpred⟩)) hi

private lemma convexSimplexSol_kkt {N : ℕ} [NeZero N] {α lam : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_nn : ∀ i, 0 ≤ α i) (hσ : Monotone (α ∘ σ))
    (hα_pos : 0 < α (σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩))
    (hlam : ∀ i, 0 < lam i) :
    let pBar := convexSimplexSol α lam σ
    (∀ i, 0 ≤ pBar i) ∧ (∑ i : Fin N, pBar i = 1) ∧
      ∃ (τ : ℝ) (μ : Fin N → ℝ),
        (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * pBar i = 0) ∧
        (∀ i, α i / (1 + 2 * lam i * pBar i) ^ 2 = τ - μ i) := by
  classical
  set k := convexThresholdIdx α lam σ
  let S : Finset (Fin N) := Finset.univ.filter (fun j ↦ (k : ℕ) ≤ (σ.symm j : ℕ))
  set denom : ℝ := ∑ j ∈ S, Real.sqrt (α j) / lam j
  set coeff : ℝ := 2 + ∑ j ∈ S, 1 / lam j
  have hk_pred : convexThresholdPred α lam σ k := (convexThresholdIdx_spec hα_pos).1
  have hk_min : ∀ i < k, ¬ convexThresholdPred α lam σ i := (convexThresholdIdx_spec hα_pos).2
  have hS_nonempty : S.Nonempty := ⟨σ k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
  have hcoeff_pos : 0 < coeff := by
    have : 0 ≤ ∑ j ∈ S, 1 / lam j := Finset.sum_nonneg fun j _ ↦ by positivity [hlam j]
    linarith
  have hdenom_nonneg : 0 ≤ denom :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (Real.sqrt_nonneg _) (hlam j).le
  have hk_ineq : denom < coeff * Real.sqrt (α (σ k)) := hk_pred
  have hsqrt_k_pos : 0 < Real.sqrt (α (σ k)) := by
    by_contra! hle
    have : coeff * Real.sqrt (α (σ k)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hle
    linarith
  have hdenom_pos : 0 < denom := by
    have hmem : σ k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩
    have hle : Real.sqrt (α (σ k)) / lam (σ k) ≤ denom :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (Real.sqrt_nonneg _) (hlam j).le) hmem
    have : 0 < Real.sqrt (α (σ k)) / lam (σ k) := div_pos hsqrt_k_pos (hlam (σ k))
    linarith
  have hpBar_apply : ∀ i : Fin N,
      convexSimplexSol α lam σ i =
        if (σ.symm i : ℕ) < (k : ℕ) then 0
        else (1 / (2 * lam i)) * (coeff * Real.sqrt (α i) / denom - 1) :=
    fun _ ↦ rfl
  have hpBar_nn : ∀ i : Fin N, 0 ≤ convexSimplexSol α lam σ i := by
    intro i
    rw [hpBar_apply]
    split_ifs with hlt
    · exact le_rfl
    · have hle : k ≤ σ.symm i := not_lt.1 hlt
      have hα_le : α (σ k) ≤ α i := by simpa using hσ hle
      have hsqrt_le : Real.sqrt (α (σ k)) ≤ Real.sqrt (α i) := Real.sqrt_le_sqrt hα_le
      have h1 : 1 < coeff * Real.sqrt (α i) / denom := by
        rw [one_lt_div hdenom_pos]
        nlinarith [hcoeff_pos]
      exact mul_nonneg (by positivity [hlam i]) (sub_nonneg.2 h1.le)
  have hpBar_sum : ∑ i : Fin N, convexSimplexSol α lam σ i = 1 := by
    have hsplit : ∑ i : Fin N, convexSimplexSol α lam σ i =
        ∑ i ∈ S, (1 / (2 * lam i)) * (coeff * Real.sqrt (α i) / denom - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin N ↦ (k : ℕ) ≤ (σ.symm i : ℕ))]
      have h1 : ∑ i ∈ S, convexSimplexSol α lam σ i =
          ∑ i ∈ S, (1 / (2 * lam i)) * (coeff * Real.sqrt (α i) / denom - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hge : (k : ℕ) ≤ (σ.symm i : ℕ) := (Finset.mem_filter.1 hi).2
        rw [hpBar_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.2 hge))]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (k : ℕ) ≤ (σ.symm i : ℕ)),
          convexSimplexSol α lam σ i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hlt : (σ.symm i : ℕ) < (k : ℕ) := not_le.1 (Finset.mem_filter.1 hi).2
        rw [hpBar_apply, ite_eq_left_iff.mpr (fun hge ↦ absurd hlt hge)]
      rw [h1, h2, add_zero]
    rw [hsplit]
    have hterm : ∀ i ∈ S, (1 / (2 * lam i)) * (coeff * Real.sqrt (α i) / denom - 1) =
        (coeff / (2 * denom)) * (Real.sqrt (α i) / lam i) - (1 / 2) * (1 / lam i) := by
      intro i _
      have hli : lam i ≠ 0 := (hlam i).ne'
      have hd : denom ≠ 0 := hdenom_pos.ne'
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hd : denom ≠ 0 := hdenom_pos.ne'
    have hdiv : coeff / (2 * denom) * denom = coeff / 2 := by
      rw [div_mul_eq_mul_div, mul_comm 2 denom, ← div_div, mul_div_cancel_right₀ coeff hd]
    rw [hdiv]
    dsimp only [coeff]
    ring
  refine ⟨hpBar_nn, hpBar_sum, (denom / coeff) ^ 2,
    fun i ↦ if (σ.symm i : ℕ) < (k : ℕ) then (denom / coeff) ^ 2 - α i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hlt
    · have hk_pos : 0 < (k : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlt
      let kPred : Fin N := ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hkPred_lt : kPred < k := Nat.sub_lt hk_pos Nat.zero_lt_one
      let S' : Finset (Fin N) :=
        Finset.univ.filter (fun j ↦ (kPred : ℕ) ≤ (σ.symm j : ℕ))
      have hnot : (2 + ∑ j ∈ S', 1 / lam j) * Real.sqrt (α (σ kPred)) ≤
          ∑ j ∈ S', Real.sqrt (α j) / lam j := not_lt.1 (hk_min kPred hkPred_lt)
      have hS'_eq : S' = insert (σ kPred) S := by
        ext j
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kPred]
        constructor
        · intro hle
          rcases Nat.eq_or_lt_of_le hle with heq | hgt
          · left
            have hfin : σ.symm j = ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ :=
              Fin.ext heq.symm
            exact σ.symm.injective (by simp [hfin])
          · right; omega
        · rintro (rfl | hge)
          · simp
          · omega
      have hnot_mem : σ kPred ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          not_le, kPred]
        exact Nat.sub_lt hk_pos Nat.zero_lt_one
      have hsum1 : ∑ j ∈ S', 1 / lam j = 1 / lam (σ kPred) + ∑ j ∈ S, 1 / lam j := by
        rw [hS'_eq, Finset.sum_insert hnot_mem]
      have hsum2 : ∑ j ∈ S', Real.sqrt (α j) / lam j =
          Real.sqrt (α (σ kPred)) / lam (σ kPred) + denom := by
        rw [hS'_eq, Finset.sum_insert hnot_mem]
      have hnot' : (coeff + 1 / lam (σ kPred)) * Real.sqrt (α (σ kPred)) ≤
          Real.sqrt (α (σ kPred)) / lam (σ kPred) + denom := by
        have h1 : 2 + ∑ j ∈ S', 1 / lam j = coeff + 1 / lam (σ kPred) := by
          dsimp [coeff]; linarith [hsum1]
        rw [h1, hsum2] at hnot
        exact hnot
      have hpred_bound : coeff * Real.sqrt (α (σ kPred)) ≤ denom := by
        have hcancel : (1 / lam (σ kPred)) * Real.sqrt (α (σ kPred)) =
            Real.sqrt (α (σ kPred)) / lam (σ kPred) := one_div_mul_eq_div _ _
        linarith
      have hi_le_kPred : σ.symm i ≤ kPred := Nat.le_sub_one_of_lt hlt
      have hα_le : α i ≤ α (σ kPred) := by simpa using hσ hi_le_kPred
      have hsqrt_le : Real.sqrt (α i) ≤ Real.sqrt (α (σ kPred)) := Real.sqrt_le_sqrt hα_le
      have hsqrt_bound : Real.sqrt (α i) ≤ denom / coeff := by
        rw [le_div_iff₀ hcoeff_pos]
        nlinarith [hcoeff_pos]
      have hsq : α i ≤ (denom / coeff) ^ 2 := by
        calc α i = Real.sqrt (α i) ^ 2 := (Real.sq_sqrt (hα_nn i)).symm
          _ ≤ (denom / coeff) ^ 2 :=
              sq_le_sq.2 (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
                abs_of_nonneg (div_nonneg hdenom_pos.le hcoeff_pos.le)]; exact hsqrt_bound)
      linarith
    · exact le_rfl
  · intro i
    dsimp only
    rw [hpBar_apply]
    split_ifs <;> simp
  · intro i
    dsimp only
    rw [hpBar_apply]
    split_ifs with hlt
    · simp
    · have hli : lam i ≠ 0 := (hlam i).ne'
      have hd : denom ≠ 0 := hdenom_pos.ne'
      have hc : coeff ≠ 0 := hcoeff_pos.ne'
      have hden_eq : 1 + 2 * lam i *
          ((1 / (2 * lam i)) * (coeff * Real.sqrt (α i) / denom - 1)) =
          coeff * Real.sqrt (α i) / denom := by
        field_simp
        ring
      rw [hden_eq, div_pow, mul_pow, Real.sq_sqrt (hα_nn i)]
      have hle : k ≤ σ.symm i := not_lt.1 hlt
      have hα_pos_i : 0 < α i :=
        lt_of_lt_of_le (Real.sqrt_pos.1 hsqrt_k_pos) (by simpa using hσ hle)
      have hα_ne : α i ≠ 0 := hα_pos_i.ne'
      field_simp
      ring

/-- **Proposition 2.2(i)**: Under `α ≥ 0`, `lam > 0`, `Monotone (α ∘ σ)`, and `α (σ (N - 1)) > 0`,
`convexSimplexSol α lam σ` lies in the probability simplex `Optimization.stdSimplex (Fin N)`. -/
theorem convexSimplexSol_mem_stdSimplex {N : ℕ} [NeZero N] {α lam : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_nn : ∀ i, 0 ≤ α i) (hσ : Monotone (α ∘ σ))
    (hα_pos : 0 < α (σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩))
    (hlam : ∀ i, 0 < lam i) :
    convexSimplexSol α lam σ ∈ Optimization.stdSimplex (Fin N) := by
  rw [Optimization.mem_stdSimplex_iff]
  obtain ⟨hnn, hsum, _⟩ := convexSimplexSol_kkt hα_nn hσ hα_pos hlam
  exact ⟨hnn, hsum⟩

/-- **Proposition 2.2(ii)**: Under `α ≥ 0`, `lam > 0`, `Monotone (α ∘ σ)`, and
`α (σ (N - 1)) > 0`, `convexSimplexSol α lam σ` maximizes `convexAuxObj α lam` over
`Optimization.stdSimplex (Fin N)`. -/
theorem isMaxOn_convexAuxObj_convexSimplexSol {N : ℕ} [NeZero N] {α lam : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_nn : ∀ i, 0 ≤ α i) (hσ : Monotone (α ∘ σ))
    (hα_pos : 0 < α (σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩))
    (hlam : ∀ i, 0 < lam i) :
    IsMaxOn (convexAuxObj α lam) (Optimization.stdSimplex (Fin N))
      (convexSimplexSol α lam σ) := by
  obtain ⟨hpBar_nn, hpBar_sum, τ, μ, hμ_nn, hμ_comp, hμ_stat⟩ :=
    convexSimplexSol_kkt hα_nn hσ hα_pos hlam
  set pBar := convexSimplexSol α lam σ
  intro p hp
  have hp_nn : ∀ i, 0 ≤ p i := (Optimization.mem_stdSimplex_iff.1 hp).1
  have hp_sum : ∑ i : Fin N, p i = 1 := (Optimization.mem_stdSimplex_iff.1 hp).2
  dsimp only [mem_ofPred_eq]
  rw [convexAuxObj_def, convexAuxObj_def, ← sub_nonneg, ← Finset.sum_sub_distrib]
  have hconcave : ∀ i : Fin N,
      (pBar i - p i) * (α i / (1 + 2 * lam i * pBar i) ^ 2) ≤
        α i * pBar i / (1 + 2 * lam i * pBar i) - α i * p i / (1 + 2 * lam i * p i) := by
    intro i
    have hd1 : 0 < 1 + 2 * lam i * pBar i := by nlinarith [hlam i, hpBar_nn i]
    have hd2 : 0 < 1 + 2 * lam i * p i := by nlinarith [hlam i, hp_nn i]
    have hd1_ne : 1 + 2 * lam i * pBar i ≠ 0 := hd1.ne'
    have hd2_ne : 1 + 2 * lam i * p i ≠ 0 := hd2.ne'
    have hid : α i * pBar i / (1 + 2 * lam i * pBar i) - α i * p i / (1 + 2 * lam i * p i) -
          (pBar i - p i) * (α i / (1 + 2 * lam i * pBar i) ^ 2) =
        2 * lam i * α i * (p i - pBar i) ^ 2 /
          ((1 + 2 * lam i * pBar i) ^ 2 * (1 + 2 * lam i * p i)) := by
      rw [div_sub_div _ _ hd1_ne hd2_ne, ← mul_div_assoc (pBar i - p i) (α i),
        div_sub_div _ _ (mul_ne_zero hd1_ne hd2_ne) (pow_ne_zero 2 hd1_ne),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hd1_ne hd2_ne) (pow_ne_zero 2 hd1_ne))
          (mul_ne_zero (pow_ne_zero 2 hd1_ne) hd2_ne)]
      ring
    have hrem : 0 ≤ 2 * lam i * α i * (p i - pBar i) ^ 2 /
        ((1 + 2 * lam i * pBar i) ^ 2 * (1 + 2 * lam i * p i)) := by
      have : 0 ≤ lam i := (hlam i).le
      have : 0 ≤ α i := hα_nn i
      positivity
    linarith
  have hkkt_sum : 0 ≤ ∑ i : Fin N, (pBar i - p i) * (α i / (1 + 2 * lam i * pBar i) ^ 2) := by
    have hterm : ∀ i : Fin N, (pBar i - p i) * (α i / (1 + 2 * lam i * pBar i) ^ 2) =
        τ * pBar i - τ * p i + μ i * p i := by
      intro i
      rw [hμ_stat i]
      linarith [hμ_comp i]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hpBar_sum, hp_sum, sub_self, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (hp_nn i)
  exact hkkt_sum.trans (Finset.sum_le_sum fun i _ ↦ hconcave i)

end Proposition22

/-! ### Closed-form proximity operator of `weightedL2InftySq` -/

section ClosedFormProx

/-- At `x = 0`, `prox_{λ f}(0) = 0`. -/
theorem proximalMap_weightedL2InftySq_zero {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {lam : ℝ≥0} (hlam : 0 < lam) :
    TauCeti.proximalMap (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) lam 0 = 0 := by
  let pBar : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ) / (N : ℝ))
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hpBar_mem : pBar ∈ Optimization.stdSimplex (Fin N) := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [pBar, hN.ne']
  have hpBar_max : IsMaxOn
      (convexAuxObj (fun i ↦ ω i * ‖(0 : BlockSpace N n) i‖ ^ 2) (fun i ↦ (lam : ℝ) * ω i))
      (Optimization.stdSimplex (Fin N)) pBar :=
    isMaxOn_convexAuxObj_of_eq_zero (fun _ ↦ by simp) pBar hpBar_mem
  rw [proximalMap_weightedL2InftySq_eq hω hlam 0 hpBar_mem hpBar_max]
  ext i
  simp

/-- Closed-form proximity operator of `f(x) = max_i ω_i ‖x_i‖^2` for `x ≠ 0`, given a
permutation `σ` sorting `i ↦ ω_i ‖x_i‖^2` in nondecreasing order. -/
theorem proximalMap_weightedL2InftySq_closed_form {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {lam : ℝ≥0} (hlam : 0 < lam) {x : BlockSpace N n} (hx : x ≠ 0)
    {σ : Equiv.Perm (Fin N)} (hσ : Monotone ((fun i ↦ ω i * ‖x i‖ ^ 2) ∘ σ)) :
    TauCeti.proximalMap (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) lam x =
      WithLp.toLp 2 (fun i : Fin N ↦
        (1 / (1 + 2 * ((lam : ℝ) * ω i) *
          convexSimplexSol (fun j ↦ ω j * ‖x j‖ ^ 2) (fun j ↦ (lam : ℝ) * ω j) σ i)) • x i) := by
  let α : Fin N → ℝ := fun i ↦ ω i * ‖x i‖ ^ 2
  let lamVec : Fin N → ℝ := fun i ↦ (lam : ℝ) * ω i
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ mul_nonneg (hω i).le (sq_nonneg _)
  have hlamVec : ∀ i, 0 < lamVec i := fun i ↦ mul_pos (NNReal.coe_pos.2 hlam) (hω i)
  have hex_nz : ∃ i₀ : Fin N, x i₀ ≠ 0 := by
    by_contra! hall
    exact hx (by ext i j; simp [hall i])
  obtain ⟨i₀, hi₀⟩ := hex_nz
  have hα_i₀ : 0 < α i₀ := mul_pos (hω i₀) (sq_pos_of_pos (norm_pos_iff.2 hi₀))
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
  have hle_last : σ.symm i₀ ≤ last := Nat.le_sub_one_of_lt (σ.symm i₀).isLt
  have hα_pos : 0 < α (σ last) := by
    have hmon := hσ hle_last
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmon
    exact lt_of_lt_of_le hα_i₀ hmon
  exact proximalMap_weightedL2InftySq_eq hω hlam x
    (convexSimplexSol_mem_stdSimplex hα_nn hσ hα_pos hlamVec)
    (isMaxOn_convexAuxObj_convexSimplexSol hα_nn hσ hα_pos hlamVec)

end ClosedFormProx

end Papers.arxiv_2609_30237
