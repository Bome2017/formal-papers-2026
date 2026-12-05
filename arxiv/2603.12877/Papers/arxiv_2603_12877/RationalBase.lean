module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Niels Langeveld, "Coincidence
   of invariant measure for the alternate base transformations", arXiv:2603.12877,
   https://arxiv.org/abs/2603.12877v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12877.PushforwardDensity

/-!
# Explicit Invariant Densities and Coincidence for Rational Alternate Bases

Explicit two-step invariant density $f_{\frac{p}{q}\circ kq}$ of $T_{\frac{p}{q}} \circ T_{kq}$
for coprime integers $p > q > 1$ and $k \ge 1$, invariance of $\mu_{(\frac{p}{q}, kq)}$ in $k$,
compiling counterexample for the omitted diagonal $(\beta, n) = (\beta', m)$ with $q \nmid n$, and
the sharp characterization of $\mu_{(\frac{p}{q}, n)} = \mu_{(\beta', m)}$.

## Main declarations

- `Papers.arxiv_2603_12877.rationalNatCompDensity`,
  `Papers.arxiv_2603_12877.rationalNatCompDensity_def`,
  `Papers.arxiv_2603_12877.betaCompMeasure_rat_natCast_mul`.
- `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_rat_eq`,
  `Papers.arxiv_2603_12877.counterexample_rational_theorem_diagonal`,
  `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_rat_eq_iff`.

## Source correspondence

- `coincidence_of_invariant_measures.tex` (`arXiv:2603.12877`):
  - Section 2, Proposition 2.1: `rationalNatCompDensity`,
    `betaCompMeasure_rat_natCast_mul`.
  - Section 3, Proposition 3.1: `pairAlternateBaseMeasure_rat_eq`.
  - Section 3, Theorem 3.2: `counterexample_rational_theorem_diagonal`,
    `pairAlternateBaseMeasure_rat_eq_iff`.

## Formalization notes

- Theorems 1.2, 3.2, and 3.6 in `arXiv:2603.12877v1` omit the diagonal case
  $(\beta, n) = (\beta', m)$ when $q \nmid n$; `counterexample_rational_theorem_diagonal`
  witnesses $\beta = \beta' = 3/2$, $n = m = 3$, and `pairAlternateBaseMeasure_rat_eq_iff` proves
  the sharp repaired equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2603_12877

open Dynamics Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Explicit Invariant Density for $T_{\frac{p}{q} \circ kq}$ (Proposition 2.1) -/

/-- Explicit piecewise-constant invariant probability density on $[0, 1)$ for the composition
$T_{\frac{p}{q}} \circ T_{kq}$, where $p > q > 1$ are coprime, $r = p \bmod q$, and $k \ge 1$:
$$f_{\frac{p}{q}\circ kq}(x) =
\frac{p - r}{p}\left(1 + \frac{q}{p - r}\mathbf{1}_{[0, r/q)}(x)\right).$$ -/
noncomputable def rationalNatCompDensity (p q : ℕ) (x : ℝ) : ℝ :=
  let r := p % q
  (((p - r : ℕ) : ℝ) / (p : ℝ)) *
    (1 + ((q : ℝ) / ((p - r : ℕ) : ℝ)) * (if x < (r : ℝ) / (q : ℝ) then 1 else 0))

lemma rationalNatCompDensity_def (p q : ℕ) (x : ℝ) :
    rationalNatCompDensity p q x =
      (((p - p % q : ℕ) : ℝ) / (p : ℝ)) *
        (1 + ((q : ℝ) / ((p - p % q : ℕ) : ℝ)) *
          (if x < ((p % q : ℕ) : ℝ) / (q : ℝ) then 1 else 0)) := rfl

private lemma rationalNatCompDensity_lt_eq {p q : ℕ} (hq : 1 < q) (hqp : q < p)
    {x : ℝ} (hx : x < ((p % q : ℕ) : ℝ) / (q : ℝ)) :
    rationalNatCompDensity p q x = (((p - p % q + q : ℕ) : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hr_lt : p % q < q := Nat.mod_lt p (by omega)
  have hsub_pos : (0 : ℝ) < ((p - p % q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - p % q)
  rw [rationalNatCompDensity_def]
  simp only [hx, ↓reduceIte, mul_one]
  rw [show (((p - p % q + q : ℕ) : ℝ)) = ((p - p % q : ℕ) : ℝ) + (q : ℝ) by push_cast; ring]
  field_simp [hp_pos.ne', hsub_pos.ne']

private lemma rationalNatCompDensity_ge_eq {p q : ℕ}
    {x : ℝ} (hx : ((p % q : ℕ) : ℝ) / (q : ℝ) ≤ x) :
    rationalNatCompDensity p q x = (((p - p % q : ℕ) : ℝ) / (p : ℝ)) := by
  rw [rationalNatCompDensity_def]
  simp only [not_lt.mpr hx, ↓reduceIte, mul_zero, add_zero, mul_one]

private lemma rationalNatCompDensity_pos {p q : ℕ} (hq : 1 < q) (hqp : q < p) (x : ℝ) :
    0 < rationalNatCompDensity p q x := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hr_lt : p % q < q := Nat.mod_lt p (by omega)
  by_cases hx : x < ((p % q : ℕ) : ℝ) / (q : ℝ)
  · rw [rationalNatCompDensity_lt_eq hq hqp hx]
    positivity
  · rw [rationalNatCompDensity_ge_eq (not_lt.mp hx)]
    have hsub : (0 : ℝ) < ((p - p % q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - p % q)
    positivity

private lemma measurable_rationalNatCompDensity (p q : ℕ) :
    Measurable (rationalNatCompDensity p q) := by
  rw [show rationalNatCompDensity p q = fun x ↦
      (((p - p % q : ℕ) : ℝ) / (p : ℝ)) *
        (1 + ((q : ℝ) / ((p - p % q : ℕ) : ℝ)) *
          (if x < ((p % q : ℕ) : ℝ) / (q : ℝ) then 1 else 0)) from
    funext (rationalNatCompDensity_def p q)]
  exact measurable_const.mul (measurable_const.add (measurable_const.mul
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)))

private lemma tendsto_rationalNatCompDensity_nhdsGT (p q : ℕ) (x : ℝ) :
    Tendsto (rationalNatCompDensity p q) (nhdsWithin x (Ioi x))
      (nhds (rationalNatCompDensity p q x)) := by
  rw [show rationalNatCompDensity p q = fun y ↦
      (((p - p % q : ℕ) : ℝ) / (p : ℝ)) *
        (1 + ((q : ℝ) / ((p - p % q : ℕ) : ℝ)) *
          (if y < ((p % q : ℕ) : ℝ) / (q : ℝ) then 1 else 0)) from
    funext (rationalNatCompDensity_def p q)]
  refine Tendsto.const_mul _ (Tendsto.const_add _ (Tendsto.const_mul _ ?_))
  by_cases hlt : x < ((p % q : ℕ) : ℝ) / (q : ℝ)
  · refine tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsGT hlt) fun y hy ↦ ?_)
    simp [hlt, hy.2]
  · refine tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin fun y hy ↦ ?_)
    have hy_ge : ((p % q : ℕ) : ℝ) / (q : ℝ) ≤ y := (not_lt.mp hlt).trans (le_of_lt hy)
    simp only [mem_ofPred_eq, hlt, not_lt.mpr hy_ge, ↓reduceIte]

private lemma integral_rationalNatCompDensity_Ico {p q : ℕ} (hq : 1 < q) (hqp : q < p) :
    ∫ x in Ico (0 : ℝ) 1, rationalNatCompDensity p q x = 1 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hr_lt : p % q < q := Nat.mod_lt p (by omega)
  let c : ℝ := ((p % q : ℕ) : ℝ) / (q : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hr_lt.le)
  have hsplit : Ico (0 : ℝ) 1 = Ico 0 c ∪ Ico c 1 := (Ico_union_Ico_eq_Ico hc0 hc1).symm
  have hdisj : Disjoint (Ico (0 : ℝ) c) (Ico c 1) := Ico_disjoint_Ico_same
  have hint1 : IntegrableOn (rationalNatCompDensity p q) (Ico 0 c) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp)).congr_fun
      (fun x hx ↦ (rationalNatCompDensity_lt_eq hq hqp hx.2).symm) measurableSet_Ico
  have hint2 : IntegrableOn (rationalNatCompDensity p q) (Ico c 1) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp)).congr_fun
      (fun x hx ↦ (rationalNatCompDensity_ge_eq hx.1).symm) measurableSet_Ico
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico hint1 hint2,
    setIntegral_congr_fun measurableSet_Ico
      (fun x hx ↦ rationalNatCompDensity_lt_eq hq hqp hx.2),
    setIntegral_congr_fun measurableSet_Ico
      (fun x hx ↦ rationalNatCompDensity_ge_eq hx.1),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Real.volume_real_Ico_of_le hc0, Real.volume_real_Ico_of_le hc1]
  dsimp only [c]
  have hsub_cast : ((p - p % q : ℕ) : ℝ) = (p : ℝ) - ((p % q : ℕ) : ℝ) :=
    Nat.cast_sub (Nat.mod_le p q)
  have hadd_cast : ((p - p % q + q : ℕ) : ℝ) = (p : ℝ) - ((p % q : ℕ) : ℝ) + (q : ℝ) := by
    push_cast [Nat.cast_sub (Nat.mod_le p q)]; ring
  rw [hsub_cast, hadd_cast]
  field_simp [hq_pos.ne', hp_pos.ne']
  ring

private lemma integrableOn_rationalNatCompDensity_Ico {p q : ℕ} (hq : 1 < q) (hqp : q < p) :
    IntegrableOn (rationalNatCompDensity p q) (Ico (0 : ℝ) 1) volume := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr_lt : p % q < q := Nat.mod_lt p (by omega)
  let c : ℝ := ((p % q : ℕ) : ℝ) / (q : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hr_lt.le)
  rw [← Ico_union_Ico_eq_Ico hc0 hc1]
  exact ((integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp)).congr_fun
      (fun x hx ↦ (rationalNatCompDensity_lt_eq hq hqp hx.2).symm) measurableSet_Ico).union
    ((integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp)).congr_fun
      (fun x hx ↦ (rationalNatCompDensity_ge_eq hx.1).symm) measurableSet_Ico)

/-- **Proposition 2.1**:
for coprime integers $p > q > 1$ and every $k \ge 1$, the unique ACIP
`betaCompMeasure (p / q) (k * q)` of $T_{\frac{p}{q}} \circ T_{kq}$ has density
`rationalNatCompDensity p q` on $[0, 1)$, independent of $k$. -/
theorem betaCompMeasure_rat_natCast_mul {p q k : ℕ} (hq : 1 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hk : 1 ≤ k) :
    betaCompMeasure ((p : ℝ) / (q : ℝ)) ((k * q : ℕ) : ℝ) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (rationalNatCompDensity p q x) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpq_gt1 : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (by exact_mod_cast hqp)
  have hkq_gt1 : 1 < ((k * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 < k * q)
  set f : ℝ → ℝ := rationalNatCompDensity p q
  set μ : Measure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (f x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (rationalNatCompDensity_pos hq hqp x).le
  have hf_meas : Measurable f := measurable_rationalNatCompDensity p q
  have hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume :=
    integrableOn_rationalNatCompDensity_Ico hq hqp
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
      integral_rationalNatCompDensity_Ico hq hqp, ENNReal.ofReal_one]⟩
  have hμ_ac : μ ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  let T : ℝ → ℝ := betaComp ((p : ℝ) / (q : ℝ)) ((k * q : ℕ) : ℝ)
  let m : ℕ := p / q
  let r : ℕ := p % q
  have hm_pos : 1 ≤ m := Nat.div_pos hqp.le (by omega)
  have hr_lt : r < q := Nat.mod_lt p (by omega)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hq1 : q = 1 := Nat.Coprime.eq_one_of_dvd hcop.symm hdvd
    omega
  have hp_eq : m * q + r = p := Nat.div_add_mod' p q
  have hkp_pos : (0 : ℝ) < ((k * p : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < k * p)
  have hkq_pos : (0 : ℝ) < ((k * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < k * q)
  -- On each coarse block `[l/(kq), (l+1)/(kq))` (`l : Fin (k * q)`), `f` is constant.
  let blk : Fin (k * q) → Set ℝ := fun l ↦
    Ico ((l.1 : ℝ) / ((k * q : ℕ) : ℝ)) (((l.1 + 1 : ℕ) : ℝ) / ((k * q : ℕ) : ℝ))
  have hblk_sub : ∀ l : Fin (k * q), blk l ⊆ Ico (0 : ℝ) 1 := fun l ↦
    Ico_subset_Ico (by positivity) ((div_le_one hkq_pos).mpr (by exact_mod_cast l.2))
  have hblk_disj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k * q)))) blk := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hle : (((i.1 + 1 : ℕ) : ℝ) / ((k * q : ℕ) : ℝ)) ≤ (j.1 : ℝ) / ((k * q : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hkq_pos.le
      linarith [hx₁.2, hx₂.1]
    · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hle : (((j.1 + 1 : ℕ) : ℝ) / ((k * q : ℕ) : ℝ)) ≤ (i.1 : ℝ) / ((k * q : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hkq_pos.le
      linarith [hx₁.1, hx₂.2]
  have hblk_union : (⋃ l ∈ (Finset.univ : Finset (Fin (k * q))), blk l) = Ico (0 : ℝ) 1 := by
    ext y; simp only [Finset.mem_univ, iUnion_true, mem_iUnion, blk, mem_Ico]
    refine ⟨fun ⟨l, hl0, hl1⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hkq_pos.le).trans hl0,
      hl1.trans_le ((div_le_one hkq_pos).mpr (by exact_mod_cast l.2))⟩, fun ⟨hy0, hy1⟩ ↦ ?_⟩
    have hprod_lt : y * ((k * q : ℕ) : ℝ) < ((k * q : ℕ) : ℝ) :=
      mul_lt_of_lt_one_left hkq_pos hy1
    let idx : ℕ := ⌊y * ((k * q : ℕ) : ℝ)⌋₊
    have hidx_lt : idx < k * q :=
      (Nat.floor_lt (mul_nonneg hy0 hkq_pos.le)).mpr (by exact_mod_cast hprod_lt)
    refine ⟨⟨idx, hidx_lt⟩, (div_le_iff₀ hkq_pos).mpr (Nat.floor_le (mul_nonneg hy0 hkq_pos.le)),
      (lt_div_iff₀ hkq_pos).mpr ?_⟩
    simpa [idx] using Nat.lt_floor_add_one (y * ((k * q : ℕ) : ℝ))
  have hf_blk : ∀ (l : Fin (k * q)) {y : ℝ}, y ∈ blk l →
      f y = if l.1 < k * r then (((p - r + q : ℕ) : ℝ) / (p : ℝ))
        else (((p - r : ℕ) : ℝ) / (p : ℝ)) := by
    intro l y hy
    have hkr_eq : ((k * r : ℕ) : ℝ) / ((k * q : ℕ) : ℝ) = (r : ℝ) / (q : ℝ) := by
      push_cast; field_simp [hk_pos.ne', hq_pos.ne']
    by_cases hlr : l.1 < k * r
    · simp only [hlr, ↓reduceIte]
      have hlt : y < (r : ℝ) / (q : ℝ) := hy.2.trans_le (hkr_eq ▸
        div_le_div_of_nonneg_right (by exact_mod_cast hlr) hkq_pos.le)
      exact rationalNatCompDensity_lt_eq hq hqp hlt
    · simp only [hlr, ↓reduceIte]
      have hge : (r : ℝ) / (q : ℝ) ≤ y := by
        have hdiv : ((k * r : ℕ) : ℝ) / ((k * q : ℕ) : ℝ) ≤ (l.1 : ℝ) / ((k * q : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hlr)) hkq_pos.le
        exact (hkr_eq ▸ hdiv).trans hy.1
      exact rationalNatCompDensity_ge_eq hge
  -- Formula for `T y` on `blk l`.
  have hT_blk : ∀ (l : Fin (k * q)) {y : ℝ}, y ∈ blk l →
      T y = betaMap ((p : ℝ) / (q : ℝ)) (((k * q : ℕ) : ℝ) * y - (l.1 : ℝ)) := by
    intro l y hy
    dsimp only [T]; rw [betaComp_apply]
    congr 1
    rw [betaMap_apply, Int.fract]
    congr 1
    have hfl : ⌊((k * q : ℕ) : ℝ) * y⌋ = (l.1 : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      have hlt := (lt_div_iff₀ hkq_pos).mp hy.2
      rw [Nat.cast_add, Nat.cast_one] at hlt
      exact ⟨by linarith [(div_le_iff₀ hkq_pos).mp hy.1], by linarith⟩
    rw [hfl, Int.cast_natCast]
  -- Measure preservation via preimage mass on each coarse block.
  have hmp : MeasurePreserving T μ μ := by
    have hT_meas : Measurable T := measurable_betaComp _ _
    refine ⟨hT_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hT_meas hA]
    dsimp only [μ]
    rw [withDensity_apply _ (hA.preimage hT_meas),
      Measure.restrict_restrict (hA.preimage hT_meas),
      withDensity_apply _ hA, Measure.restrict_restrict hA]
    let B : Set ℝ := A ∩ Ico 0 1
    have hB : MeasurableSet B := hA.inter measurableSet_Ico
    have hpre_eq : (T ⁻¹' A) ∩ Ico 0 1 =
        ⋃ l ∈ (Finset.univ : Finset (Fin (k * q))), (T ⁻¹' B) ∩ blk l := by
      ext y
      simp only [mem_inter_iff, mem_preimage, B, Finset.mem_univ, iUnion_true, mem_iUnion]
      refine ⟨fun ⟨hyA, hyI⟩ ↦ ?_, fun ⟨l, ⟨hyA, _⟩, hl⟩ ↦ ⟨hyA, hblk_sub l hl⟩⟩
      obtain ⟨l, _, hl⟩ := mem_iUnion₂.mp (hblk_union ▸ hyI)
      exact ⟨l, ⟨hyA, betaComp_mem_Ico _ _ y⟩, hl⟩
    have hdisj' : PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k * q))))
        (fun l : Fin (k * q) ↦ (T ⁻¹' B) ∩ blk l) := fun i _ j _ hij ↦
      (hblk_disj (Finset.mem_coe.mpr (Finset.mem_univ i))
        (Finset.mem_coe.mpr (Finset.mem_univ j)) hij).mono inter_subset_right inter_subset_right
    rw [hpre_eq, lintegral_biUnion_finset hdisj' fun l _ ↦
      (hB.preimage hT_meas).inter measurableSet_Ico]
    -- Evaluate each block integral by affine substitution `u = (kq) * y - l ∈ [0, 1)`.
    have hblk_int : ∀ l : Fin (k * q),
        (∫⁻ y in (T ⁻¹' B) ∩ blk l, ENNReal.ofReal (f y) ∂volume) =
          (ENNReal.ofReal (if l.1 < k * r then (((p - r + q : ℕ) : ℝ) / (p : ℝ))
            else (((p - r : ℕ) : ℝ) / (p : ℝ)))) *
            (((k * q : ℕ) : ℝ≥0∞)⁻¹ *
              ∫⁻ u in (betaMap ((p : ℝ) / (q : ℝ)) ⁻¹' B) ∩ Ico (0 : ℝ) 1, 1 ∂volume) := by
      intro l
      let c_l : ℝ := if l.1 < k * r then (((p - r + q : ℕ) : ℝ) / (p : ℝ))
        else (((p - r : ℕ) : ℝ) / (p : ℝ))
      have hcongr : EqOn (fun y ↦ ENNReal.ofReal (f y)) (fun _ ↦ ENNReal.ofReal c_l)
          ((T ⁻¹' B) ∩ blk l) := fun y hy ↦ by dsimp only; rw [hf_blk l hy.2]
      rw [setLIntegral_congr_fun ((hB.preimage hT_meas).inter measurableSet_Ico) hcongr,
        setLIntegral_const, setLIntegral_one]
      congr 1
      let φ : ℝ → ℝ := fun u ↦ (u + (l.1 : ℝ)) / ((k * q : ℕ) : ℝ)
      have hpre_φ : φ ⁻¹' ((T ⁻¹' B) ∩ blk l) =
          (betaMap ((p : ℝ) / (q : ℝ)) ⁻¹' B) ∩ Ico (0 : ℝ) 1 := by
        ext u; simp only [mem_preimage, mem_inter_iff, mem_Ico, blk, φ]
        refine ⟨fun ⟨huB, hu0, hu1⟩ ↦ ?_, fun ⟨huB, hu0, hu1⟩ ↦ ?_⟩
        · have hu0' : (l.1 : ℝ) ≤ u + (l.1 : ℝ) := (div_le_div_iff_of_pos_right hkq_pos).mp hu0
          have hu1' : u + (l.1 : ℝ) < ((l.1 + 1 : ℕ) : ℝ) :=
            (div_lt_div_iff_of_pos_right hkq_pos).mp hu1
          rw [Nat.cast_add, Nat.cast_one] at hu1'
          have hmem : (u + (l.1 : ℝ)) / ((k * q : ℕ) : ℝ) ∈ blk l := ⟨hu0, hu1⟩
          have hTu : T ((u + (l.1 : ℝ)) / ((k * q : ℕ) : ℝ)) =
              betaMap ((p : ℝ) / (q : ℝ)) u := by
            rw [hT_blk l hmem]; congr 1; field_simp [hkq_pos.ne']; ring
          exact ⟨hTu ▸ huB, by linarith, by linarith⟩
        · have hmem : (u + (l.1 : ℝ)) / ((k * q : ℕ) : ℝ) ∈ blk l :=
            ⟨div_le_div_of_nonneg_right (by linarith) hkq_pos.le,
              (div_lt_div_iff_of_pos_right hkq_pos).mpr (by push_cast; linarith)⟩
          have hTu : T ((u + (l.1 : ℝ)) / ((k * q : ℕ) : ℝ)) =
              betaMap ((p : ℝ) / (q : ℝ)) u := by
            rw [hT_blk l hmem]; congr 1; field_simp [hkq_pos.ne']; ring
          exact ⟨hTu ▸ huB, hmem⟩
      have hvol_φ : volume ((betaMap ((p : ℝ) / (q : ℝ)) ⁻¹' B) ∩ Ico (0 : ℝ) 1) =
          ENNReal.ofReal ((k * q : ℕ) : ℝ) * volume ((T ⁻¹' B) ∩ blk l) := by
        rw [← hpre_φ]
        have hmap1 : volume (φ ⁻¹' ((T ⁻¹' B) ∩ blk l)) =
            (volume.map φ) ((T ⁻¹' B) ∩ blk l) :=
          (Measure.map_apply (measurable_id.add_const _ |>.div_const _)
            ((hB.preimage hT_meas).inter measurableSet_Ico)).symm
        have hm1 : Measurable (fun z : ℝ ↦ ((k * q : ℕ) : ℝ)⁻¹ * z) := measurable_const_mul _
        have hm2 : Measurable (fun u : ℝ ↦ u + (l.1 : ℝ)) := measurable_id.add_const _
        have hcomp : φ = (fun z : ℝ ↦ ((k * q : ℕ) : ℝ)⁻¹ * z) ∘ (fun u : ℝ ↦ u + (l.1 : ℝ)) := by
          ext u; dsimp only [φ, Function.comp_apply]; rw [div_eq_inv_mul]
        rw [hmap1, hcomp, ← Measure.map_map hm1 hm2,
          (measurePreserving_add_right volume (l.1 : ℝ)).map_eq,
          Real.map_volume_mul_left (inv_ne_zero hkq_pos.ne'),
          smul_apply, smul_eq_mul, inv_inv, abs_of_pos hkq_pos]
      rw [hvol_φ, ← mul_assoc,
        show ((k * q : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k * q : ℕ) : ℝ) by simp,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hkq_pos).ne' ENNReal.ofReal_ne_top,
        one_mul]
    simp_rw [hblk_int]
    -- Evaluate `volume ((betaMap (p/q) ⁻¹' B) ∩ [0, 1)) = (q/p) * ∫_B (m + 1_{x < r/q})`.
    have hinner :
        (∫⁻ u in (betaMap ((p : ℝ) / (q : ℝ)) ⁻¹' B) ∩ Ico (0 : ℝ) 1, 1 ∂volume) =
          ENNReal.ofReal ((q : ℝ) / (p : ℝ)) *
            ∫⁻ x in B, ENNReal.ofReal ((m : ℝ) +
              if x < (r : ℝ) / (q : ℝ) then 1 else 0) ∂volume := by
      have h1_eq : (∫⁻ u in (betaMap ((p : ℝ) / (q : ℝ)) ⁻¹' B) ∩ Ico (0 : ℝ) 1, 1 ∂volume) =
          ((parryMeasure ((2 : ℕ) : ℝ)).map (betaMap ((p : ℝ) / (q : ℝ)))) B := by
        rw [parryMeasure_natCast le_rfl, Measure.map_apply (measurable_betaMap _) hB,
          Measure.restrict_apply (hB.preimage (measurable_betaMap _)), setLIntegral_one]
      have h2_cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := Nat.cast_ofNat
      have horb : ∀ n : ℕ, upperBetaOrbit ((2 : ℕ) : ℝ) n = 1 := fun n ↦
        upperBetaOrbit_natCast (by norm_num : 1 ≤ 2) n
      have hZ2 : parryNormConst ((2 : ℕ) : ℝ) = 2 := by
        rw [parryNormConst_def]
        have hunnorm2 :
            EqOn (unnormParryDensity ((2 : ℕ) : ℝ)) (fun _ : ℝ ↦ (2 : ℝ)) (Ico 0 1) := by
          intro y hy
          rw [unnormParryDensity_def]
          have hterm : ∀ n : ℕ, (1 / ((2 : ℕ) : ℝ)) ^ n *
              (if y < upperBetaOrbit ((2 : ℕ) : ℝ) n then (1 : ℝ) else 0) =
              (1 / (2 : ℝ)) ^ n := fun n ↦ by
            rw [horb n, h2_cast]; simp [hy.2]
          simp_rw [hterm]
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num : (1 / (2 : ℝ)) < 1)]
          norm_num
        rw [setIntegral_congr_fun measurableSet_Ico hunnorm2, setIntegral_const,
          Measure.real, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      rw [h1_eq, h2_cast,
        map_betaMap_parryMeasure_eq_withDensity hpq_gt1 (by norm_num : (1 : ℝ) < 2),
        withDensity_apply _ hB, Measure.restrict_restrict hB,
        inter_eq_left.mpr inter_subset_right, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hB fun x hxB ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pushParryDensity_def, ← h2_cast, hZ2]
      simp_rw [horb, mul_one, upperBetaMap_apply, mul_one, h2_cast]
      have hceil_pq : Nat.ceil ((p : ℝ) / (q : ℝ)) = m + 1 := by
        refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr ?_))
        · push_cast; rw [div_le_iff₀ hq_pos, add_mul, one_mul]
          exact_mod_cast (by omega : p ≤ m * q + q)
        · rw [lt_div_iff₀ hq_pos]; exact_mod_cast (by omega : m * q < p)
      simp only [hceil_pq, Nat.add_sub_cancel]
      rw [tsum_mul_right,
        tsum_geometric_of_lt_one (by positivity) (by norm_num : (1 / (2 : ℝ)) < 1)]
      norm_num
      field_simp [hp_pos.ne', hq_pos.ne']
      have hpmr : (p : ℝ) - (q : ℝ) * (m : ℝ) = (r : ℝ) := by
        have : (p : ℝ) = (m : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hp_eq.symm
        linarith
      rw [hpmr]
    rw [← Finset.sum_mul, hinner]
    -- Sum of block coefficients equals `(k * q) * (p / q) = k * p`!
    have hcoeff_sum :
        (∑ l : Fin (k * q), ENNReal.ofReal (if l.1 < k * r then (((p - r + q : ℕ) : ℝ) / (p : ℝ))
          else (((p - r : ℕ) : ℝ) / (p : ℝ)))) = ENNReal.ofReal ((k * q : ℕ) : ℝ) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by split_ifs <;> positivity]
      congr 1
      have hsplit_sum :
          (∑ l : Fin (k * q), (if l.1 < k * r then (((p - r + q : ℕ) : ℝ) / (p : ℝ))
            else (((p - r : ℕ) : ℝ) / (p : ℝ)))) =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (k * q) ↦ l.1 < k * r),
            (((p - r + q : ℕ) : ℝ) / (p : ℝ))) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin (k * q) ↦ ¬ l.1 < k * r),
            (((p - r : ℕ) : ℝ) / (p : ℝ))) :=
        Finset.sum_ite (fun _ ↦ (((p - r + q : ℕ) : ℝ) / (p : ℝ)))
          (fun _ ↦ (((p - r : ℕ) : ℝ) / (p : ℝ)))
      have hcard1 : (Finset.univ.filter (fun l : Fin (k * q) ↦ l.1 < k * r)).card = k * r := by
        rw [show (Finset.univ.filter (fun l : Fin (k * q) ↦ l.1 < k * r)) =
            (Finset.range (k * r)).attach.image
              (fun x ↦ (⟨x.1, (Finset.mem_range.mp x.2).trans (by nlinarith)⟩ : Fin (k * q))) by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨l.1, h, rfl⟩, fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ ha⟩,
          Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext (Fin.mk.inj hab),
          Finset.card_attach, Finset.card_range]
      have hcard2 : (Finset.univ.filter (fun l : Fin (k * q) ↦ ¬ l.1 < k * r)).card =
          k * q - k * r := by
        have htot := Finset.card_filter_add_card_filter_not (fun l : Fin (k * q) ↦ l.1 < k * r)
          (s := (Finset.univ : Finset (Fin (k * q))))
        rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [hsplit_sum, Finset.sum_const, Finset.sum_const, hcard1, hcard2,
        nsmul_eq_mul, nsmul_eq_mul]
      have hsub_kr : ((k * q - k * r : ℕ) : ℝ) = ((k * q : ℕ) : ℝ) - ((k * r : ℕ) : ℝ) :=
        Nat.cast_sub (by nlinarith)
      have hsub_pr : ((p - r : ℕ) : ℝ) = (p : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      have hadd_prq : ((p - r + q : ℕ) : ℝ) = (p : ℝ) - (r : ℝ) + (q : ℝ) := by
        push_cast [Nat.cast_sub (by omega : r ≤ p)]; ring
      rw [hsub_kr, hsub_pr, hadd_prq]; push_cast; field_simp [hp_pos.ne']; ring
    rw [hcoeff_sum, ← mul_assoc,
      show ((k * q : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k * q : ℕ) : ℝ) by simp,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hkq_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hB fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [f]
    have hpr_mq : p - r = m * q := by omega
    by_cases hx : x < (r : ℝ) / (q : ℝ)
    · rw [rationalNatCompDensity_lt_eq hq hqp hx]
      simp only [hx, ↓reduceIte]
      have hadd_prq : ((p - r + q : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (q : ℝ) := by
        rw [hpr_mq, ← Nat.succ_mul]; push_cast; ring
      rw [hadd_prq]; push_cast; field_simp [hp_pos.ne', hq_pos.ne']
    · rw [rationalNatCompDensity_ge_eq (not_lt.mp hx)]
      simp only [hx, ↓reduceIte, add_zero]
      have hsub_pr : ((p - r : ℕ) : ℝ) = (m : ℝ) * (q : ℝ) := by
        rw [hpr_mq, Nat.cast_mul]
      rw [hsub_pr]; field_simp [hp_pos.ne', hq_pos.ne']
  exact ((eq_betaCompMeasure_iff hpq_gt1 hkq_gt1 (μ := μ)).mpr ⟨hμ_prob, hmp, hμ_ac⟩).symm

/-! ### Coincidence Characterization for Rational Bases (Proposition 3.1 & Theorem 3.2) -/

/-- **Proposition 3.1**:
for coprime integers $p > q > 1$ and all integers $k, l \ge 1$,
$\mu_{(\frac{p}{q}, kq)} = \mu_{(\frac{p}{q}, lq)}$. -/
theorem pairAlternateBaseMeasure_rat_eq {p q k l : ℕ} (hq : 1 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    pairAlternateBaseMeasure ((p : ℝ) / (q : ℝ)) ((k * q : ℕ) : ℝ) =
      pairAlternateBaseMeasure ((p : ℝ) / (q : ℝ)) ((l * q : ℕ) : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpq_gt1 : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (by exact_mod_cast hqp)
  have hkq_ge2 : 2 ≤ k * q := by nlinarith
  have hlq_ge2 : 2 ≤ l * q := by nlinarith
  have hkq_gt1 : 1 < ((k * q : ℕ) : ℝ) := by exact_mod_cast hkq_ge2
  have hlq_gt1 : 1 < ((l * q : ℕ) : ℝ) := by exact_mod_cast hlq_ge2
  rw [pairAlternateBaseMeasure_eq_iff hpq_gt1 hkq_gt1 hpq_gt1 hlq_gt1]
  refine ⟨?_, (betaCompMeasure_rat_natCast_mul hq hqp hcop hk).trans
    (betaCompMeasure_rat_natCast_mul hq hqp hcop hl).symm⟩
  have hprod_k : ((k * q : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) = ((k * p : ℕ) : ℝ) := by
    push_cast; field_simp [hq_pos.ne']
  have hprod_l : ((l * q : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) = ((l * p : ℕ) : ℝ) := by
    push_cast; field_simp [hq_pos.ne']
  rw [betaCompMeasure_natCast_left hkq_ge2 hpq_gt1, betaCompMeasure_natCast_left hlq_ge2 hpq_gt1,
    hprod_k, hprod_l, parryMeasure_natCast (by nlinarith : 2 ≤ k * p),
    parryMeasure_natCast (by nlinarith : 2 ≤ l * p)]

/-- **Counterexample to the omitted diagonal in Theorems 1.2, 3.2, and 3.6**:
for $\beta = \beta' = 3/2$ ($p = 3, q = 2$ coprime) and $n = m = 3 \ge 2$,
$\mu_{(3/2, 3)} = \mu_{(3/2, 3)}$ holds identically even though $3 \notin \{2k : k \ge 1\}$. -/
theorem counterexample_rational_theorem_diagonal :
    pairAlternateBaseMeasure ((3 : ℝ) / 2) ((3 : ℕ) : ℝ) =
      pairAlternateBaseMeasure ((3 : ℝ) / 2) ((3 : ℕ) : ℝ) ∧
    ¬ ∃ k : ℕ, 3 = k * 2 :=
  ⟨rfl, fun ⟨k, hk⟩ ↦ by omega⟩

/-- Explicit refutation of the literal statement of Theorem 3.2 when
the diagonal $(\beta', m) = (p/q, n)$ is omitted: $(p, q, n, m, \beta') = (3, 2, 3, 3, 3/2)$
satisfies all hypotheses and equal measures while $3$ is not a multiple of $2$. -/
theorem not_theorem_rat_eq_iff_literal :
    ¬ (∀ (p q n m : ℕ) (β' : ℝ), 1 < q → q < p → Nat.Coprime p q → 2 ≤ n → 2 ≤ m → 1 < β' →
      (pairAlternateBaseMeasure ((p : ℝ) / (q : ℝ)) (n : ℝ) =
          pairAlternateBaseMeasure β' (m : ℝ) ↔
        β' = (p : ℝ) / (q : ℝ) ∧ (∃ k : ℕ, 1 ≤ k ∧ n = k * q) ∧
          (∃ l : ℕ, 1 ≤ l ∧ m = l * q))) := by
  intro h
  have hspec := (h 3 2 3 3 ((3 : ℝ) / 2) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num)).mp rfl
  rcases hspec with ⟨_, ⟨k, _, hk⟩, _⟩
  omega

/-- **Sharp Repaired Theorem 3.2**:
let $\beta = \frac{p}{q}$ with $p > q > 1$ relatively prime and $n \ge 2$ integer. For any
$m \ge 2$ and $\beta' > 1$, $\mu_{(\frac{p}{q}, n)} = \mu_{(\beta', m)}$ if and only if either
$(\beta', m) = (\frac{p}{q}, n)$ or $\beta' = \frac{p}{q}$ and $n, m \in \{kq : k \ge 1\}$. -/
theorem pairAlternateBaseMeasure_rat_eq_iff {p q n m : ℕ} (hq : 1 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hn : 2 ≤ n) (hm : 2 ≤ m) {β' : ℝ} (hβ' : 1 < β') :
    pairAlternateBaseMeasure ((p : ℝ) / (q : ℝ)) (n : ℝ) =
        pairAlternateBaseMeasure β' (m : ℝ) ↔
      (β' = (p : ℝ) / (q : ℝ) ∧ n = m) ∨
        (β' = (p : ℝ) / (q : ℝ) ∧ (∃ k : ℕ, 1 ≤ k ∧ n = k * q) ∧
          (∃ l : ℕ, 1 ≤ l ∧ m = l * q)) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpq_gt1 : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (by exact_mod_cast hqp)
  have hn_gt1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hm_gt1 : 1 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [pairAlternateBaseMeasure_eq_iff hpq_gt1 hn_gt1 hβ' hm_gt1,
      betaCompMeasure_natCast_left hn hpq_gt1, betaCompMeasure_natCast_left hm hβ'] at heq
    obtain ⟨hleft, hright⟩ := heq
    let γ : ℝ := (n : ℝ) * ((p : ℝ) / (q : ℝ))
    have hγ_gt1 : 1 < γ := one_lt_mul_of_lt_of_le hn_gt1 hpq_gt1.le
    by_cases hγ_nat : ∃ a : ℕ, γ = (a : ℝ)
    · -- Case 1: `n * p / q` is an integer, so `q ∣ n` and `m * β'` is also an integer.
      obtain ⟨a, ha⟩ := hγ_nat
      have hnp_eq : n * p = a * q := by
        have h1 : (n : ℝ) * (p : ℝ) = (a : ℝ) * (q : ℝ) := by
          have := congr_arg (· * (q : ℝ)) ha
          dsimp only [γ] at this; field_simp [hq_pos.ne'] at this; linarith
        exact_mod_cast h1
      have hq_dvd_n : q ∣ n := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm ⟨a, mul_comm q a ▸ hnp_eq⟩
      obtain ⟨k, rfl⟩ := hq_dvd_n
      have hk1 : 1 ≤ k := by
        by_contra hk0; simp [show k = 0 by omega] at hn
      have ha_ge2 : 2 ≤ a := by nlinarith
      have hγ_eq : ((q * k : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) = (a : ℝ) := ha
      rw [hγ_eq, parryMeasure_natCast ha_ge2, eq_comm, parryMeasure_eq_volume_restrict_iff
        (one_lt_mul_of_lt_of_le hm_gt1 hβ'.le)] at hleft
      obtain ⟨b, hb_ge2, hb_eq⟩ := hleft
      have hβ'_rat : β' = (b : ℝ) / (m : ℝ) := by
        rw [← hb_eq, mul_div_cancel_left₀ _ hm_pos.ne']
      let g : ℕ := Nat.gcd b m
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
      let p' : ℕ := b / g
      let q' : ℕ := m / g
      have hcop' : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hb_g : b = p' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left b m)).symm
      have hm_g : m = g * q' := by
        rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right b m)).symm
      have hq'_pos : 0 < q' := by
        by_contra h0
        have hq'_0 : q' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq'_0, mul_zero] at hm_g
        omega
      have hq'_real : (0 : ℝ) < q' := by exact_mod_cast hq'_pos
      have hβ'_pq' : β' = (p' : ℝ) / (q' : ℝ) := by
        rw [hβ'_rat, hb_g, hm_g]; push_cast; field_simp [hq'_real.ne']
      have hq'p' : q' < p' := by
        have h1 : (1 : ℝ) < (p' : ℝ) / (q' : ℝ) := hβ'_pq' ▸ hβ'
        exact_mod_cast (one_lt_div hq'_real).mp h1
      have hr_pos : 1 ≤ p % q := by
        by_contra hr0
        have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have hq1 : q = 1 := Nat.Coprime.eq_one_of_dvd hcop.symm hdvd
        omega
      have hq'_gt1 : 1 < q' := by
        by_contra hq'1
        have hq'_eq1 : q' = 1 := by omega
        have hp'_ge2 : 2 ≤ p' := by omega
        have hβ'_nat : β' = ((p' : ℕ) : ℝ) := by rw [hβ'_pq', hq'_eq1]; simp
        rw [mul_comm q k] at hright
        rw [hβ'_nat, betaCompMeasure_natCast_natCast hp'_ge2 hm,
          betaCompMeasure_rat_natCast_mul hq hqp hcop hk1] at hright
        nth_rw 2 [← withDensity_one (μ := volume.restrict (Ico (0 : ℝ) 1))] at hright
        rw [show (1 : ℝ → ℝ≥0∞) = fun _ ↦ ENNReal.ofReal 1 from
          funext fun _ ↦ ENNReal.ofReal_one.symm] at hright
        have hdens_eq := eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT
          (fun x _ ↦ (rationalNatCompDensity_pos hq hqp x).le)
          (fun _ _ ↦ zero_le_one)
          (integrableOn_rationalNatCompDensity_Ico hq hqp)
          (integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp))
          (fun x _ ↦ tendsto_rationalNatCompDensity_nhdsGT p q x)
          (fun _ _ ↦ tendsto_const_nhds) hright
        have h0 := hdens_eq ⟨le_rfl, zero_lt_one⟩
        have hr_lt : p % q < q := Nat.mod_lt p (by omega)
        rw [rationalNatCompDensity_lt_eq hq hqp
          (div_pos (by exact_mod_cast hr_pos) hq_pos)] at h0
        have hp_gt : (p : ℝ) < ((p - p % q + q : ℕ) : ℝ) := by
          exact_mod_cast (by omega : p < p - p % q + q)
        rw [div_eq_one_iff_eq hp_pos.ne'] at h0
        linarith
      rw [mul_comm q k] at hright
      rw [hβ'_pq', hm_g, betaCompMeasure_rat_natCast_mul hq hqp hcop hk1,
        betaCompMeasure_rat_natCast_mul hq'_gt1 hq'p' hcop' (by omega : 1 ≤ g)] at hright
      have hdens_eq := eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT
        (fun x _ ↦ (rationalNatCompDensity_pos hq hqp x).le)
        (fun x _ ↦ (rationalNatCompDensity_pos hq'_gt1 hq'p' x).le)
        (integrableOn_rationalNatCompDensity_Ico hq hqp)
        (integrableOn_rationalNatCompDensity_Ico hq'_gt1 hq'p')
        (fun x _ ↦ tendsto_rationalNatCompDensity_nhdsGT p q x)
        (fun x _ ↦ tendsto_rationalNatCompDensity_nhdsGT p' q' x) hright
      have h0 := hdens_eq ⟨le_rfl, zero_lt_one⟩
      have hr_lt : p % q < q := Nat.mod_lt p (by omega)
      have hr'_lt : p' % q' < q' := Nat.mod_lt p' (by omega)
      have hr'_pos : 1 ≤ p' % q' := by
        by_contra hr'0
        have hdvd' : q' ∣ p' := Nat.dvd_of_mod_eq_zero (by omega)
        have hq'1 : q' = 1 := Nat.Coprime.eq_one_of_dvd hcop'.symm hdvd'
        omega
      rw [rationalNatCompDensity_lt_eq hq hqp (div_pos (by exact_mod_cast hr_pos) hq_pos),
        rationalNatCompDensity_lt_eq hq'_gt1 hq'p'
          (div_pos (by exact_mod_cast hr'_pos) hq'_real)] at h0
      let x_hi : ℝ := max (((p % q : ℕ) : ℝ) / (q : ℝ)) (((p' % q' : ℕ) : ℝ) / (q' : ℝ))
      have hx_hi_mem : x_hi ∈ Ico (0 : ℝ) 1 :=
        ⟨le_max_of_le_left (by positivity),
          max_lt ((div_lt_one hq_pos).mpr (by exact_mod_cast hr_lt))
            ((div_lt_one hq'_real).mpr (by exact_mod_cast hr'_lt))⟩
      have h1 := hdens_eq hx_hi_mem
      rw [rationalNatCompDensity_ge_eq (le_max_left _ _),
        rationalNatCompDensity_ge_eq (le_max_right _ _)] at h1
      have hqp_eq : (q : ℝ) / (p : ℝ) = (q' : ℝ) / (p' : ℝ) := by
        have hsub1 : ((p - p % q + q : ℕ) : ℝ) = ((p - p % q : ℕ) : ℝ) + (q : ℝ) := by
          push_cast; ring
        have hsub2 : ((p' - p' % q' + q' : ℕ) : ℝ) = ((p' - p' % q' : ℕ) : ℝ) + (q' : ℝ) := by
          push_cast; ring
        rw [hsub1, hsub2, add_div, add_div, h1] at h0
        linarith
      have hp'_pos : (0 : ℝ) < p' := by exact_mod_cast (by omega : 0 < p')
      have hmul_nat : q * p' = q' * p := by
        have h1' : (q : ℝ) * (p' : ℝ) = (q' : ℝ) * (p : ℝ) := by
          have := congr_arg (· * ((p : ℝ) * (p' : ℝ))) hqp_eq
          field_simp [hp_pos.ne', hp'_pos.ne'] at this; linarith
        exact_mod_cast h1'
      have hq_eq : q = q' := Nat.dvd_antisymm
        (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm ⟨p', hmul_nat.symm⟩)
        (Nat.Coprime.dvd_of_dvd_mul_right hcop'.symm ⟨p, hmul_nat⟩)
      have hp_eq' : p = p' := by nlinarith
      refine Or.inr ⟨?_, ⟨k, hk1, mul_comm q k⟩, ⟨g, by omega, ?_⟩⟩
      · rw [hβ'_pq', hp_eq', hq_eq]
      · rw [hm_g, hq_eq, mul_comm]
    · -- Case 2: `γ = n * p / q` is non-integer rational, so `γ = m * β'` and `n = m`.
      push Not at hγ_nat
      let r_rat : ℚ := (n : ℚ) * ((p : ℚ) / (q : ℚ))
      have hr_cast : (r_rat : ℝ) = γ := by dsimp only [r_rat, γ]; push_cast; ring
      have hr_gt1 : 1 < (r_rat : ℝ) := hr_cast.symm ▸ hγ_gt1
      have hmβ'_gt1 : 1 < (m : ℝ) * β' := one_lt_mul_of_lt_of_le hm_gt1 hβ'.le
      have hr_not_nat : ∀ a : ℕ, (r_rat : ℝ) ≠ (a : ℝ) := fun a ↦ hr_cast.symm ▸ hγ_nat a
      have hleft' : parryMeasure (r_rat : ℝ) = parryMeasure ((m : ℝ) * β') := hr_cast.symm ▸ hleft
      have hγ_eq_mβ' : γ = (m : ℝ) * β' := by
        by_contra hne
        have hr_ne : (r_rat : ℝ) ≠ (m : ℝ) * β' := hr_cast.symm ▸ hne
        exact parryMeasure_ne_of_rat_of_ne hr_gt1 hmβ'_gt1 hr_not_nat hr_ne hleft'
      rw [betaCompMeasure_natCast_right hn hpq_gt1, betaCompMeasure_natCast_right hm hβ',
        ← hγ_eq_mβ'] at hright
      have hδn_eq : γ / (n : ℝ) = (p : ℝ) / (q : ℝ) := by
        dsimp only [γ]; field_simp [hn_pos.ne']
      have hδm_eq : γ / (m : ℝ) = β' := by
        rw [hγ_eq_mβ']; field_simp [hm_pos.ne']
      have hnm : n = m := by
        by_contra hne_nm
        exact map_betaMap_parryMeasure_ne_of_nat_ne hγ_gt1 hγ_nat hn hm hne_nm
          (hδn_eq.symm ▸ hpq_gt1) (hδm_eq.symm ▸ hβ')
          (by simpa only [hδn_eq, hδm_eq] using hright)
      subst hnm
      exact Or.inl ⟨hδm_eq.symm.trans hδn_eq, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, ⟨k, hk1, rfl⟩, ⟨l, hl1, rfl⟩⟩)
    · rfl
    · exact pairAlternateBaseMeasure_rat_eq hq hqp hcop hk1 hl1

end Papers.arxiv_2603_12877
