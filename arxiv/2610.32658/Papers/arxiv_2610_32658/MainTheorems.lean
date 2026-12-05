module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.StrengthenedBK
public import Papers.arxiv_2610_32658.PhiCalculus
public import Papers.arxiv_2610_32658.BiasedDecoupledEstimate
public import Papers.arxiv_2610_32658.FirstLevelDiagonal
public import Papers.arxiv_2610_32658.ThresholdCombinatorics

/-!
# Main Quantitative Lower Bounds on the BK Gap

Formalizes the two main quantitative lower bounds on `productGap` and `bkGap`
(`thm:influence-bound` and `thm:SDP-bound`) under standard Lean axioms, together with
non-degenerate `thresholdEvent 3 1` positivity witnesses and asymptotic OR/Majority linkages.

## Main declarations

- `Papers.«arxiv-2610.32658».influenceBoundConst`,
  `Papers.«arxiv-2610.32658».productGap_influence_bound_fin_explicit`,
  `Papers.«arxiv-2610.32658».productGap_influence_bound_explicit`,
  `Papers.«arxiv-2610.32658».bkGap_influence_bound_explicit`,
  `Papers.«arxiv-2610.32658».bkGap_influence_bound`,
  `Papers.«arxiv-2610.32658».bkGap_influence_bound_half`.
- `Papers.«arxiv-2610.32658».productGap_sdp_bound`,
  `Papers.«arxiv-2610.32658».bkGap_sdp_bound`,
  `Papers.«arxiv-2610.32658».bkGap_sdp_bound_fin`.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`): `thm:influence-bound`
  (`abkt.tex:224-263`, `abkt.tex:2071-2567`) and `thm:SDP-bound` (`abkt.tex:337-363`,
  `abkt.tex:2574-2699`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Universal constant for the influence lower bound -/

section UniversalConstant

/-- The explicit universal constant $c = 1 / (2 + 192 e)$ in the influence lower bound. -/
noncomputable def influenceBoundConst : ℝ :=
  1 / (2 + 192 * Real.exp 1)

/-- Definitional expansion of `influenceBoundConst`. -/
theorem influenceBoundConst_def :
    influenceBoundConst = 1 / (2 + 192 * Real.exp 1) := by rfl

/-- Positivity of `influenceBoundConst`. -/
theorem influenceBoundConst_pos : 0 < influenceBoundConst := by
  rw [influenceBoundConst_def]; positivity

/-- Upper bound `influenceBoundConst ≤ 1`. -/
theorem influenceBoundConst_le_one : influenceBoundConst ≤ 1 := by
  rw [influenceBoundConst_def, div_le_one (by positivity)]; linarith [Real.exp_pos 1]

end UniversalConstant

/-! ### Private analytic, relabeling, and section-weight helpers -/

section PrivateHelpers

private lemma four_lt_exp_three_halves : (4 : ℝ) < Real.exp (3 / 2) := by
  have h1 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
  have hpow : (7 / 6 : ℝ) ^ 9 ≤ Real.exp (1 / 6) ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
  rw [← Real.exp_nat_mul, show ((9 : ℕ) : ℝ) * (1 / 6 : ℝ) = 3 / 2 by norm_num] at hpow
  exact (show (4 : ℝ) < (7 / 6 : ℝ) ^ 9 by norm_num).trans_le hpow

private lemma log_four_exp_three_halves_div_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log (4 * Real.exp (3 / 2) * t) / Real.log (Real.exp 1 * t) ≤ 3 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [div_le_iff₀ (Real.log_pos (by nlinarith))]
  have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 1 ^ 3 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; norm_num
  have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
  have h4 := four_lt_exp_three_halves
  have hlog := Real.log_le_log (by positivity) <|
    calc 4 * Real.exp (3 / 2) * t ≤ Real.exp (3 / 2) * Real.exp (3 / 2) * t := by gcongr
      _ = Real.exp 1 ^ 3 * t := by rw [hexp3]
      _ ≤ Real.exp 1 ^ 3 * t ^ 3 := by gcongr
      _ = (Real.exp 1 * t) ^ 3 := by ring
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma one_le_log_exp_mul {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ Real.log (Real.exp 1 * t) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * t) :=
      Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])

private lemma min_sq_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min p (1 - p) ^ 2 ≤ p * (1 - p) := by
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hp0 (sub_nonneg.mpr hp1)) hp0

private lemma pq_div_max_odds_eq_min_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * (1 - p) / max (p / (1 - p)) ((1 - p) / p) = min p (1 - p) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  by_cases h : p ≤ 1 - p
  · rw [max_eq_right ((div_le_div_iff₀ h1p hp0).mpr (by nlinarith)), min_eq_left h]
    field_simp [hp0.ne', h1p.ne']
  · have hlt : 1 - p < p := lt_of_not_ge h
    rw [max_eq_left ((div_le_div_iff₀ hp0 h1p).mpr (by nlinarith)), min_eq_right hlt.le]
    field_simp [hp0.ne', h1p.ne']

private lemma piCongrLeft_bool_setCoord {α ι : Type*} (e : α ≃ ι) (x : α → Bool)
    (a : α) (b : Bool) :
    Equiv.piCongrLeft (fun _ ↦ Bool) e (setCoord x a b) =
      setCoord (Equiv.piCongrLeft (fun _ ↦ Bool) e x) (e a) b := by
  ext i; rw [Equiv.piCongrLeft_apply]
  by_cases hi : i = e a
  · subst hi; simp
  · have hne : e.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
    rw [setCoord_of_ne _ _ hne, setCoord_of_ne _ _ hi, Equiv.piCongrLeft_apply]

private lemma measurePreserving_piCongrLeft_hom {α ι : Type*} (p : unitInterval) (e : α ≃ ι) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e)
      (bernoulliHomMeasure α p) (bernoulliHomMeasure ι p) := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).measurable,
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) e⟩

private lemma setIntegral_rademacherBias_sensitiveSet_relabel {n : ℕ} (p : unitInterval)
    (τ : Equiv.Perm (Fin (n + 1))) (A : Set (Fin (n + 1) → Bool)) (i : Fin n) :
    ∫ x in sensitiveSet (relabelEvent τ A) (Fin.last n), rademacherBias (p : ℝ) i.castSucc x
      ∂(bernoulliHomMeasure (Fin (n + 1)) p) =
      ∫ y in sensitiveSet A (τ (Fin.last n)), rademacherBias (p : ℝ) (τ i.castSucc) y
        ∂(bernoulliHomMeasure (Fin (n + 1)) p) := by
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) τ
  have hpre : sensitiveSet (relabelEvent τ A) (Fin.last n) =
      me ⁻¹' sensitiveSet A (τ (Fin.last n)) := by
    ext x; simp only [me, mem_sensitiveSet, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft,
      mem_relabelEvent, piCongrLeft_bool_setCoord]
  have hrad (x : Fin (n + 1) → Bool) :
      rademacherBias (p : ℝ) i.castSucc x = rademacherBias (p : ℝ) (τ i.castSucc) (me x) := by
    simp [rademacherBias_def, me, MeasurableEquiv.coe_piCongrLeft]
  simp_rw [hpre, hrad]
  exact (measurePreserving_piCongrLeft_hom p τ).setIntegral_preimage_emb
    me.measurableEmbedding (rademacherBias (p : ℝ) (τ i.castSucc))
    (sensitiveSet A (τ (Fin.last n)))

private lemma sum_castSucc_perm_eq_sum_erase {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, f (τ i.castSucc) = ∑ j ∈ Finset.univ.erase (τ (Fin.last n)), f j := by
  have h1 := (Fin.sum_univ_castSucc (fun i ↦ f (τ i))).symm
  have h2 : ∑ i : Fin (n + 1), f (τ i) = ∑ j : Fin (n + 1), f j := Equiv.sum_comp τ f
  have h3 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (τ (Fin.last n)))
  linarith

private lemma sum_bool_prod (f : Bool × Bool → ℝ) :
    ∑ z : Bool × Bool, f z =
      f (false, false) + f (true, false) + f (false, true) + f (true, true) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring

private noncomputable def sectionWeight (p : ℝ) : Bool × Bool → ℝ
  | (false, false) => max (1 - p - p) 0
  | (true, false) => min p (1 - p)
  | (false, true) => min p (1 - p)
  | (true, true) => max (p - (1 - p)) 0

private lemma sectionWeight_nonneg (p : unitInterval) (z : Bool × Bool) :
    0 ≤ sectionWeight (p : ℝ) z := by
  rcases z with ⟨_ | _, _ | _⟩ <;> simp [sectionWeight, le_min p.2.1 (sub_nonneg.mpr p.2.2)]

private lemma sum_sectionWeight_mul_pair {p : ℝ} (x0 x1 : ℝ) :
    sectionWeight p (false, false) * x0 + sectionWeight p (true, false) * x1 +
      sectionWeight p (false, true) * x0 + sectionWeight p (true, true) * x1 =
      (1 - p) * x0 + p * x1 := by
  simp only [sectionWeight]
  by_cases h : p ≤ 1 - p
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · have hlt : 1 - p < p := lt_of_not_ge h
    rw [min_eq_right hlt.le, max_eq_right (sub_nonpos.mpr hlt.le),
      max_eq_left (sub_nonneg.mpr hlt.le)]; ring

private lemma sum_sectionWeight_eq_one (p : ℝ) : ∑ z : Bool × Bool, sectionWeight p z = 1 := by
  rw [sum_bool_prod]; linarith [sum_sectionWeight_mul_pair (p := p) 1 1]

private lemma sum_sectionWeight_mul_fst {n : ℕ} (p : unitInterval)
    (A : Set (Fin (n + 1) → Bool)) :
    ∑ z : Bool × Bool, sectionWeight (p : ℝ) z *
        (bernoulliHomMeasure (Fin n) p).real (lastSection A z.1) =
      (bernoulliHomMeasure (Fin (n + 1)) p).real A := by
  rw [sum_bool_prod, bernoulliHomMeasure_real_eq_lastSection p A]
  exact sum_sectionWeight_mul_pair
    ((bernoulliHomMeasure (Fin n) p).real (lastSection A false))
    ((bernoulliHomMeasure (Fin n) p).real (lastSection A true))

private lemma sum_sectionWeight_mul_snd {n : ℕ} (p : unitInterval)
    (B : Set (Fin (n + 1) → Bool)) :
    ∑ z : Bool × Bool, sectionWeight (p : ℝ) z *
        (bernoulliHomMeasure (Fin n) p).real (lastSection B z.2) =
      (bernoulliHomMeasure (Fin (n + 1)) p).real B := by
  rw [sum_bool_prod, bernoulliHomMeasure_real_eq_lastSection p B]
  have h := sum_sectionWeight_mul_pair (p := (p : ℝ))
    ((bernoulliHomMeasure (Fin n) p).real (lastSection B false))
    ((bernoulliHomMeasure (Fin n) p).real (lastSection B true))
  have hsw : sectionWeight (p : ℝ) (true, false) = sectionWeight (p : ℝ) (false, true) := rfl
  dsimp only; rw [hsw] at h ⊢; linarith

private lemma infLowerBoundTerm_eq_mul_talagrandPersp {ι : Type*} [Fintype ι]
    (p : unitInterval) (A B : Set (ι → Bool)) :
    let R := Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B)
    infLowerBoundTerm p A B =
      (min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)) *
        talagrandPersp R ((p : ℝ) * (1 - p) * totalInfProduct p A B) := by
  intro R; rw [infLowerBoundTerm_def]; dsimp only
  by_cases hR : R = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h, hR, talagrandPersp_zero_left, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR]

end PrivateHelpers

/-! ### Theorem `thm:influence-bound`: influence lower bound -/

section InfluenceLowerBound

/-- Explicit-constant influence lower bound for `productGap` on `Fin n → Bool`
(`thm:influence-bound`). -/
theorem productGap_influence_bound_fin_explicit {n : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (Fin n → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    let R := Real.sqrt ((bernoulliHomMeasure (Fin n) p).real A *
      (bernoulliHomMeasure (Fin n) p).real B)
    influenceBoundConst *
        (min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)) *
        talagrandPersp R ((p : ℝ) * (1 - p) * totalInfProduct p A B) ≤
      productGap p A B := by
  induction n with
  | zero =>
    dsimp only
    rw [show totalInfProduct p A B = 0 by simp [totalInfProduct_def],
      mul_zero, talagrandPersp_zero_right, mul_zero]
    exact productGap_nonneg p A B
  | succ m ih =>
    dsimp only
    let μ := bernoulliHomMeasure (Fin (m + 1)) p
    let μn := bernoulliHomMeasure (Fin m) p
    let pq : ℝ := (p : ℝ) * (1 - (p : ℝ))
    let q : ℝ := min (p : ℝ) (1 - (p : ℝ))
    let Bconst : ℝ := kkHyperconst p
    let K : ℝ := q ^ 2 / (pq * Bconst)
    let R : ℝ := Real.sqrt (μ.real A * μ.real B)
    have hpq : 0 < pq := mul_pos hp0 (sub_pos.mpr hp1)
    have hB1 : 1 ≤ Bconst := one_le_kkHyperconst ⟨hp0, hp1⟩
    have hBpos : 0 < Bconst := zero_lt_one.trans_le hB1
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hc_nn : 0 ≤ influenceBoundConst := influenceBoundConst_pos.le
    by_cases hI : totalInfProduct p A B = 0
    · rw [hI, mul_zero, talagrandPersp_zero_right, mul_zero]; exact productGap_nonneg p A B
    have hI_pos : 0 < totalInfProduct p A B :=
      lt_of_le_of_ne (totalInfProduct_nonneg p A B) (Ne.symm hI)
    have hpqI_le_R : pq * totalInfProduct p A B ≤ R :=
      pq_mul_totalInfProduct_le_sqrt_mul p hA hB
    have hR_pos : 0 < R := (mul_pos hpq hI_pos).trans_le hpqI_le_R
    obtain ⟨k, hk_err⟩ := exists_coord_harmonic_error_le p hp0 hp1 hA hB hI_pos
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
    have hτ_last : τ (Fin.last m) = k := Equiv.swap_apply_right k (Fin.last m)
    let A' : Set (Fin (m + 1) → Bool) := relabelEvent τ A
    let B' : Set (Fin (m + 1) → Bool) := relabelEvent τ B
    have hA' : IsUpperSet A' := isUpperSet_relabelEvent τ hA
    have hB' : IsUpperSet B' := isUpperSet_relabelEvent τ hB
    have hμA' : μ.real A' = μ.real A := bernoulliHomMeasure_real_relabelEvent p τ A
    have hμB' : μ.real B' = μ.real B := bernoulliHomMeasure_real_relabelEvent p τ B
    have hD' : productGap p A' B' = productGap p A B := productGap_relabelEvent p τ A B
    have hI' : totalInfProduct p A' B' = totalInfProduct p A B :=
      totalInfProduct_relabelEvent p τ A B
    have hInfA' : coordInf p A' (Fin.last m) = coordInf p A k := by
      rw [coordInf_relabelEvent, hτ_last]
    have hInfB' : coordInf p B' (Fin.last m) = coordInf p B k := by
      rw [coordInf_relabelEvent, hτ_last]
    let infAB : ℝ := coordInf p A' (Fin.last m) * coordInf p B' (Fin.last m)
    let w : Bool × Bool → ℝ := sectionWeight (p : ℝ)
    let Rsec : Bool × Bool → ℝ := fun z ↦
      Real.sqrt (μn.real (lastSection A' z.1) * μn.real (lastSection B' z.2))
    let Isec : Bool × Bool → ℝ := fun z ↦
      totalInfProduct p (lastSection A' z.1) (lastSection B' z.2)
    let ssec : Bool × Bool → ℝ := fun z ↦ pq * Isec z
    let Rbar : ℝ := ∑ z : Bool × Bool, w z * Rsec z
    let Ibar : ℝ := ∑ z : Bool × Bool, w z * Isec z
    have hsec_ih : ∀ z : Bool × Bool,
        influenceBoundConst * K * talagrandPersp (Rsec z) (ssec z) ≤
          productGap p (lastSection A' z.1) (lastSection B' z.2) := fun z ↦
      ih (isUpperSet_lastSection hA' z.1) (isUpperSet_lastSection hB' z.2)
    have hgap_decomp :
        ∑ z : Bool × Bool, w z * productGap p (lastSection A' z.1) (lastSection B' z.2) +
            q ^ 2 * infAB ≤
          productGap p A' B' := by
      rw [sum_bool_prod]; dsimp only [infAB, w, sectionWeight]
      linarith [productGap_ge_section_weighted_add p hA' hB']
    have hs_eq : ∑ z : Bool × Bool, w z * ssec z = pq * Ibar := by
      simp only [ssec, Ibar, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_persp : talagrandPersp Rbar (pq * Ibar) ≤
        ∑ z : Bool × Bool, w z * talagrandPersp (Rsec z) (ssec z) := by
      rw [← hs_eq]
      exact talagrandPersp_sum_le Finset.univ (fun z _ ↦ sectionWeight_nonneg p z)
        (sum_sectionWeight_eq_one (p : ℝ))
        (fun z _ ↦ mul_nonneg hpq.le (totalInfProduct_nonneg p _ _))
        (fun z _ ↦ pq_mul_totalInfProduct_le_sqrt_mul p
          (isUpperSet_lastSection hA' z.1) (isUpperSet_lastSection hB' z.2))
    have hRbar_le_R : Rbar ≤ R := by
      refine Real.le_sqrt_of_sq_le ?_
      let fA : Bool × Bool → ℝ := fun z ↦ Real.sqrt (w z * μn.real (lastSection A' z.1))
      let fB : Bool × Bool → ℝ := fun z ↦ Real.sqrt (w z * μn.real (lastSection B' z.2))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ fA fB
      have hRbar_eq : Rbar = ∑ z : Bool × Bool, fA z * fB z :=
        Finset.sum_congr rfl fun z _ ↦ by
          dsimp only [fA, fB, Rsec]
          rw [← Real.sqrt_mul (mul_nonneg (sectionWeight_nonneg p z) measureReal_nonneg),
            show w z * μn.real (lastSection A' z.1) * (w z * μn.real (lastSection B' z.2)) =
              w z ^ 2 * (μn.real (lastSection A' z.1) * μn.real (lastSection B' z.2)) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sectionWeight_nonneg p z)]
      have hsumA : ∑ z : Bool × Bool, fA z ^ 2 = μ.real A' :=
        (Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt
          (mul_nonneg (sectionWeight_nonneg p z) measureReal_nonneg)).trans
          (sum_sectionWeight_mul_fst p A')
      have hsumB : ∑ z : Bool × Bool, fB z ^ 2 = μ.real B' :=
        (Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt
          (mul_nonneg (sectionWeight_nonneg p z) measureReal_nonneg)).trans
          (sum_sectionWeight_mul_snd p B')
      rwa [hRbar_eq, ← hμA', ← hμB', ← hsumA, ← hsumB]
    have hpqIbar_nn : 0 ≤ pq * Ibar := mul_nonneg hpq.le (Finset.sum_nonneg fun z _ ↦
      mul_nonneg (sectionWeight_nonneg p z) (totalInfProduct_nonneg p _ _))
    have hpqIbar_le_Rbar : pq * Ibar ≤ Rbar := by
      rw [← hs_eq]
      exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        (pq_mul_totalInfProduct_le_sqrt_mul p
          (isUpperSet_lastSection hA' z.1) (isUpperSet_lastSection hB' z.2))
        (sectionWeight_nonneg p z)
    have hlower_Ibar :
        influenceBoundConst * K * talagrandPersp R (pq * Ibar) + q ^ 2 * infAB ≤
          productGap p A' B' := by
      have h1 :=
        (talagrandPersp_antitone_fst hpqIbar_nn hpqIbar_le_Rbar hRbar_le_R).trans hsum_persp
      have h2 : influenceBoundConst * K *
            ∑ z : Bool × Bool, w z * talagrandPersp (Rsec z) (ssec z) ≤
          ∑ z : Bool × Bool, w z * productGap p (lastSection A' z.1) (lastSection B' z.2) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hsec_ih z) (sectionWeight_nonneg p z)
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_nn hK_nn)
      linarith
    let infProd : ℝ := totalInfProduct p A' B'
    have hinfProd_eq : infProd = totalInfProduct p A B := hI'
    rw [← hD', ← hI']
    change influenceBoundConst * K * talagrandPersp R (pq * infProd) ≤ productGap p A' B'
    by_cases hI_le : infProd ≤ Ibar
    · have hmono := talagrandPersp_monotone_snd
        (mul_nonneg hpq.le (totalInfProduct_nonneg p A' B'))
        (mul_le_mul_of_nonneg_left hI_le hpq.le) (hpqIbar_le_Rbar.trans hRbar_le_R)
      have hterm_nn : 0 ≤ q ^ 2 * infAB := mul_nonneg (sq_nonneg _)
        (mul_nonneg (coordInf_nonneg _ _ _) (coordInf_nonneg _ _ _))
      exact ((mul_le_mul_of_nonneg_left hmono (mul_nonneg hc_nn hK_nn)).trans
        (le_add_of_nonneg_right hterm_nn)).trans hlower_Ibar
    · have hI_gt : Ibar < infProd := lt_of_not_ge hI_le
      have hI_le_R : infProd ≤ R / pq := (le_div_iff₀' hpq).mpr (hinfProd_eq ▸ hpqI_le_R)
      have hIbar_nn : 0 ≤ Ibar := Finset.sum_nonneg fun z _ ↦
        mul_nonneg (sectionWeight_nonneg p z) (totalInfProduct_nonneg p _ _)
      have hpersp_sub := talagrandPersp_comp_sub_le hR_pos hp0 hp1 hIbar_nn hI_gt hI_le_R
      let S_harm : ℝ := ∑ i : Fin m,
        (coordInf p (lastSection A' true) i - coordInf p (lastSection A' false) i) *
          (coordInf p (lastSection B' true) i - coordInf p (lastSection B' false) i)
      have hI_diff : infProd - Ibar = infAB + q ^ 2 * S_harm := by
        have hI_eq := totalInfProduct_exact_section_identity p A' B'
        dsimp only [infProd, Ibar, Isec, infAB, S_harm, w, sectionWeight, q]
        rw [sum_bool_prod]; linarith
      have hharm_eq : pq * S_harm = ∑ j ∈ Finset.univ.erase k,
          (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) j x ∂μ) *
            (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) j x ∂μ) := by
        have hterm (i : Fin m) :
            pq * ((coordInf p (lastSection A' true) i - coordInf p (lastSection A' false) i) *
                (coordInf p (lastSection B' true) i -
                  coordInf p (lastSection B' false) i)) =
              (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) (τ i.castSucc) x ∂μ) *
                (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) (τ i.castSucc) x ∂μ) := by
          rw [← hτ_last, ← setIntegral_rademacherBias_sensitiveSet_relabel p τ A i,
            ← setIntegral_rademacherBias_sensitiveSet_relabel p τ B i,
            setIntegral_rademacherBias_sensitiveSet_last p hp0 hp1 hA' i,
            setIntegral_rademacherBias_sensitiveSet_last p hp0 hp1 hB' i,
            ← Real.mul_self_sqrt hpq.le]
          ring
        rw [Finset.mul_sum]; simp_rw [hterm]
        have hsum_perm := sum_castSucc_perm_eq_sum_erase τ (fun j ↦
          (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) j x ∂μ) *
            (∫ x in sensitiveSet B k, rademacherBias (p : ℝ) j x ∂μ))
        rwa [hτ_last] at hsum_perm
      have hI_pos' : 0 < infProd := hinfProd_eq.symm ▸ hI_pos
      have ht_ge1 : 1 ≤ R / (pq * infProd) :=
        (one_le_div (mul_pos hpq hI_pos')).mpr (hinfProd_eq ▸ hpqI_le_R)
      let L : ℝ := Real.log (Real.exp 1 * R / (pq * infProd))
      have hL_ratio : Real.log (4 * Real.exp (3 / 2) * R / (pq * infProd)) / L ≤ 3 := by
        dsimp only [L]; rw [mul_div_assoc, mul_div_assoc]
        exact log_four_exp_three_halves_div_le ht_ge1
      have hL_ge1 : 1 ≤ L := by
        dsimp only [L]; rw [mul_div_assoc]; exact one_le_log_exp_mul ht_ge1
      have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
      have hharm_abs : pq * S_harm ≤
          32 * Real.exp 1 * Bconst * infAB *
            Real.log (4 * Real.exp (3 / 2) * R / (pq * infProd)) := by
        have h1 : pq * S_harm ≤ |pq * S_harm| := le_abs_self _
        nth_rw 2 [hharm_eq] at h1
        refine h1.trans ?_
        dsimp only [infProd, infAB, Bconst, R, pq]
        simpa only [hInfA', hInfB', hI', mul_assoc] using hk_err
      have hinfAB_nn : 0 ≤ infAB :=
        mul_nonneg (coordInf_nonneg _ _ _) (coordInf_nonneg _ _ _)
      have hq2_le_pq : q ^ 2 ≤ pq := min_sq_le_mul p.2.1 p.2.2
      have hinc_div : 2 * pq * (infProd - Ibar) / L ≤
          (2 + 192 * Real.exp 1) * pq * Bconst * infAB := by
        rw [div_le_iff₀ hL_pos, hI_diff]
        have h1 : 2 * pq * infAB ≤ 2 * pq * Bconst * infAB * L := by
          calc 2 * pq * infAB = 2 * pq * 1 * infAB * 1 := by ring
            _ ≤ 2 * pq * Bconst * infAB * L := by gcongr
        have hL4_le : Real.log (4 * Real.exp (3 / 2) * R / (pq * infProd)) ≤ 3 * L :=
          (div_le_iff₀ hL_pos).mp hL_ratio
        have h2 : 2 * q ^ 2 * (pq * S_harm) ≤ 192 * Real.exp 1 * pq * Bconst * infAB * L := by
          calc 2 * q ^ 2 * (pq * S_harm)
              ≤ 2 * q ^ 2 * (32 * Real.exp 1 * Bconst * infAB *
                  Real.log (4 * Real.exp (3 / 2) * R / (pq * infProd))) := by gcongr
            _ ≤ 2 * q ^ 2 * (32 * Real.exp 1 * Bconst * infAB * (3 * L)) := by gcongr
            _ = 192 * Real.exp 1 * q ^ 2 * Bconst * infAB * L := by ring
            _ ≤ 192 * Real.exp 1 * pq * Bconst * infAB * L := by gcongr
        calc 2 * pq * (infAB + q ^ 2 * S_harm)
            = 2 * pq * infAB + 2 * q ^ 2 * (pq * S_harm) := by ring
          _ ≤ 2 * pq * Bconst * infAB * L + 192 * Real.exp 1 * pq * Bconst * infAB * L :=
              add_le_add h1 h2
          _ = (2 + 192 * Real.exp 1) * pq * Bconst * infAB * L := by ring
      have hcancel : influenceBoundConst * K * ((2 + 192 * Real.exp 1) * pq * Bconst * infAB) =
          q ^ 2 * infAB := by
        dsimp only [influenceBoundConst, K]
        have hden1 : (2 : ℝ) + 192 * Real.exp 1 ≠ 0 := by positivity
        field_simp [hden1, hpq.ne', hBpos.ne']
      calc influenceBoundConst * K * talagrandPersp R (pq * infProd)
          ≤ influenceBoundConst * K * (talagrandPersp R (pq * Ibar) +
              (2 + 192 * Real.exp 1) * pq * Bconst * infAB) :=
            mul_le_mul_of_nonneg_left (hpersp_sub.trans (add_le_add le_rfl hinc_div))
              (mul_nonneg hc_nn hK_nn)
        _ = influenceBoundConst * K * talagrandPersp R (pq * Ibar) + q ^ 2 * infAB := by
            rw [mul_add, hcancel]
        _ ≤ productGap p A' B' := hlower_Ibar

/-- Explicit-constant influence lower bound for `productGap` over any finite index type `ι`. -/
theorem productGap_influence_bound_fintype {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    let R := Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B)
    influenceBoundConst *
        (min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)) *
        talagrandPersp R ((p : ℝ) * (1 - p) * totalInfProduct p A B) ≤
      productGap p A B := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := productGap_influence_bound_fin_explicit p hp0 hp1
    (isUpperSet_relabelEvent e hA) (isUpperSet_relabelEvent e hB)
  simpa only [bernoulliHomMeasure_real_relabelEvent, totalInfProduct_relabelEvent,
    productGap_relabelEvent] using h

/-- Explicit-constant influence lower bound for `productGap` expressed via
`infLowerBoundTerm`. -/
theorem productGap_influence_bound_explicit {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    influenceBoundConst * infLowerBoundTerm p A B ≤ productGap p A B := by
  rw [infLowerBoundTerm_eq_mul_talagrandPersp, ← mul_assoc]
  exact productGap_influence_bound_fintype p hp0 hp1 hA hB

/-- Existential universal-constant influence lower bound for `productGap` on `Fin n → Bool`. -/
theorem productGap_influence_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ (n : ℕ) {A B : Set (Fin n → Bool)},
      IsUpperSet A → IsUpperSet B →
      c * infLowerBoundTerm p A B ≤ productGap p A B :=
  ⟨influenceBoundConst, influenceBoundConst_pos, fun p hp0 hp1 _ _ _ hA hB ↦
    productGap_influence_bound_explicit p hp0 hp1 hA hB⟩

/-- Explicit-constant influence lower bound for `bkGap` expressed via `infLowerBoundTerm`. -/
theorem bkGap_influence_bound_explicit {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    influenceBoundConst * infLowerBoundTerm p A B ≤ bkGap p A B :=
  (productGap_influence_bound_explicit p hp0 hp1 hA hB).trans (productGap_le_bkGap p hA hB)

/-- Influence lower bound on the van den Berg–Kesten gap (`thm:influence-bound`). -/
theorem bkGap_influence_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ (n : ℕ), 1 ≤ n → ∀ {A B : Set (Fin n → Bool)},
      IsUpperSet A → IsUpperSet B →
      (if (bernoulliHomMeasure (Fin n) p).real A * (bernoulliHomMeasure (Fin n) p).real B = 0
        then 0
        else c * (min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)) *
          Real.sqrt ((bernoulliHomMeasure (Fin n) p).real A *
            (bernoulliHomMeasure (Fin n) p).real B) *
          talagrandPhi ((p : ℝ) * (1 - p) * totalInfProduct p A B /
            Real.sqrt ((bernoulliHomMeasure (Fin n) p).real A *
              (bernoulliHomMeasure (Fin n) p).real B))) ≤
        bkGap p A B := by
  refine ⟨influenceBoundConst, influenceBoundConst_pos, fun p hp0 hp1 n _ A B hA hB ↦ ?_⟩
  let R := Real.sqrt ((bernoulliHomMeasure (Fin n) p).real A *
    (bernoulliHomMeasure (Fin n) p).real B)
  by_cases hprod :
      (bernoulliHomMeasure (Fin n) p).real A * (bernoulliHomMeasure (Fin n) p).real B = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hprod h]; exact bkGap_nonneg p hA hB
  · have hprod_pos : 0 <
        (bernoulliHomMeasure (Fin n) p).real A * (bernoulliHomMeasure (Fin n) p).real B :=
      lt_of_le_of_ne (mul_nonneg measureReal_nonneg measureReal_nonneg) (Ne.symm hprod)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hprod_pos
    have hpqI_nn : 0 ≤ (p : ℝ) * (1 - p) * totalInfProduct p A B :=
      mul_nonneg (mul_nonneg hp0.le (sub_pos.mpr hp1).le) (totalInfProduct_nonneg p A B)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hprod]
    have hbd := bkGap_influence_bound_explicit p hp0 hp1 hA hB
    rw [infLowerBoundTerm_eq_mul_talagrandPersp,
      talagrandPersp_eq_mul_of_pos_of_nonneg hR_pos hpqI_nn] at hbd
    exact (le_of_eq (by ring)).trans hbd

/-- Uniform $p = 1/2$ specialization of Theorem `thm:influence-bound` on any finite index set. -/
theorem bkGap_influence_bound_half {ι : Type*} [Fintype ι] {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let R := Real.sqrt ((bernoulliHomMeasure ι pHalf).real A *
      (bernoulliHomMeasure ι pHalf).real B)
    influenceBoundConst * R * talagrandPhi (totalInfProduct pHalf A B / (4 * R)) ≤
      bkGap pHalf A B := by
  intro pHalf R
  by_cases hR : R = 0
  · rw [hR, mul_zero, zero_mul]; exact bkGap_nonneg pHalf hA hB
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have hp0 : 0 < (pHalf : ℝ) := by norm_num [pHalf]
    have hp1 : (pHalf : ℝ) < 1 := by norm_num [pHalf]
    have hpv : (pHalf : ℝ) = 1 / 2 := rfl
    have hK : min (pHalf : ℝ) (1 - pHalf) ^ 2 /
        ((pHalf : ℝ) * (1 - pHalf) * kkHyperconst pHalf) = 1 := by
      rw [hpv, kkHyperconst_half]; norm_num
    have hpq : (pHalf : ℝ) * (1 - pHalf) = 1 / 4 := by rw [hpv]; norm_num
    have hI_nn : 0 ≤ (pHalf : ℝ) * (1 - pHalf) * totalInfProduct pHalf A B := by
      rw [hpq]; exact mul_nonneg (by norm_num) (totalInfProduct_nonneg pHalf A B)
    have hbd := bkGap_influence_bound_explicit pHalf hp0 hp1 hA hB
    rw [infLowerBoundTerm_eq_mul_talagrandPersp, hK,
      talagrandPersp_eq_mul_of_pos_of_nonneg hR_pos hI_nn, hpq] at hbd
    rw [show (1 / 4 : ℝ) * totalInfProduct pHalf A B / R =
        totalInfProduct pHalf A B / (4 * R) by ring] at hbd
    linarith

end InfluenceLowerBound

/-! ### Theorem `thm:SDP-bound`: symmetric disjoint pivot and influence lower bound -/

section SDPLowerBound

/-- Symmetric disjoint pivot and influence lower bound for `productGap` (`thm:SDP-bound`). -/
theorem productGap_sdp_bound {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    sdpLowerBound p A B ≤ productGap p A B := by
  rw [sdpLowerBound_def]; dsimp only
  by_cases hrho : rhoL2Norm p A B = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrho h]; exact productGap_nonneg p A B
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrho]
    let ν := (bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)
    let M : ℝ := max ((p : ℝ) / (1 - (p : ℝ))) ((1 - (p : ℝ)) / (p : ℝ))
    let pq : ℝ := (p : ℝ) * (1 - (p : ℝ))
    let q : ℝ := min (p : ℝ) (1 - (p : ℝ))
    let z : ℝ := pq * rhoL2Norm p A B
    let d : ℝ := productGap p A B
    let R : ℝ := Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B)
    have hM : 1 ≤ M := one_le_max_odds hp0 hp1
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    have hrho_pos : 0 < rhoL2Norm p A B := lt_of_le_of_ne (rhoL2Norm_nonneg p A B) (Ne.symm hrho)
    have hpq_pos : 0 < pq := mul_pos hp0 (sub_pos.mpr hp1)
    have hz_pos : 0 < z := mul_pos hpq_pos hrho_pos
    have hzR : z ≤ R := pq_mul_rhoL2Norm_le_sqrt_mul p hA hB
    have hR1 : R ≤ 1 := Real.sqrt_le_one.mpr <|
      (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans measureReal_le_one
    have hd_pos : 0 < d := by
      have hprod_pos : 0 < d * (1 - d) :=
        Real.sqrt_pos.mp (hz_pos.trans_le (pq_mul_rhoL2Norm_le p hA hB))
      exact lt_of_le_of_ne (productGap_nonneg p A B) fun h ↦ by simp [d, ← h] at hprod_pos
    have hdR : d ≤ R ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact productGap_le_mul p A B
    have hnorm_diag : Real.sqrt (∑ i : ι, (∫ u in defectEvent A B, diagChar (p : ℝ) i u ∂ν) ^ 2) =
        z := by
      have hsum : ∑ i : ι, (∫ u in defectEvent A B, diagChar (p : ℝ) i u ∂ν) ^ 2 =
          pq ^ 2 * ∑ i : ι, rhoCoord p A B i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [setIntegral_defectEvent_diagChar p hp0 hp1 hA hB i, mul_pow]
      rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpq_pos.le, ← rhoL2Norm_def]
    have hfirst := first_level_diagChar_bound p hp0 hp1 (defectEvent A B)
    dsimp only at hfirst
    rw [hnorm_diag, ← productGap_eq_defectEvent_measureReal p A B] at hfirst
    have hinv := first_level_inversion hM hz_pos hzR hR1 hd_pos hdR hfirst
    have hz_div : z / M = q ^ 2 * rhoL2Norm p A B := by
      rw [← pq_div_max_odds_eq_min_sq hp0 hp1]; dsimp only [z]; ring
    have hlhs_eq : z / (12 * M * Real.sqrt (Real.log (6 * M * R / z))) =
        q ^ 2 * rhoL2Norm p A B /
          (12 * Real.sqrt (Real.log (6 * R / (q ^ 2 * rhoL2Norm p A B)))) := by
      have harg : 6 * M * R / z = 6 * R / (q ^ 2 * rhoL2Norm p A B) := by
        rw [← hz_div]; field_simp [hM_pos.ne', hz_pos.ne']
      rw [harg, ← hz_div]; field_simp [hM_pos.ne']
    rwa [hlhs_eq] at hinv

/-- Symmetric disjoint pivot lower bound for `bkGap` in terms of `sdpLowerBound`. -/
theorem sdpLowerBound_le_bkGap {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    sdpLowerBound p A B ≤ bkGap p A B :=
  (productGap_sdp_bound p hp0 hp1 hA hB).trans (productGap_le_bkGap p hA hB)

/-- Equivalence between the unfolded SDP lower-bound expression and `sdpLowerBound`. -/
theorem bkGap_sdp_bound_eq_sdpLowerBound {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) :
    (let q := min (p : ℝ) (1 - p)
     if rhoL2Norm p A B = 0 then 0
     else q ^ 2 * rhoL2Norm p A B /
       (12 * Real.sqrt (Real.log (6 * Real.sqrt ((bernoulliHomMeasure ι p).real A *
         (bernoulliHomMeasure ι p).real B) / (q ^ 2 * rhoL2Norm p A B))))) =
      sdpLowerBound p A B :=
  (sdpLowerBound_def p A B).symm

/-- Symmetric disjoint pivot and influence lower bound for `bkGap` over any finite index set
(`thm:SDP-bound`). -/
theorem bkGap_sdp_bound {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    let q := min (p : ℝ) (1 - p)
    (if rhoL2Norm p A B = 0 then 0
      else q ^ 2 * rhoL2Norm p A B /
        (12 * Real.sqrt (Real.log (6 * Real.sqrt ((bernoulliHomMeasure ι p).real A *
          (bernoulliHomMeasure ι p).real B) / (q ^ 2 * rhoL2Norm p A B))))) ≤
      bkGap p A B := by
  dsimp only; rw [bkGap_sdp_bound_eq_sdpLowerBound]; exact sdpLowerBound_le_bkGap p hp0 hp1 hA hB

/-- Symmetric disjoint pivot and influence lower bound on `Fin n → Bool` (`thm:SDP-bound`). -/
theorem bkGap_sdp_bound_fin (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (n : ℕ) (_hn : 1 ≤ n) {A B : Set (Fin n → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    let q := min (p : ℝ) (1 - p)
    (if rhoL2Norm p A B = 0 then 0
      else q ^ 2 * rhoL2Norm p A B /
        (12 * Real.sqrt (Real.log (6 * Real.sqrt ((bernoulliHomMeasure (Fin n) p).real A *
          (bernoulliHomMeasure (Fin n) p).real B) / (q ^ 2 * rhoL2Norm p A B))))) ≤
      bkGap p A B :=
  bkGap_sdp_bound p hp0 hp1 hA hB

end SDPLowerBound

/-! ### Non-degenerate domain instantiations and asymptotic theorem linkages -/

section ConcreteWitnessesAndLinkages

/-- Strict positivity of `infLowerBoundTerm` for `thresholdEvent 3 1` at $p = 1 / 2$. -/
theorem threshold3_1_infLowerBoundTerm_pos :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < infLowerBoundTerm pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) := by
  intro pHalf
  have hpv : (pHalf : ℝ) = 1 / 2 := rfl
  have hμ : (bernoulliHomMeasure (Fin 3) pHalf).real (thresholdEvent 3 1) = 7 / 8 := by
    rw [bernoulliHomMeasure_real_thresholdEvent_one, hpv]; norm_num
  have hI : totalInfProduct pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) = 3 / 16 := by
    rw [totalInfProduct_def]; simp_rw [coordInf_thresholdEvent_one 2 pHalf]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpv]; norm_num
  have hK : min (pHalf : ℝ) (1 - pHalf) ^ 2 /
      ((pHalf : ℝ) * (1 - pHalf) * kkHyperconst pHalf) = 1 := by
    rw [hpv, kkHyperconst_half]; norm_num
  have hpq : (pHalf : ℝ) * (1 - pHalf) = 1 / 4 := by rw [hpv]; norm_num
  rw [infLowerBoundTerm_eq_mul_talagrandPersp, hμ, hI, hK, hpq, Real.sqrt_mul_self (by norm_num),
    one_mul, talagrandPersp_pos_eq (by norm_num) (by norm_num)]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  exact div_pos (by norm_num) (Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith))

/-- Strict positivity of `sdpLowerBound` for `thresholdEvent 3 1` at $p = 1 / 2$. -/
theorem threshold3_1_sdpLowerBound_pos :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < sdpLowerBound pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) := by
  intro pHalf
  have hpv : (pHalf : ℝ) = 1 / 2 := rfl
  have hμ : (bernoulliHomMeasure (Fin 3) pHalf).real (thresholdEvent 3 1) = 7 / 8 := by
    rw [bernoulliHomMeasure_real_thresholdEvent_one, hpv]; norm_num
  have hρ : rhoL2Norm pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) = 3 * Real.sqrt 3 / 16 := by
    rw [rhoL2Norm_def]
    simp_rw [show ∀ i : Fin 3,
        rhoCoord pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) i = 3 / 16 from fun i ↦ by
      rw [rhoCoord_def, coordInf_thresholdEvent_one 2 pHalf i,
        symmDisjointPivotProb_thresholdEvent_one 1 pHalf i, hpv]; norm_num]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      mul_comm (3 : ℝ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have hρ_pos : 0 < rhoL2Norm pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) := by
    rw [hρ]; positivity
  have hq : min (pHalf : ℝ) (1 - pHalf) = 1 / 2 := by rw [hpv]; norm_num
  rw [sdpLowerBound_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne', hμ, hρ, hq,
    Real.sqrt_mul_self (by norm_num)]
  have hsqrt3 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
  exact div_pos (by positivity) (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith))))

/-- Non-vacuous witness instantiating `bkGap_influence_bound_explicit` on
`thresholdEvent 3 1` at $p = 1 / 2$, confirming strict positivity of both sides. -/
theorem threshold3_1_bkGap_influence_bound :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < influenceBoundConst * infLowerBoundTerm pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) ∧
      influenceBoundConst * infLowerBoundTerm pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) ≤
        bkGap pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) := by
  intro pHalf
  exact ⟨mul_pos influenceBoundConst_pos threshold3_1_infLowerBoundTerm_pos,
    bkGap_influence_bound_explicit pHalf (by norm_num [pHalf]) (by norm_num [pHalf])
      (isUpperSet_thresholdEvent 3 1) (isUpperSet_thresholdEvent 3 1)⟩

/-- Non-vacuous witness instantiating `bkGap_sdp_bound` on `thresholdEvent 3 1` at $p = 1 / 2$,
confirming strict positivity of both `sdpLowerBound` and `bkGap`. -/
theorem threshold3_1_bkGap_sdp_bound :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < sdpLowerBound pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) ∧
      sdpLowerBound pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) ≤
        bkGap pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) ∧
      0 < bkGap pHalf (thresholdEvent 3 1) (thresholdEvent 3 1) := by
  intro pHalf
  have hpos := threshold3_1_sdpLowerBound_pos
  have hle := sdpLowerBound_le_bkGap pHalf (by norm_num [pHalf]) (by norm_num [pHalf])
    (isUpperSet_thresholdEvent 3 1) (isUpperSet_thresholdEvent 3 1)
  exact ⟨hpos, hle, hpos.trans_le hle⟩

/-- Asymptotic lower bound on `productGap p (thresholdEvent n 1) (thresholdEvent n 1)` derived
directly from `or_sdp_bound_asymp` and `productGap_sdp_bound`. -/
theorem or_productGap_sdp_lower_asymp {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ ∀ n ≥ N₀,
      c * (n : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤
        productGap p (thresholdEvent n 1) (thresholdEvent n 1) := by
  obtain ⟨c, _, N₀, hc, _, h⟩ := or_sdp_bound_asymp hp0 hp1
  exact ⟨c, N₀, hc, fun n hn ↦ (h n hn).1.trans
    (productGap_sdp_bound p hp0 hp1
      (isUpperSet_thresholdEvent n 1) (isUpperSet_thresholdEvent n 1))⟩

/-- Asymptotic lower bound on `bkGap p (thresholdEvent n 1) (thresholdEvent n 1)` derived
directly from `or_sdp_bound_asymp` and `sdpLowerBound_le_bkGap`. -/
theorem or_bkGap_sdp_lower_asymp {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ ∀ n ≥ N₀,
      c * (n : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤
        bkGap p (thresholdEvent n 1) (thresholdEvent n 1) := by
  obtain ⟨c, N₀, hc, h⟩ := or_productGap_sdp_lower_asymp hp0 hp1
  exact ⟨c, N₀, hc, fun n hn ↦ (h n hn).trans
    (productGap_le_bkGap p (isUpperSet_thresholdEvent n 1) (isUpperSet_thresholdEvent n 1))⟩

/-- Constant-order lower bound on `productGap` for the majority event at $p = 1 / 2$ derived
directly from `majority_influence_bound_asymp` and `productGap_influence_bound_explicit`. -/
theorem majority_productGap_influence_lower_asymp :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
      c ≤ productGap pHalf (thresholdEvent (2 * m + 1) (m + 1))
        (thresholdEvent (2 * m + 1) (m + 1)) := by
  intro pHalf
  obtain ⟨c, _, hc, _, h⟩ := majority_influence_bound_asymp
  refine ⟨influenceBoundConst * c, mul_pos influenceBoundConst_pos hc, fun m ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (h m).1 influenceBoundConst_pos.le).trans
    (productGap_influence_bound_explicit pHalf (by norm_num [pHalf]) (by norm_num [pHalf])
      (isUpperSet_thresholdEvent (2 * m + 1) (m + 1))
      (isUpperSet_thresholdEvent (2 * m + 1) (m + 1)))

/-- Constant-order lower bound on `bkGap` for the majority event at $p = 1 / 2$ derived
directly from `majority_influence_bound_asymp` and `bkGap_influence_bound_explicit`. -/
theorem majority_bkGap_influence_lower_asymp :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
      c ≤ bkGap pHalf (thresholdEvent (2 * m + 1) (m + 1))
        (thresholdEvent (2 * m + 1) (m + 1)) := by
  intro pHalf
  obtain ⟨c, hc, h⟩ := majority_productGap_influence_lower_asymp
  exact ⟨c, hc, fun m ↦ (h m).trans (productGap_le_bkGap pHalf
    (isUpperSet_thresholdEvent (2 * m + 1) (m + 1))
    (isUpperSet_thresholdEvent (2 * m + 1) (m + 1)))⟩

end ConcreteWitnessesAndLinkages

end Papers.arxiv_2610_32658
