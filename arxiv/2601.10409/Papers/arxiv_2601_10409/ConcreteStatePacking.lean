module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2601_10409.StateRecurrence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Half-Packing Bound on the Reachable Quantum State Torus

Formalization of the refined half-packing bound on the reachable state torus
(, `PRL_main.tex:311-316`) for Marcin Kotowski and Michał
Oszmaniec, *"Tight bounds on recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`),
proved under standard Lean axioms:

* `two_mul_packingNumber_eigenStateTorus_le`: for `3 ≤ d`, any pure state `ψ₀ : PureState d`,
  and `0 < ε < 1 / 4`, `2 * packingNumber (eigenStateTorus ψ₀) ε ≤ (2 * π / ε + 1) ^ (d - 1)`.
* `two_mul_packingNumber_stateTorus_le`: corresponding bound for `stateTorus H hH ψ₀` under any
  Hermitian Hamiltonian `H`.

## Main declarations

* `two_mul_packingNumber_eigenStateTorus_le`
* `two_mul_packingNumber_stateTorus_le`

## Source correspondence

*  (`PRL_main.tex:311-316`):
  `two_mul_packingNumber_eigenStateTorus_le`, `two_mul_packingNumber_stateTorus_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix
open MeasureTheory MeasureTheory.Measure

/-! ### 1. Box Lift from `eigenStateTorus` to Euclidean Space -/

section BoxLift

private lemma lift_packing_eigenStateTorus {m : ℕ} (ψ₀ : PureState (m + 1))
    {ε : ℝ} (hε0 : 0 < ε) (A : Finset (PureState (m + 1)))
    (hA : IsPackingOf (eigenStateTorus ψ₀) ε A) :
    ∃ (r : Fin m → ℝ) (U : Finset (EuclideanSpace ℝ (Fin m))),
      (∀ j, 0 ≤ r j) ∧
      (∑ j : Fin m, r j ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1)) ∧
      (∀ u ∈ U, ∀ j, u j ∈ Set.Icc 0 (2 * Real.pi * r j)) ∧
      U.card = A.card ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε ≤ ‖u - v‖) := by
  classical
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) ↦ ‖ψ₀.1 i‖ ^ 2) Finset.univ_nonempty
  have hsum_one : ∑ i : Fin (m + 1), ‖ψ₀.1 i‖ ^ 2 = 1 :=
    isPureStateVec_iff_sum_norm_sq.mp ψ₀.2
  have hi₀_ge : 1 ≤ ((m : ℝ) + 1) * ‖ψ₀.1 i₀‖ ^ 2 := by
    calc
      (1 : ℝ) = ∑ i : Fin (m + 1), ‖ψ₀.1 i‖ ^ 2 := hsum_one.symm
      _ ≤ ∑ _i : Fin (m + 1), ‖ψ₀.1 i₀‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = ((m : ℝ) + 1) * ‖ψ₀.1 i₀‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  let r : Fin m → ℝ := fun j ↦ ‖ψ₀.1 (i₀.succAbove j)‖
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ norm_nonneg _
  have hsum_split : ‖ψ₀.1 i₀‖ ^ 2 + ∑ j : Fin m, r j ^ 2 = 1 := by
    rw [← Fin.sum_univ_succAbove (fun i : Fin (m + 1) ↦ ‖ψ₀.1 i‖ ^ 2) i₀, hsum_one]
  have hr_sq : ∑ j : Fin m, r j ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hm1_pos]
    nlinarith
  let θ : EuclideanSpace ℝ (Fin m) → Fin (m + 1) → ℝ := fun u ↦
    Fin.insertNth i₀ 0 (fun j ↦ if r j = 0 then 0 else u j / r j)
  let Φ : EuclideanSpace ℝ (Fin m) → PureState (m + 1) := fun u ↦
    ⟨phaseModulateVec ψ₀.1 (θ u), isPureStateVec_phaseModulateVec (θ u) ψ₀.2⟩
  have hΦ_dist : ∀ u v : EuclideanSpace ℝ (Fin m), dist (Φ u) (Φ v) ≤ ‖u - v‖ := by
    intro u v
    have h1 : dist (Φ u) (Φ v) ≤ ‖(Φ u).1 - (Φ v).1‖ :=
      PureState.dist_le_norm_sub (Φ u) (Φ v)
    have h2 : ‖(Φ u).1 - (Φ v).1‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      have hphase := norm_phaseModulateVec_sub_sq_le ψ₀.1 (θ u) (θ v)
      have hsum_eq : ∑ k : Fin (m + 1), ‖ψ₀.1 k‖ ^ 2 * (θ u k - θ v k) ^ 2 =
          ∑ j : Fin m, r j ^ 2 *
            ((if r j = 0 then 0 else u j / r j) - (if r j = 0 then 0 else v j / r j)) ^ 2 := by
        rw [Fin.sum_univ_succAbove (fun k ↦ ‖ψ₀.1 k‖ ^ 2 * (θ u k - θ v k) ^ 2) i₀]
        simp only [θ, Fin.insertNth_apply_same, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      have hterm : ∑ j : Fin m, r j ^ 2 *
            ((if r j = 0 then 0 else u j / r j) -
              (if r j = 0 then 0 else v j / r j)) ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        by_cases hrj : r j = 0
        · simp [hrj, sq_nonneg]
        · simp only [hrj, ↓reduceIte]
          have heq : r j ^ 2 * (u j / r j - v j / r j) ^ 2 = (u j - v j) ^ 2 := by
            field_simp [hrj]
          exact heq.le
      exact hphase.trans (hsum_eq.symm ▸ hterm)
    have h3 : ‖(Φ u).1 - (Φ v).1‖ ≤ ‖u - v‖ := by
      nlinarith [norm_nonneg ((Φ u).1 - (Φ v).1), norm_nonneg (u - v)]
    exact h1.trans h3
  have h_lift : ∀ ψ ∈ eigenStateTorus ψ₀, ∃ u : EuclideanSpace ℝ (Fin m),
      (∀ j, u j ∈ Set.Icc 0 (2 * Real.pi * r j)) ∧ dist ψ (Φ u) = 0 := by
    intro ψ hψ
    rcases (mem_eigenStateTorus).mp hψ with ⟨φ, hφ⟩
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦
      2 * Real.pi * Int.fract ((φ (i₀.succAbove j) - φ i₀) / (2 * Real.pi)) * r j
    refine ⟨u, fun j ↦ ?_, ?_⟩
    · have hf0 : 0 ≤ Int.fract ((φ (i₀.succAbove j) - φ i₀) / (2 * Real.pi)) :=
        Int.fract_nonneg _
      have hf1 : Int.fract ((φ (i₀.succAbove j) - φ i₀) / (2 * Real.pi)) ≤ 1 :=
        (Int.fract_lt_one _).le
      have h2pi : 0 ≤ 2 * Real.pi := by positivity
      refine ⟨mul_nonneg (mul_nonneg h2pi hf0) (hr0 j), ?_⟩
      calc
        u j = 2 * Real.pi * Int.fract ((φ (i₀.succAbove j) - φ i₀) / (2 * Real.pi)) * r j := rfl
        _ ≤ (2 * Real.pi * 1) * r j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 h2pi) (hr0 j)
        _ = 2 * Real.pi * r j := by ring
    · have hshift := phaseModulateVec_fract_shift (a := ψ₀.1) φ Finset.univ i₀
      have hvec_eq : (Φ u).1 = Complex.exp (-Complex.I * (φ i₀ : ℂ)) • ψ.1 := by
        rw [hφ, ← hshift]
        ext k
        simp only [Φ, phaseModulateVec_apply, Finset.mem_univ, ↓reduceIte]
        by_cases hk : k = i₀
        · subst hk
          simp [θ, Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp only [θ, Fin.insertNth_apply_succAbove]
          by_cases hrj : r j = 0
          · have hzero : ψ₀.1 (i₀.succAbove j) = 0 := norm_eq_zero.mp hrj
            simp [hzero]
          · simp only [hrj, ↓reduceIte]
            have hu_eq : u j / r j =
                2 * Real.pi * Int.fract ((φ (i₀.succAbove j) - φ i₀) / (2 * Real.pi)) := by
              change (2 * Real.pi * Int.fract ((φ (i₀.succAbove j) - φ i₀) /
                (2 * Real.pi)) * r j) / r j = _
              exact mul_div_cancel_right₀ _ hrj
            rw [hu_eq]
      have hnorm_exp : ‖Complex.exp (-Complex.I * (φ i₀ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (φ i₀ : ℂ) = ((-(φ i₀) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [PureState.dist_eq, hvec_eq, pureTraceDist_smul_right hnorm_exp,
        pureTraceDist_self ψ.2]
  have h_ex : ∀ ψ : PureState (m + 1), ∃ u : EuclideanSpace ℝ (Fin m),
      ψ ∈ eigenStateTorus ψ₀ →
        (∀ j, u j ∈ Set.Icc 0 (2 * Real.pi * r j)) ∧ dist ψ (Φ u) = 0 := fun ψ ↦ by
    by_cases hψ : ψ ∈ eigenStateTorus ψ₀
    · rcases h_lift ψ hψ with ⟨u, huQ, hud⟩
      exact ⟨u, fun _ ↦ ⟨huQ, hud⟩⟩
    · exact ⟨0, fun h ↦ absurd h hψ⟩
  choose f hf using h_ex
  have hsep_A : ∀ ψ ∈ A, ∀ ψ' ∈ A, ψ ≠ ψ' → ε ≤ ‖f ψ - f ψ'‖ := by
    intro ψ hψ ψ' hψ' hne
    have hε_le : ε ≤ dist ψ ψ' := hA.2 ψ hψ ψ' hψ' hne
    have hd1 : dist ψ (Φ (f ψ)) = 0 := (hf ψ (hA.1 hψ)).2
    have hd2 : dist (Φ (f ψ')) ψ' = 0 := by
      rw [dist_comm]
      exact (hf ψ' (hA.1 hψ')).2
    have htri : dist ψ ψ' ≤ dist (Φ (f ψ)) (Φ (f ψ')) := by
      linarith [dist_triangle ψ (Φ (f ψ)) ψ', dist_triangle (Φ (f ψ)) (Φ (f ψ')) ψ']
    exact hε_le.trans (htri.trans (hΦ_dist (f ψ) (f ψ')))
  have hinj : Set.InjOn f (↑A : Set (PureState (m + 1))) := by
    intro ψ hψ ψ' hψ' hfeq
    by_contra hne
    have hge : ε ≤ ‖f ψ - f ψ'‖ := hsep_A ψ hψ ψ' hψ' hne
    rw [hfeq, sub_self, norm_zero] at hge
    exact hε0.not_ge hge
  refine ⟨r, A.image f, hr0, hr_sq, ?_, Finset.card_image_of_injOn hinj, ?_⟩
  · intro u hu j
    rcases Finset.mem_image.mp hu with ⟨ψ, hψ, rfl⟩
    exact (hf ψ (hA.1 hψ)).1 j
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨ψ, hψ, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨ψ', hψ', rfl⟩
    exact hsep_A ψ hψ ψ' hψ' fun h ↦ huv (congrArg f h)

end BoxLift

/-! ### 2. Small Dimensions `2 ≤ m ≤ 11` via Expanded Box Packing -/

section SmallDimensions

private lemma am_gm_fin {m : ℕ} (hm : 0 < m) {z : Fin m → ℝ} (hz : ∀ j, 0 ≤ z j) :
    ∏ j : Fin m, z j ≤ ((∑ j : Fin m, z j) / (m : ℝ)) ^ m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w j := fun _ _ ↦ by positivity
  have hw1 : ∑ j ∈ (Finset.univ : Finset (Fin m)), w j = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hmR.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 fun j _ ↦ hz j
  have hpow : (∏ j : Fin m, z j ^ (1 / (m : ℝ))) ^ m ≤ (∑ j : Fin m, w j * z j) ^ m :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hz j) _) ham m
  have hlhs : (∏ j : Fin m, z j ^ (1 / (m : ℝ))) ^ m = ∏ j : Fin m, z j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz j), one_div_mul_cancel hmR.ne', Real.rpow_one]
  have hrhs : ∑ j : Fin m, w j * z j = (∑ j : Fin m, z j) / (m : ℝ) := by
    rw [← Finset.mul_sum]
    simp [div_eq_mul_inv, mul_comm]
  rwa [hlhs, hrhs] at hpow

private lemma norm_apply_le_euclidean {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    |x j| ≤ ‖x‖ := by
  have hsq : |x j| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖x k‖)) (Finset.mem_univ j)
    simpa [Real.norm_eq_abs, sq_abs] using hle
  nlinarith [abs_nonneg (x j), norm_nonneg x]

private lemma volume_expanded_box_le {m : ℕ} (hm : 0 < m) {r : Fin m → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr_sq : ∑ j : Fin m, r j ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1))
    {ε : ℝ} (hε0 : 0 < ε) :
    volume ({ x : EuclideanSpace ℝ (Fin m) |
      ∀ j, x j ∈ Set.Ioo (-ε / 2) (2 * Real.pi * r j + ε / 2) }) ≠ ⊤ ∧
      (volume ({ x : EuclideanSpace ℝ (Fin m) |
        ∀ j, x j ∈ Set.Ioo (-ε / 2) (2 * Real.pi * r j + ε / 2) })).toReal ≤
        (2 * Real.pi / Real.sqrt ((m : ℝ) + 1) + ε) ^ m := by
  let Q_exp : Set (EuclideanSpace ℝ (Fin m)) :=
    { x | ∀ j, x j ∈ Set.Ioo (-ε / 2) (2 * Real.pi * r j + ε / 2) }
  let box : Set (Fin m → ℝ) :=
    Set.univ.pi fun j ↦ Set.Ioo (-ε / 2) (2 * Real.pi * r j + ε / 2)
  have h_open : IsOpen Q_exp := by
    have heq : Q_exp = ⋂ j : Fin m,
        (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) ⁻¹'
          Set.Ioo (-ε / 2) (2 * Real.pi * r j + ε / 2) := by
      ext x; simp [Q_exp]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)
  have h_pre : (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' Q_exp = box := by
    ext x; simp [Q_exp, box]
  have h_vol : volume Q_exp = ∏ j : Fin m, ENNReal.ofReal (2 * Real.pi * r j + ε) := by
    rw [← (PiLp.volume_preserving_toLp (Fin m)).measure_preimage
      h_open.measurableSet.nullMeasurableSet, h_pre]
    rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.volume_Ioo]
    congr 1; ring
  have h_ne_top : volume Q_exp ≠ ⊤ := by
    rw [h_vol]
    exact ENNReal.prod_ne_top fun j _ ↦ ENNReal.ofReal_ne_top
  refine ⟨h_ne_top, ?_⟩
  have hterm_nn : ∀ j : Fin m, 0 ≤ 2 * Real.pi * r j + ε := fun j ↦ by
    have := hr0 j; positivity
  have h_toReal : (volume Q_exp).toReal = ∏ j : Fin m, (2 * Real.pi * r j + ε) := by
    rw [h_vol, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact ENNReal.toReal_ofReal (hterm_nn j)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_r : ∑ j : Fin m, r j ≤ (m : ℝ) / Real.sqrt ((m : ℝ) + 1) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) r
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq_le : (∑ j : Fin m, r j) ^ 2 ≤ ((m : ℝ) / Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      calc
        (∑ j : Fin m, r j) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, r j ^ 2 := hcs
        _ ≤ (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hr_sq hmR.le
        _ = (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by ring
    have hsum_nn : 0 ≤ ∑ j : Fin m, r j := Finset.sum_nonneg fun j _ ↦ hr0 j
    nlinarith [div_nonneg hmR.le (Real.sqrt_nonneg ((m : ℝ) + 1))]
  have ham := am_gm_fin hm (z := fun j ↦ 2 * Real.pi * r j + ε) hterm_nn
  have hmean : (∑ j : Fin m, (2 * Real.pi * r j + ε)) / (m : ℝ) ≤
      2 * Real.pi / Real.sqrt ((m : ℝ) + 1) + ε := by
    have hsum_eq : ∑ j : Fin m, (2 * Real.pi * r j + ε) =
        2 * Real.pi * (∑ j : Fin m, r j) + (m : ℝ) * ε := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq, add_div, mul_div_cancel_left₀ _ hmR.ne']
    have h1 : 2 * Real.pi * (∑ j : Fin m, r j) / (m : ℝ) ≤
        2 * Real.pi * ((m : ℝ) / Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) := by
      gcongr
    have h2 : 2 * Real.pi * ((m : ℝ) / Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) =
        2 * Real.pi / Real.sqrt ((m : ℝ) + 1) := by
      field_simp [hmR.ne']
    linarith
  have hmean_nn : 0 ≤ (∑ j : Fin m, (2 * Real.pi * r j + ε)) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ hterm_nn j) hmR.le
  rw [h_toReal]
  exact ham.trans (pow_le_pow_left₀ hmean_nn hmean m)

private lemma linear_factor_eps_le {c ε : ℝ} (hc : 1 ≤ c) (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    4 * Real.pi / (c * ε) + 2 ≤ ((16 * Real.pi / c + 2) / (8 * Real.pi + 1)) *
      (2 * Real.pi / ε + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  have hden1 : 0 < c * ε := mul_pos hc0 hε0
  have hden2 : 0 < 8 * Real.pi + 1 := by positivity
  rw [← sub_nonneg]
  have hid : ((16 * Real.pi / c + 2) / (8 * Real.pi + 1)) * (2 * Real.pi / ε + 1) -
      (4 * Real.pi / (c * ε) + 2) =
      4 * Real.pi * (c - 1) * (1 - 4 * ε) / ((8 * Real.pi + 1) * (c * ε)) := by
    field_simp [hc0.ne', hε0.ne', hden2.ne']
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc))
    (by linarith)) (mul_pos hden2 hden1).le

private lemma volume_unitBall_euclidean_pos (m : ℕ) [NeZero m] :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal := by
  rw [EuclideanSpace.volume_ball (Fin m) 0 1, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

private lemma two_mul_factor_pow_le_volume_unitBall {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 11)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    2 * (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal *
        (2 * Real.pi / ε + 1) ^ m := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_d2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_u2 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hX_nn : 0 ≤ 2 * Real.pi / ε + 1 := by positivity
  have hfactor_step : ∀ {c₀ : ℝ} (hc₀1 : 1 ≤ c₀) (hc₀_le : c₀ ≤ Real.sqrt ((m : ℝ) + 1))
      {q : ℝ} (hq : (16 * Real.pi / c₀ + 2) / (8 * Real.pi + 1) ≤ q)
      (hq_pow : 2 * q ^ m ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal),
      2 * (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal *
          (2 * Real.pi / ε + 1) ^ m := by
    intro c₀ hc₀1 hc₀_le q hq hq_pow
    have hc₀0 : 0 < c₀ := by linarith
    have h1 : 4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2 ≤ 4 * Real.pi / (c₀ * ε) + 2 := by
      gcongr
    have h2 : 4 * Real.pi / (c₀ * ε) + 2 ≤ q * (2 * Real.pi / ε + 1) :=
      (linear_factor_eps_le hc₀1 hε0 hε_lt).trans (mul_le_mul_of_nonneg_right hq hX_nn)
    have hpow : (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m ≤
        q ^ m * (2 * Real.pi / ε + 1) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (h1.trans h2) m
    calc
      2 * (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m
          ≤ 2 * (q ^ m * (2 * Real.pi / ε + 1) ^ m) :=
        mul_le_mul_of_nonneg_left hpow zero_le_two
      _ = (2 * q ^ m) * (2 * Real.pi / ε + 1) ^ m := by ring
      _ ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal *
            (2 * Real.pi / ε + 1) ^ m :=
        mul_le_mul_of_nonneg_right hq_pow (pow_nonneg hX_nn m)
  interval_cases m
  · have hc₀ : (1.73 : ℝ) ≤ Real.sqrt ((2 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 1.73 + 2) / (8 * Real.pi + 1) ≤ (1.2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      rw [show 16 * Real.pi / (1.73 : ℝ) = (1600 / 173 : ℝ) * Real.pi by ring]
      linarith
    have hvol : 2 * (1.2 : ℝ) ^ 2 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
      rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      norm_num; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (2 : ℝ) ≤ Real.sqrt ((3 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 2 + 2) / (8 * Real.pi + 1) ≤ (26 / 25 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (26 / 25 : ℝ) ^ 3 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal := by
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      norm_num; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (2 : ℝ) ≤ Real.sqrt ((4 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 2 + 2) / (8 * Real.pi + 1) ≤ (26 / 25 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (26 / 25 : ℝ) ^ 4 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      norm_num [Nat.factorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (2 : ℝ) ≤ Real.sqrt ((5 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 2 + 2) / (8 * Real.pi + 1) ≤ (26 / 25 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (26 / 25 : ℝ) ^ 5 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      norm_num [Nat.doubleFactorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (2 : ℝ) ≤ Real.sqrt ((6 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 2 + 2) / (8 * Real.pi + 1) ≤ (26 / 25 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (26 / 25 : ℝ) ^ 6 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi3p : (27 : ℝ) ≤ Real.pi ^ 3 := by
        have h := pow_le_pow_left₀ zero_le_three hpi3.le 3; norm_num at h; exact h
      norm_num [Nat.factorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (2 : ℝ) ≤ Real.sqrt ((7 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 2 + 2) / (8 * Real.pi + 1) ≤ (26 / 25 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (26 / 25 : ℝ) ^ 7 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi3p : (27 : ℝ) ≤ Real.pi ^ 3 := by
        have h := pow_le_pow_left₀ zero_le_three hpi3.le 3; norm_num at h; exact h
      norm_num [Nat.doubleFactorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (3 : ℝ) ≤ Real.sqrt ((8 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 3 + 2) / (8 * Real.pi + 1) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (3 / 4 : ℝ) ^ 8 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi4 : (81 : ℝ) ≤ Real.pi ^ 4 := by
        have h := pow_le_pow_left₀ zero_le_three hpi3.le 4; norm_num at h; exact h
      norm_num [Nat.factorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (3 : ℝ) ≤ Real.sqrt ((9 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 3 + 2) / (8 * Real.pi + 1) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (3 / 4 : ℝ) ^ 9 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 9)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_odd (k := 4) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi4 : (81 : ℝ) ≤ Real.pi ^ 4 := by
        have h := pow_le_pow_left₀ zero_le_three hpi3.le 4; norm_num at h; exact h
      norm_num [Nat.doubleFactorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (3 : ℝ) ≤ Real.sqrt ((10 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 3 + 2) / (8 * Real.pi + 1) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (3 / 4 : ℝ) ^ 10 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_even (k := 5) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi5 : (243 : ℝ) ≤ Real.pi ^ 5 := by
        have h := pow_le_pow_left₀ zero_le_three hpi3.le 5; norm_num at h; exact h
      norm_num [Nat.factorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol
  · have hc₀ : (3 : ℝ) ≤ Real.sqrt ((11 : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hq : (16 * Real.pi / 3 + 2) / (8 * Real.pi + 1) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvol : 2 * (3 / 4 : ℝ) ^ 11 ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 11)) 1)).toReal := by
      rw [InnerProductSpace.volume_ball_of_dim_odd (k := 5) (by simp),
        finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpi5 : (243 : ℝ) ≤ Real.pi ^ 5 := by
        have h := pow_le_pow_left₀ zero_le_three hpi3.le 5; norm_num at h; exact h
      norm_num [Nat.doubleFactorial]; linarith
    exact hfactor_step (by norm_num) hc₀ hq hvol

private lemma two_mul_card_le_of_small_dim {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 11)
    {r : Fin m → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr_sq : ∑ j, r j ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1))
    {U : Finset (EuclideanSpace ℝ (Fin m))} {ε : ℝ}
    (hUQ : ∀ u ∈ U, ∀ j, u j ∈ Set.Icc 0 (2 * Real.pi * r j))
    (hU_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε ≤ ‖u - v‖)
    (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    2 * (U.card : ℝ) ≤ (2 * Real.pi / ε + 1) ^ m := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : 0 < m := by omega
  let Q_exp : Set (EuclideanSpace ℝ (Fin m)) :=
    { x | ∀ j, x j ∈ Set.Ioo (-ε / 2) (2 * Real.pi * r j + ε / 2) }
  have hsub : ∀ u ∈ U, Metric.ball u (ε / 2) ⊆ Q_exp := by
    intro u hu x hx j
    have hx_norm : ‖x - u‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hcoord : |x j - u j| < ε / 2 :=
      ((norm_apply_le_euclidean (x - u) j).trans_lt hx_norm)
    have huj := hUQ u hu j
    rw [abs_sub_lt_iff] at hcoord
    exact ⟨by linarith [huj.1], by linarith [huj.2]⟩
  have hdisj : (↑U : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint
      (fun u ↦ Metric.ball u (ε / 2)) := by
    intro u hu v hv huv
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hU_sep u hu v hv huv]
  have hvol_sum : ∑ u ∈ U, volume (Metric.ball u (ε / 2)) ≤ volume Q_exp := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have hball_eq : ∀ u : EuclideanSpace ℝ (Fin m),
      volume (Metric.ball u (ε / 2)) =
        ENNReal.ofReal ((ε / 2) ^ m) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := fun u ↦ by
    rw [Measure.addHaar_ball volume u (by positivity), finrank_euclideanSpace_fin]
  have hsum_eq : ∑ u ∈ U, volume (Metric.ball u (ε / 2)) =
      (U.card : ENNReal) *
        (ENNReal.ofReal ((ε / 2) ^ m) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
    simp_rw [hball_eq, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hQ_ne_top, hQ_le⟩ := volume_expanded_box_le hm_pos hr0 hr_sq hε0
  rw [hsum_eq] at hvol_sum
  have hreal_le : (U.card : ℝ) * ((ε / 2) ^ m *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal) ≤
      (2 * Real.pi / Real.sqrt ((m : ℝ) + 1) + ε) ^ m := by
    have h1 := ENNReal.toReal_mono hQ_ne_top hvol_sum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans hQ_le
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal
  have hω_pos : 0 < ω := volume_unitBall_euclidean_pos m
  have hscale : 2 * Real.pi / Real.sqrt ((m : ℝ) + 1) + ε =
      (ε / 2) * (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) := by
    field_simp [hε0.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne']
    ring
  have hpow_pos : 0 < (ε / 2) ^ m := by positivity
  have hcard_ω : (U.card : ℝ) * ω ≤ (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m := by
    rw [hscale, mul_pow] at hreal_le
    have hmul : (U.card : ℝ) * ω * (ε / 2) ^ m ≤
        (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m * (ε / 2) ^ m := by
      linarith
    exact le_of_mul_le_mul_right hmul hpow_pos
  have h2card_ω : ω * (2 * (U.card : ℝ)) ≤ ω * (2 * Real.pi / ε + 1) ^ m := by
    calc
      ω * (2 * (U.card : ℝ)) = 2 * ((U.card : ℝ) * ω) := by ring
      _ ≤ 2 * (4 * Real.pi / (Real.sqrt ((m : ℝ) + 1) * ε) + 2) ^ m :=
        mul_le_mul_of_nonneg_left hcard_ω zero_le_two
      _ ≤ ω * (2 * Real.pi / ε + 1) ^ m :=
        two_mul_factor_pow_le_volume_unitBall hm hm' hε0 hε_lt
  exact le_of_mul_le_mul_left h2card_ω hω_pos

end SmallDimensions

/-! ### 3. Large Dimensions `12 ≤ m` via Blichfeldt Density Argument -/

section LargeDimensions

private lemma box_subset_closedBall {m : ℕ} {r : Fin m → ℝ}
    (hr_sq : ∑ j : Fin m, r j ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1))
    {u : EuclideanSpace ℝ (Fin m)} (hu : ∀ j, u j ∈ Set.Icc 0 (2 * Real.pi * r j)) :
    u ∈ Metric.closedBall (WithLp.toLp 2 fun j ↦ Real.pi * r j) Real.pi := by
  let c : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ Real.pi * r j
  have hsq : ‖u - c‖ ^ 2 ≤ Real.pi ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin m, ‖(u - c) j‖ ^ 2 ≤ Real.pi ^ 2 * r j ^ 2 := fun j ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have huj := hu j
      have hc_j : c j = Real.pi * r j := rfl
      rw [hc_j]
      have habs : |u j - Real.pi * r j| ≤ Real.pi * r j := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [huj.2], by linarith [huj.1]⟩
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow] at hsq1
      exact hsq1
    have hsum1 : ∑ j : Fin m, ‖(u - c) j‖ ^ 2 ≤ ∑ j : Fin m, Real.pi ^ 2 * r j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    have hm_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      ∑ j : Fin m, ‖(u - c) j‖ ^ 2 ≤ Real.pi ^ 2 * ∑ j : Fin m, r j ^ 2 :=
        hsum1.trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ Real.pi ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (hr_sq.trans hm_le) (sq_nonneg _)
      _ = Real.pi ^ 2 := mul_one _
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (u - c), Real.pi_pos]

private lemma blichfeldt_density_sum_le {m : ℕ} {U : Finset (EuclideanSpace ℝ (Fin m))}
    {ε : ℝ} (hε0 : 0 < ε) (hU_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε ≤ ‖u - v‖)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∑ u ∈ U, max (0 : ℝ) (1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2) ≤ 1 := by
  let R_b : ℝ := ε / Real.sqrt 2
  have hR_pos : 0 < R_b := div_pos hε0 (Real.sqrt_pos.mpr two_pos)
  have hR_sq : R_b ^ 2 = ε ^ 2 / 2 := by
    dsimp [R_b]
    rw [div_pow, Real.sq_sqrt zero_le_two]
  let I : Finset (EuclideanSpace ℝ (Fin m)) := U.filter fun u ↦ ‖x - u‖ < R_b
  have hsum_filter :
      ∑ u ∈ U, max (0 : ℝ) (1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2) =
        ∑ u ∈ I, (1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun u ↦ ‖x - u‖ < R_b)
      (fun u ↦ max (0 : ℝ) (1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2))).symm
    have hzero : ∑ u ∈ U.filter (fun u ↦ ¬ ‖x - u‖ < R_b),
        max (0 : ℝ) (1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hge : R_b ≤ ‖x - u‖ := not_lt.mp (Finset.mem_filter.mp hu).2
      have hsq : ε ^ 2 / 2 ≤ ‖x - u‖ ^ 2 := by
        rw [← hR_sq]
        exact pow_le_pow_left₀ hR_pos.le hge 2
      have hle0 : 1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2 ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hε0)]
        linarith
      exact max_eq_left hle0
    rw [hsplit, hzero, add_zero]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlt : ‖x - u‖ < R_b := (Finset.mem_filter.mp hu).2
    have hsq : ‖x - u‖ ^ 2 < ε ^ 2 / 2 := by
      rw [← hR_sq]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    have hge0 : 0 ≤ 1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hε0)]
      linarith
    exact max_eq_right hge0
  rw [hsum_filter]
  by_cases hI : I = ∅
  · simp [hI]
  have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
  let k : ℝ := I.card
  have hk_pos : 0 < k := Nat.cast_pos.mpr hI_ne.card_pos
  have hinner_nonneg : 0 ≤ 2 * ‖∑ u ∈ I, (x - u)‖ ^ 2 := by positivity
  have hexpand : 2 * ‖∑ u ∈ I, (x - u)‖ ^ 2 =
      2 * k * (∑ u ∈ I, ‖x - u‖ ^ 2) - ∑ u ∈ I, ∑ v ∈ I, ‖u - v‖ ^ 2 := by
    have hnorm_sq : ‖∑ u ∈ I, (x - u)‖ ^ 2 =
        ∑ u ∈ I, ∑ v ∈ I, ⟪x - u, x - v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_sum]
    have hpol : ∀ u v : EuclideanSpace ℝ (Fin m),
        2 * ⟪x - u, x - v⟫_ℝ = ‖x - u‖ ^ 2 + ‖x - v‖ ^ 2 - ‖u - v‖ ^ 2 := fun u v ↦ by
      have hsub := norm_sub_sq_real (x - u) (x - v)
      have hdiff : (x - u) - (x - v) = -(u - v) := by abel
      rw [hdiff, norm_neg] at hsub
      linarith
    rw [hnorm_sq, Finset.mul_sum]
    simp_rw [Finset.mul_sum, hpol, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ _u ∈ I, ∑ v ∈ I, ‖x - v‖ ^ 2) = k * ∑ v ∈ I, ‖x - v‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : (∑ u ∈ I, ∑ _v ∈ I, ‖x - u‖ ^ 2) = k * ∑ u ∈ I, ‖x - u‖ ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    rw [hs1, hs2, ← Finset.mul_sum]
    ring
  have hsep_sum : (k ^ 2 - k) * ε ^ 2 ≤ ∑ u ∈ I, ∑ v ∈ I, ‖u - v‖ ^ 2 := by
    have hterm : ∀ u ∈ I, ∀ v ∈ I, (if u = v then 0 else ε ^ 2) ≤ ‖u - v‖ ^ 2 := by
      intro u hu v hv
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ↓reduceIte]
        have huU := (Finset.mem_filter.mp hu).1
        have hvU := (Finset.mem_filter.mp hv).1
        exact pow_le_pow_left₀ hε0.le (hU_sep u huU v hvU huv) 2
    have hsum_le : ∑ u ∈ I, ∑ v ∈ I, (if u = v then (0 : ℝ) else ε ^ 2) ≤
        ∑ u ∈ I, ∑ v ∈ I, ‖u - v‖ ^ 2 :=
      Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv
    have heval : ∑ u ∈ I, ∑ v ∈ I, (if u = v then (0 : ℝ) else ε ^ 2) = (k ^ 2 - k) * ε ^ 2 := by
      have hrow : ∀ u ∈ I, ∑ v ∈ I, (if u = v then (0 : ℝ) else ε ^ 2) = (k - 1) * ε ^ 2 := by
        intro u hu
        have hsum_u : ∑ v ∈ I, (if u = v then (0 : ℝ) else ε ^ 2) + ε ^ 2 =
            ∑ _v ∈ I, ε ^ 2 := by
          rw [← Finset.add_sum_erase I _ hu]
          have hrest : ∑ v ∈ I.erase u, (if u = v then (0 : ℝ) else ε ^ 2) =
              ∑ _v ∈ I.erase u, ε ^ 2 := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            simp [(Finset.ne_of_mem_erase hv).symm]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add, hrest,
            ← Finset.add_sum_erase I (fun _ ↦ ε ^ 2) hu, add_comm]
        have hconst : ∑ _v ∈ I, ε ^ 2 = k * ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        linarith
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
      dsimp [k]; ring
    exact heval ▸ hsum_le
  have hS_ge : (k ^ 2 - k) * ε ^ 2 ≤ 2 * k * ∑ u ∈ I, ‖x - u‖ ^ 2 := by linarith
  have hsum_eq : ∑ u ∈ I, (1 - 2 * ‖x - u‖ ^ 2 / ε ^ 2) =
      k - 2 * (∑ u ∈ I, ‖x - u‖ ^ 2) / ε ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div,
      ← Finset.mul_sum]
  rw [hsum_eq]
  have hden_pos : 0 < k * ε ^ 2 := mul_pos hk_pos (sq_pos_of_pos hε0)
  rw [← sub_nonneg]
  have hid : 1 - (k - 2 * (∑ u ∈ I, ‖x - u‖ ^ 2) / ε ^ 2) =
      (2 * k * (∑ u ∈ I, ‖x - u‖ ^ 2) - (k ^ 2 - k) * ε ^ 2) / (k * ε ^ 2) := by
    field_simp [hk_pos.ne', hε0.ne']
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hS_ge) hden_pos.le

private lemma one_sub_inv_pow_ge_quarter {m : ℕ} (hm : 12 ≤ m) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ m := by
  have hm_ge : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hbase_pos : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hm_pos]; linarith
  have hinv_eq : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  have hexp_step : 1 + 1 / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
    linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
  have hpow_m1 : (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) ≤ Real.exp 1 := by
    have h1 := pow_le_pow_left₀ (by positivity) hexp_step (m - 1)
    rw [← Real.exp_nat_mul] at h1
    have hmul : ((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) - 1)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      exact mul_one_div_cancel hm1_pos.ne'
    rwa [hmul] at h1
  have hfirst : 1 + 1 / ((m : ℝ) - 1) ≤ 12 / 11 := by
    rw [show (12 / 11 : ℝ) = 1 + 1 / 11 by norm_num]
    gcongr
    linarith
  have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hinv_pow_le : (1 - 1 / (m : ℝ))⁻¹ ^ m ≤ 4 := by
    have hm_succ : m = (m - 1) + 1 := by omega
    rw [hinv_eq]
    calc
      (1 + 1 / ((m : ℝ) - 1)) ^ m
          = (1 + 1 / ((m : ℝ) - 1)) ^ ((m - 1) + 1) := by rw [← hm_succ]
      _ = (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * (1 + 1 / ((m : ℝ) - 1)) := pow_succ _ _
      _ ≤ Real.exp 1 * (12 / 11) :=
        mul_le_mul hpow_m1 hfirst (by positivity) (Real.exp_pos 1).le
      _ ≤ 3 * (12 / 11) := mul_le_mul_of_nonneg_right hexp1_lt.le (by norm_num)
      _ ≤ 4 := by norm_num
  rw [inv_pow] at hinv_pow_le
  have hpow_pos : 0 < (1 - 1 / (m : ℝ)) ^ m := pow_pos hbase_pos m
  exact (one_div_le (by norm_num : (0 : ℝ) < 4) hpow_pos).mpr
    (by simpa [one_div] using hinv_pow_le)

private lemma integrableOn_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, IntegrableOn (f i) s μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hf_a.add (ih hf_t)

private lemma setIntegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, IntegrableOn (f i) s μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ :=
      integrableOn_finset_sum_aux t hf_t
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hsum_int, ih hf_t]

private lemma four_mul_le_pow_1385 : ∀ m : ℕ, 12 ≤ m → 4 * (m : ℝ) ≤ (1.385 : ℝ) ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_ge : (12 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep : 4 * ((k + 1 : ℕ) : ℝ) ≤ 1.385 * (4 * (k : ℝ)) := by
      push_cast; linarith
    calc
      4 * ((k + 1 : ℕ) : ℝ) ≤ 1.385 * (4 * (k : ℝ)) := hstep
      _ ≤ 1.385 * (1.385 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1.385 : ℝ) ^ (k + 1) := by rw [pow_succ']

private lemma linear_factor_1385_le {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    (1.385 : ℝ) * (Real.sqrt 2 * Real.pi / ε + 1) ≤ 2 * Real.pi / ε + 1 := by
  have hsqrt2_le : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_div_ge : 12 ≤ Real.pi / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hcoeff : 0 ≤ 2 - 1.385 * Real.sqrt 2 := by linarith
  have hcoeff_min : (0.0333 : ℝ) ≤ 2 - 1.385 * Real.sqrt 2 := by linarith
  have hprod : (0.385 : ℝ) ≤ (2 - 1.385 * Real.sqrt 2) * (Real.pi / ε) := by
    calc
      (0.385 : ℝ) ≤ 0.0333 * 12 := by norm_num
      _ ≤ (2 - 1.385 * Real.sqrt 2) * (Real.pi / ε) :=
        mul_le_mul hcoeff_min hpi_div_ge (by norm_num) hcoeff
  linarith [show (1.385 : ℝ) * (Real.sqrt 2 * Real.pi / ε + 1) =
    (1.385 * Real.sqrt 2) * (Real.pi / ε) + 1.385 by ring,
    show 2 * Real.pi / ε + 1 = 2 * (Real.pi / ε) + 1 by ring]

private lemma two_mul_card_le_of_large_dim {m : ℕ} (hm : 12 ≤ m)
    {r : Fin m → ℝ} (hr_sq : ∑ j : Fin m, r j ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1))
    {U : Finset (EuclideanSpace ℝ (Fin m))} {ε : ℝ}
    (hUQ : ∀ u ∈ U, ∀ j, u j ∈ Set.Icc 0 (2 * Real.pi * r j))
    (hU_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε ≤ ‖u - v‖)
    (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    2 * (U.card : ℝ) ≤ (2 * Real.pi / ε + 1) ^ m := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  let c : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ Real.pi * r j
  let R_b : ℝ := ε / Real.sqrt 2
  have hR_pos : 0 < R_b := div_pos hε0 (Real.sqrt_pos.mpr two_pos)
  let B_big : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball c (Real.pi + R_b)
  have hB_lt_top : volume B_big < ⊤ := MeasureTheory.measure_ball_lt_top
  let ρ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ max 0 (1 - 2 * ‖y‖ ^ 2 / ε ^ 2)
  have hρ_cont : Continuous ρ := by fun_prop
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦ le_max_left _ _
  have hρ_le_one : ∀ y, ρ y ≤ 1 := fun y ↦ max_le (by norm_num) (by
    rw [sub_le_self_iff]; positivity)
  have hρ_int_big : ∀ u ∈ U, IntegrableOn (fun x ↦ ρ (x - u)) B_big volume := by
    intro u _
    refine MeasureTheory.IntegrableOn.of_bound hB_lt_top
      (hρ_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]
    exact hρ_le_one _
  have h_ball_sub : ∀ u ∈ U, Metric.ball u R_b ⊆ B_big := by
    intro u hu x hx
    have huc : dist u c ≤ Real.pi :=
      Metric.mem_closedBall.mp (box_subset_closedBall hr_sq (hUQ u hu))
    have hxu : dist x u < R_b := Metric.mem_ball.mp hx
    exact Metric.mem_ball.mpr (by linarith [dist_triangle x u c])
  have h_trans : ∀ u : EuclideanSpace ℝ (Fin m),
      ∫ x in Metric.ball u R_b, ρ (x - u) = ∫ y in Metric.ball 0 R_b, ρ y := by
    intro u
    have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin m))) u
    have hemb := (Homeomorph.subRight u).measurableEmbedding
    have hpre : (fun x : EuclideanSpace ℝ (Fin m) ↦ x - u) ⁻¹' Metric.ball 0 R_b =
        Metric.ball u R_b := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb ρ (Metric.ball 0 R_b)
  have h_lower_u : ∀ u ∈ U, ∫ y in Metric.ball 0 R_b, ρ y ≤ ∫ x in B_big, ρ (x - u) := by
    intro u hu
    rw [← h_trans u]
    exact MeasureTheory.setIntegral_mono_set (hρ_int_big u hu)
      (Filter.Eventually.of_forall fun x ↦ hρ_nn (x - u))
      (Filter.Eventually.of_forall fun _ hx ↦ h_ball_sub u hu hx)
  have h_sum_int :
      (U.card : ℝ) * ∫ y in Metric.ball 0 R_b, ρ y ≤ (volume B_big).toReal := by
    calc
      (U.card : ℝ) * ∫ y in Metric.ball 0 R_b, ρ y
          = ∑ _u ∈ U, ∫ y in Metric.ball 0 R_b, ρ y := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U, ∫ x in B_big, ρ (x - u) :=
        Finset.sum_le_sum fun u hu ↦ h_lower_u u hu
      _ = ∫ x in B_big, ∑ u ∈ U, ρ (x - u) :=
        (setIntegral_finset_sum_aux U fun u hu ↦ hρ_int_big u hu).symm
      _ ≤ ∫ _x in B_big, (1 : ℝ) := by
        refine MeasureTheory.setIntegral_mono_on
          (integrableOn_finset_sum_aux U fun u hu ↦ hρ_int_big u hu)
          (integrableOn_const (hs := hB_lt_top.ne)) measurableSet_ball fun x _ ↦ ?_
        exact blichfeldt_density_sum_le hε0 hU_sep x
      _ = (volume B_big).toReal := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  let r_small : ℝ := R_b * Real.sqrt (1 - 1 / (m : ℝ))
  have hm_ge : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m_pos : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hm_pos]; linarith
  have hr_small_lt : r_small < R_b := by
    have hsqrt_lt : Real.sqrt (1 - 1 / (m : ℝ)) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith [div_pos one_pos hm_pos]
    exact mul_lt_of_lt_one_right hR_pos hsqrt_lt
  have hr_small_nn : 0 ≤ r_small := mul_nonneg hR_pos.le (Real.sqrt_nonneg _)
  have hρ_int_Rb : IntegrableOn ρ (Metric.ball 0 R_b) volume :=
    MeasureTheory.IntegrableOn.of_bound MeasureTheory.measure_ball_lt_top
      hρ_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]; exact hρ_le_one _)
  have hρ_int_small : IntegrableOn ρ (Metric.ball 0 r_small) volume :=
    hρ_int_Rb.mono_set (Metric.ball_subset_ball hr_small_lt.le)
  have h_ball_lower :
      (1 / (m : ℝ)) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small)).toReal ≤
        ∫ y in Metric.ball 0 R_b, ρ y := by
    have h1 : (1 / (m : ℝ)) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small)).toReal =
        ∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small, (1 / (m : ℝ)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have h2 : ∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small, (1 / (m : ℝ)) ≤
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small, ρ y := by
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
        hρ_int_small measurableSet_ball fun y hy ↦ ?_
      have hy_norm : ‖y‖ < r_small := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_sq : ‖y‖ ^ 2 ≤ r_small ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) hy_norm.le 2)
      have hr_sq_eq : r_small ^ 2 = (ε ^ 2 / 2) * (1 - 1 / (m : ℝ)) := by
        dsimp [r_small, R_b]
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1m_pos.le]
      have hterm : 2 * ‖y‖ ^ 2 / ε ^ 2 ≤ 1 - 1 / (m : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hε0)]
        nlinarith [hr_sq_eq]
      exact le_max_of_le_right (by linarith)
    have h3 : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small, ρ y ≤
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R_b, ρ y :=
      MeasureTheory.setIntegral_mono_set hρ_int_Rb (Filter.Eventually.of_forall hρ_nn)
        (Filter.Eventually.of_forall fun _ hy ↦ Metric.ball_subset_ball hr_small_lt.le hy)
    exact h1 ▸ h2.trans h3
  let C_m : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal
  have hC_pos : 0 < C_m := volume_unitBall_euclidean_pos m
  have hvol_small :
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small)).toReal =
        r_small ^ m * C_m := by
    rw [Measure.addHaar_ball volume 0 hr_small_nn, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_small_nn m)]
  have hvol_big : (volume B_big).toReal = (Real.pi + R_b) ^ m * C_m := by
    rw [Measure.addHaar_ball volume c (by positivity), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) m)]
  have h_combined : (U.card : ℝ) * (1 / (m : ℝ)) * r_small ^ m * C_m ≤
    (Real.pi + R_b) ^ m * C_m := by
    calc
      (U.card : ℝ) * (1 / (m : ℝ)) * r_small ^ m * C_m
          = (U.card : ℝ) * ((1 / (m : ℝ)) *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_small)).toReal) := by
        rw [hvol_small]; ring
      _ ≤ (U.card : ℝ) * ∫ y in Metric.ball 0 R_b, ρ y :=
        mul_le_mul_of_nonneg_left h_ball_lower (Nat.cast_nonneg _)
      _ ≤ (volume B_big).toReal := h_sum_int
      _ = (Real.pi + R_b) ^ m * C_m := hvol_big
  have h_cancel : (U.card : ℝ) * (1 / (m : ℝ)) * r_small ^ m ≤ (Real.pi + R_b) ^ m :=
    le_of_mul_le_mul_right h_combined hC_pos
  have h_sqrt_pow : (1 / 2 : ℝ) ≤ (Real.sqrt (1 - 1 / (m : ℝ))) ^ m := by
    have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ ((Real.sqrt (1 - 1 / (m : ℝ))) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt h1m_pos.le]
      exact (by norm_num : (1 / 2 : ℝ) ^ 2 = 1 / 4) ▸ one_sub_inv_pow_ge_quarter hm
    nlinarith [pow_nonneg (Real.sqrt_nonneg (1 - 1 / (m : ℝ))) m]
  have h_card_Rb : (U.card : ℝ) * (1 / (2 * (m : ℝ))) * R_b ^ m ≤ (Real.pi + R_b) ^ m := by
    calc
      (U.card : ℝ) * (1 / (2 * (m : ℝ))) * R_b ^ m
          = (U.card : ℝ) * (1 / (m : ℝ)) * (R_b ^ m * (1 / 2 : ℝ)) := by ring
      _ ≤ (U.card : ℝ) * (1 / (m : ℝ)) * (R_b ^ m * (Real.sqrt (1 - 1 / (m : ℝ))) ^ m) := by
        gcongr
      _ = (U.card : ℝ) * (1 / (m : ℝ)) * r_small ^ m := by
        rw [← mul_pow]
      _ ≤ (Real.pi + R_b) ^ m := h_cancel
  have h_two_card :
      2 * (U.card : ℝ) ≤ 4 * (m : ℝ) * (Real.sqrt 2 * Real.pi / ε + 1) ^ m := by
    have hR_pow_pos : 0 < R_b ^ m := pow_pos hR_pos m
    have hratio : (Real.pi + R_b) / R_b = Real.sqrt 2 * Real.pi / ε + 1 := by
      dsimp [R_b]
      field_simp [hε0.ne', (Real.sqrt_pos.mpr two_pos).ne']
    have h1 : 2 * (U.card : ℝ) * R_b ^ m ≤ 4 * (m : ℝ) * (Real.pi + R_b) ^ m := by
      calc
        2 * (U.card : ℝ) * R_b ^ m
            = (4 * (m : ℝ)) * ((U.card : ℝ) * (1 / (2 * (m : ℝ))) * R_b ^ m) := by
          field_simp [hm_pos.ne']; ring
        _ ≤ (4 * (m : ℝ)) * (Real.pi + R_b) ^ m :=
          mul_le_mul_of_nonneg_left h_card_Rb (by positivity)
    rw [← le_div_iff₀ hR_pow_pos] at h1
    rwa [mul_div_assoc, ← div_pow, hratio] at h1
  have h_final_pow :
      (1.385 : ℝ) ^ m * (Real.sqrt 2 * Real.pi / ε + 1) ^ m ≤ (2 * Real.pi / ε + 1) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (linear_factor_1385_le hε0 hε_lt) m
  calc
    2 * (U.card : ℝ) ≤ 4 * (m : ℝ) * (Real.sqrt 2 * Real.pi / ε + 1) ^ m := h_two_card
    _ ≤ (1.385 : ℝ) ^ m * (Real.sqrt 2 * Real.pi / ε + 1) ^ m :=
      mul_le_mul_of_nonneg_right (four_mul_le_pow_1385 m hm) (by positivity)
    _ ≤ (2 * Real.pi / ε + 1) ^ m := h_final_pow

end LargeDimensions

/-! ### 4. Main Half-Packing Theorems on `eigenStateTorus` and `stateTorus` -/

section MainTheorems

/-- Half-packing bound on `eigenStateTorus ψ₀` (,
`PRL_main.tex:311-316`): for `3 ≤ d`, any pure state `ψ₀ : PureState d`, and `0 < ε < 1 / 4`,
`2 * packingNumber (eigenStateTorus ψ₀) ε ≤ (2 * π / ε + 1) ^ (d - 1)`. -/
theorem two_mul_packingNumber_eigenStateTorus_le
    {d : ℕ} (hd : 3 ≤ d) (ψ₀ : PureState d) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    2 * (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ (2 * Real.pi / ε + 1) ^ (d - 1) := by
  obtain ⟨m, hm_eq⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  subst hm_eq
  have hm2 : 2 ≤ m := by omega
  rw [show m + 1 - 1 = m by omega]
  rcases exists_isPackingOf_card_eq_packingNumber
      (bddAbove_packingCardSet_eigenStateTorus ψ₀ hε0) with ⟨A, hA, hcard⟩
  rw [← hcard]
  rcases lift_packing_eigenStateTorus ψ₀ hε0 A hA with
    ⟨r, U, hr0, hr_sq, hUQ, hUcard, hU_sep⟩
  rw [← hUcard]
  by_cases hm_small : m ≤ 11
  · exact two_mul_card_le_of_small_dim hm2 hm_small hr0 hr_sq hUQ hU_sep hε0 hε_lt
  · exact two_mul_card_le_of_large_dim (by omega) hr_sq hUQ hU_sep hε0 hε_lt

/-- Half-packing bound on `stateTorus H hH ψ₀` (,
`PRL_main.tex:311-316`): for `3 ≤ d`, any Hermitian Hamiltonian `H`, initial pure state
`ψ₀ : PureState d`, and `0 < ε < 1 / 4`,
`2 * packingNumber (stateTorus H hH ψ₀) ε ≤ (2 * π / ε + 1) ^ (d - 1)`. -/
theorem two_mul_packingNumber_stateTorus_le
    {d : ℕ} (hd : 3 ≤ d) (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    2 * (packingNumber (stateTorus H hH ψ₀) ε : ℝ) ≤ (2 * Real.pi / ε + 1) ^ (d - 1) := by
  rw [packingNumber_stateTorus_eq]
  exact two_mul_packingNumber_eigenStateTorus_le hd _ hε0 hε_lt

end MainTheorems

end Papers.arxiv_2601_10409
