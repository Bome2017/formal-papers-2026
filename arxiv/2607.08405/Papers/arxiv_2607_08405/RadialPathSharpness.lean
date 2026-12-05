module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.RadialPathCapacity

/-!
# Sharpness of the Radial Path Lyapunov Scales

Sharpness of the supercritical ($p > D$), critical ($p = D$), and subcritical ($1 < p < D$,
$s > D / p$) Lyapunov-type inequalities on the weighted radial path graph of effective dimension
$D > 1$ via localized variational eigensolutions on metric balls $B(0, R)$ (`arXiv:2607.08405`),
proved under standard Lean axioms.

## Main declarations

- **Sharpness of the three radial Lyapunov scales**: `prop_radial_path_sharp_supercrit`,
  `prop_radial_path_sharp_crit`, `prop_radial_path_sharp_subcrit`, `prop_radial_path_sharp`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 3.3 and Section 5.3:
  `prop_radial_path_sharp_supercrit`, `prop_radial_path_sharp_crit`,
  `prop_radial_path_sharp_subcrit`, `prop_radial_path_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Sharpness of the Three Radial Lyapunov Scales -/

section Sharpness

private lemma natRayGraph_ball_zero_natCast (R : ℕ) :
    graphBall SimpleGraph.natRayGraph 0 (R : ℝ) = Finset.range (R + 1) := by
  rw [natRayGraph_ball_zero_eq (R : ℝ) (Nat.cast_nonneg R), Nat.floor_natCast]

private lemma radial_measureSet_ball_le {D : ℝ} (hD : 1 < D) {R : ℕ} (hR : 1 ≤ R) :
    measureSet (radialMeasure D) (Finset.range (R + 1)) ≤ 2 ^ D * (R : ℝ) ^ D := by
  have hD1 : 0 ≤ D - 1 := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hR_real : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsum : measureSet (radialMeasure D) (Finset.range (R + 1)) ≤ ((R : ℝ) + 1) ^ D := by
    rw [measureSet_def]
    calc ∑ n ∈ Finset.range (R + 1), radialMeasure D n
        ≤ ∑ _n ∈ Finset.range (R + 1), ((R : ℝ) + 1) ^ (D - 1) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnR : n ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [radialMeasure_apply]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hnR 1) hD1
      _ = ((R : ℝ) + 1) ^ D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rw [mul_comm, ← Real.rpow_add_one (by positivity : (R : ℝ) + 1 ≠ 0), sub_add_cancel]
  have hpow : ((R : ℝ) + 1) ^ D ≤ (2 * (R : ℝ)) ^ D :=
    Real.rpow_le_rpow (by positivity) (by linarith) hD0
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow
  exact hsum.trans hpow

private lemma radial_localizedEigenvalue_ball_le {D p : ℝ} (hD : 1 < D) (hp : 1 < p)
    {R : ℕ} (hR : 4 ≤ R) :
    localizedEigenvalue (radialWeight D) (radialMeasure D) p
        (Finset.range (R + 1)) (Finset.range (R + 1)) ≤
      (2 ^ D * 2 ^ p * 4 ^ D) * (R : ℝ) ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let Ω : Finset ℕ := Finset.range (R + 1)
  let η : ℕ → ℝ := fun n ↦ max (1 - (n : ℝ) / ((R : ℝ) + 1)) 0
  have hη_mem : η ∈ dirichletSpace ℕ Ω := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    dsimp only [η]
    apply max_eq_right
    have hn_ge : (R : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hR1 : (0 : ℝ) < R + 1 := by positivity
    rw [sub_nonpos, one_le_div hR1]
    exact hn_ge
  have hη_step : ∀ n ∈ Finset.range (R + 1),
      |η (n + 1) - η n| = ((R : ℝ) + 1)⁻¹ := fun n hn ↦ by
    have hnR : n ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hR1 : (0 : ℝ) < R + 1 := by positivity
    have h0 : 0 ≤ 1 - ((n : ℝ) + 1) / ((R : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hR1]
      exact_mod_cast Nat.add_le_add_right hnR 1
    have h1 : 0 ≤ 1 - (n : ℝ) / ((R : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hR1]
      exact_mod_cast hnR.trans (Nat.le_succ R)
    dsimp only [η]
    push_cast
    rw [max_eq_left h0, max_eq_left h1]
    have hdiff : (1 - ((n : ℝ) + 1) / ((R : ℝ) + 1)) - (1 - (n : ℝ) / ((R : ℝ) + 1)) =
        -((R : ℝ) + 1)⁻¹ := by
      field_simp [hR1.ne']; ring
    rw [hdiff, abs_neg, abs_of_pos (inv_pos.mpr hR1)]
  have hE_le : pEnergy (radialWeight D) p η ≤ 2 ^ D * (R : ℝ) ^ (D - p) := by
    rw [pEnergy_natRayGraph_eq hp0 hη_mem, radialOuterRadius_range R]
    have hsum_eq : ∑ n ∈ Finset.range (R + 1),
        radialWeight D n (n + 1) * |η (n + 1) - η n| ^ p =
        ((R : ℝ) + 1) ^ (-p) * measureSet (radialMeasure D) (Finset.range (R + 1)) := by
      rw [measureSet_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [radialWeight_step, hη_step n hn, radialMeasure_apply, Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), mul_comm]
    rw [hsum_eq]
    have hR_pos : (0 : ℝ) < R := by positivity
    have hpow_neg : ((R : ℝ) + 1) ^ (-p) ≤ (R : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hR_pos (by linarith) (neg_nonpos.mpr hp0.le)
    have hm := radial_measureSet_ball_le hD (by omega : 1 ≤ R)
    calc ((R : ℝ) + 1) ^ (-p) * measureSet (radialMeasure D) (Finset.range (R + 1))
        ≤ (R : ℝ) ^ (-p) * (2 ^ D * (R : ℝ) ^ D) :=
          mul_le_mul hpow_neg hm (measureSet_nonneg fun n _ ↦ (radialMeasure_pos D n).le)
            (Real.rpow_nonneg hR_pos.le _)
      _ = 2 ^ D * ((R : ℝ) ^ D * (R : ℝ) ^ (-p)) := by ring
      _ = 2 ^ D * (R : ℝ) ^ (D - p) := by rw [← Real.rpow_add hR_pos, sub_eq_add_neg]
  have hden_ge : (2 ^ p * 4 ^ D)⁻¹ * (R : ℝ) ^ D ≤ (lpNorm (radialMeasure D) Ω p η) ^ p := by
    rw [lpNorm_rpow hp0 (fun n _ ↦ (radialMeasure_pos D n).le) η]
    let I : Finset ℕ := Finset.Ico (R / 4) (R / 2 + 1)
    have hI_sub : I ⊆ Ω := fun n hn ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Ico.mp hn).2; omega)
    have hI_card_real : (R : ℝ) / 4 ≤ (I.card : ℝ) := by
      have hnat : R ≤ 4 * (R / 2 + 1 - R / 4) := by omega
      rw [Nat.card_Ico]
      have hreal : (R : ℝ) ≤ 4 * ((R / 2 + 1 - R / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hterm_ge : ∀ n ∈ I, (2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1) ≤
        radialMeasure D n * |η n| ^ p := fun n hn ↦ by
      have hn_lo : R / 4 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_hi : n ≤ R / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hη_ge : (1 / 2 : ℝ) ≤ η n := by
        dsimp only [η]
        refine le_trans ?_ (le_max_left _ _)
        have h2n : (2 : ℝ) * n ≤ R := by exact_mod_cast (by omega : 2 * n ≤ R)
        have hR1 : (0 : ℝ) < R + 1 := by positivity
        rw [le_sub_comm, div_le_iff₀ hR1]
        linarith
      have hη_pow : (2 : ℝ) ^ (-p) ≤ |η n| ^ p := by
        have hpow := Real.rpow_le_rpow (by norm_num) (hη_ge.trans (le_abs_self _)) hp0.le
        rwa [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at hpow
      have hμ_ge : ((R : ℝ) / 4) ^ (D - 1) ≤ radialMeasure D n := by
        rw [radialMeasure_apply]
        have hn_ge : (R : ℝ) / 4 ≤ (n : ℝ) + 1 := by
          linarith [show (R : ℝ) ≤ 4 * ((n : ℝ) + 1) by exact_mod_cast (by omega : R ≤ 4 * (n + 1))]
        exact Real.rpow_le_rpow (by positivity) hn_ge (by linarith)
      rw [mul_comm ((2 : ℝ) ^ (-p))]
      exact mul_le_mul hμ_ge hη_pow (Real.rpow_nonneg (by norm_num) _) (radialMeasure_pos D n).le
    have hsum_I : (2 ^ p * 4 ^ D)⁻¹ * (R : ℝ) ^ D ≤ ∑ n ∈ I, radialMeasure D n * |η n| ^ p := by
      have hconst : (I.card : ℝ) * ((2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1)) ≤
          ∑ n ∈ I, radialMeasure D n * |η n| ^ p := by
        calc (I.card : ℝ) * ((2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1))
            = ∑ _n ∈ I, (2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ I, radialMeasure D n * |η n| ^ p := Finset.sum_le_sum hterm_ge
      have hR4_pos : (0 : ℝ) < (R : ℝ) / 4 := by positivity
      have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hR4_pos.le _)
      have hmul_le : ((R : ℝ) / 4) * ((2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1)) ≤
          (I.card : ℝ) * ((2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1)) :=
        mul_le_mul_of_nonneg_right hI_card_real hcoeff_nn
      have hid : ((R : ℝ) / 4) * ((2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1)) =
          (2 ^ p * 4 ^ D)⁻¹ * (R : ℝ) ^ D := by
        calc ((R : ℝ) / 4) * ((2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ (D - 1))
            = (2 : ℝ) ^ (-p) * (((R : ℝ) / 4) ^ (D - 1) * ((R : ℝ) / 4)) := by ring
          _ = (2 : ℝ) ^ (-p) * ((R : ℝ) / 4) ^ D := by
              rw [← Real.rpow_add_one hR4_pos.ne', sub_add_cancel]
          _ = (2 : ℝ) ^ (-p) * ((R : ℝ) ^ D / (4 : ℝ) ^ D) := by
              rw [Real.div_rpow (by positivity) (by positivity)]
          _ = (2 ^ p * 4 ^ D)⁻¹ * (R : ℝ) ^ D := by
              rw [Real.rpow_neg (by norm_num), mul_inv]; ring
      exact hid ▸ hmul_le.trans hconst
    exact hsum_I.trans (Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun n _ _ ↦
      mul_nonneg (radialMeasure_pos D n).le (Real.rpow_nonneg (abs_nonneg _) _))
  have hden_pos : 0 < (lpNorm (radialMeasure D) Ω p η) ^ p :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hnorm_pos : 0 < lpNorm (radialMeasure D) Ω p η :=
    lt_of_le_of_ne (lpNorm_nonneg (fun n _ ↦ (radialMeasure_pos D n).le) p η) fun h0 ↦ by
      rw [← h0, Real.zero_rpow hp0.ne'] at hden_pos; exact lt_irrefl 0 hden_pos
  refine (localizedEigenvalue_le_div (isEdgeWeight_radialWeight D).nonneg hη_mem hnorm_pos).trans ?_
  rw [div_le_iff₀ hden_pos]
  have hR_pos : (0 : ℝ) < R := by positivity
  calc pEnergy (radialWeight D) p η
      ≤ 2 ^ D * (R : ℝ) ^ (D - p) := hE_le
    _ = (2 ^ D * 2 ^ p * 4 ^ D) * (R : ℝ) ^ (-p) * ((2 ^ p * 4 ^ D)⁻¹ * (R : ℝ) ^ D) := by
        have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
        have h4D : (4 : ℝ) ^ D ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) D).ne'
        rw [show (R : ℝ) ^ (D - p) = (R : ℝ) ^ (-p) * (R : ℝ) ^ D by
          rw [← Real.rpow_add hR_pos, neg_add_eq_sub]]
        field_simp [h2p, h4D]
    _ ≤ (2 ^ D * 2 ^ p * 4 ^ D) * (R : ℝ) ^ (-p) * (lpNorm (radialMeasure D) Ω p η) ^ p :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma exists_nat_threshold_rpow_lt {C C_star E β : ℝ} (hC : 0 < C) (hCs : 0 < C_star)
    (hE : β < E) :
    ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      C * (R : ℝ) ^ (-E) < C_star * (R : ℝ) ^ (-β) := by
  have hgap : 0 < E - β := sub_pos.mpr hE
  let K : ℝ := (C / C_star) ^ (1 / (E - β))
  refine ⟨max 4 (K + 1), by linarith [le_max_left (4 : ℝ) (K + 1)], fun R hR ↦ ?_⟩
  have hR_pos : 0 < (R : ℝ) := by linarith [(le_max_left 4 (K + 1)).trans hR]
  have hK_lt : K < (R : ℝ) := lt_of_lt_of_le (by linarith [le_max_right (4 : ℝ) (K + 1)]) hR
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hC hCs).le _) hK_lt hgap
  rw [← Real.rpow_mul (div_pos hC hCs).le, one_div_mul_cancel hgap.ne', Real.rpow_one,
    div_lt_iff₀ hCs] at hpow
  calc C * (R : ℝ) ^ (-E)
      < (R : ℝ) ^ (E - β) * C_star * (R : ℝ) ^ (-E) :=
        mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hR_pos (-E))
    _ = C_star * ((R : ℝ) ^ (E - β) * (R : ℝ) ^ (-E)) := by ring
    _ = C_star * (R : ℝ) ^ (-β) := by
        rw [← Real.rpow_add hR_pos, show (E - β) + -E = -β by ring]

private lemma radial_ball_eigensolution {D p : ℝ} (hp : 1 < p) (R : ℕ) :
    let Ω := Finset.range (R + 1)
    let lamR := localizedEigenvalue (radialWeight D) (radialMeasure D) p Ω Ω
    let wR : ℕ → ℝ := fun n ↦ if n ∈ Ω then lamR else 0
    ∃ u : ℕ → ℝ,
      (∀ n, 0 ≤ wR n) ∧
      IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p Ω wR u ∧
      u ≠ 0 := by
  intro Ω lamR wR
  have hΩ : Ω.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos R)⟩
  obtain ⟨u, hu, hu_ne, _, _, hu_pde⟩ := localizedEigenvalue_attained
    SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D) hp
    hΩ Finset.Subset.rfl
  have hlam_nn : 0 ≤ lamR := localizedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg
    (radialMeasure D) p Ω Ω
  refine ⟨u, fun n ↦ ?_, (isDirichletSol_iff _ _ _ _ _ _ _).mpr ⟨hu, fun n hn ↦ ?_⟩, hu_ne⟩
  · dsimp only [wR]; split_ifs <;> [exact hlam_nn; exact le_rfl]
  · have hpde := hu_pde n hn
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hn), Pi.one_apply, mul_one] at hpde
    simpa only [wR, hn, ↓reduceIte] using hpde

private lemma radial_lpNorm_const_ball {D s lamR : ℝ} (hlam : 0 ≤ lamR) (hs : 0 < s) (R : ℕ) :
    lpNorm (radialMeasure D) (Finset.range (R + 1)) s
      (fun n ↦ if n ∈ Finset.range (R + 1) then lamR else 0) =
      lamR * (measureSet (radialMeasure D) (Finset.range (R + 1))) ^ (1 / s) := by
  rw [lpNorm_def, measureSet_def]
  have hsum : ∑ n ∈ Finset.range (R + 1),
      radialMeasure D n * |if n ∈ Finset.range (R + 1) then lamR else 0| ^ s =
      lamR ^ s * ∑ n ∈ Finset.range (R + 1), radialMeasure D n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [hn, ↓reduceIte, abs_of_nonneg hlam]; ring
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (R + 1), radialMeasure D n :=
    Finset.sum_nonneg fun n _ ↦ (radialMeasure_pos D n).le
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hlam s) hsum_nn, ← Real.rpow_mul hlam,
    mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Sharpness in the supercritical regime (`p > D > 1`): for every `β < p - D` and `C_* > 0`,
for all sufficiently large `R : ℕ`, there exist a nonnegative potential `w_R` and a nontrivial
Dirichlet solution `u_R` on `B(0, R)` with `‖w_R‖_{ℓ^1(B(0, R), μ)} < C_* R ^ (-β)`. -/
theorem prop_radial_path_sharp_supercrit {D : ℝ} (hD : 1 < D) {p β C_star : ℝ} (hp : D < p)
    (hβ : β < p - D) (hCs : 0 < C_star) :
    ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R u_R : ℕ → ℝ,
        (∀ n, 0 ≤ w_R n) ∧
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p
          (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R u_R ∧
        u_R ≠ 0 ∧
        lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) 1 w_R <
          C_star * (R : ℝ) ^ (-β) := by
  have hp1 : 1 < p := hD.trans hp
  let C : ℝ := (2 ^ D * 2 ^ p * 4 ^ D) * 2 ^ D
  have hC_pos : 0 < C := by positivity
  obtain ⟨R₀, hR₀_gt, hR₀⟩ := exists_nat_threshold_rpow_lt hC_pos hCs hβ
  refine ⟨max R₀ 4, lt_of_lt_of_le hR₀_gt (le_max_left _ _), fun R hR ↦ ?_⟩
  rw [natRayGraph_ball_zero_natCast R]
  have hR_ge_R₀ : R₀ ≤ (R : ℝ) := (le_max_left _ _).trans hR
  have hR4 : 4 ≤ R := by exact_mod_cast ((le_max_right R₀ 4).trans hR)
  let Ω : Finset ℕ := Finset.range (R + 1)
  let lamR := localizedEigenvalue (radialWeight D) (radialMeasure D) p Ω Ω
  let wR : ℕ → ℝ := fun n ↦ if n ∈ Ω then lamR else 0
  obtain ⟨uR, hw_nn, hsol, hu_ne⟩ := radial_ball_eigensolution hp1 R
  refine ⟨wR, uR, hw_nn, hsol, hu_ne, ?_⟩
  have hlam_nn : 0 ≤ lamR := localizedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg
    (radialMeasure D) p Ω Ω
  have hlam_le := radial_localizedEigenvalue_ball_le hD hp1 hR4
  have hμ_le := radial_measureSet_ball_le hD (by omega : 1 ≤ R)
  have hR_pos : (0 : ℝ) < R := by positivity
  have hnorm : lpNorm (radialMeasure D) Ω 1 wR ≤ C * (R : ℝ) ^ (-(p - D)) := by
    rw [radial_lpNorm_const_ball hlam_nn one_pos R, div_one, Real.rpow_one]
    calc lamR * measureSet (radialMeasure D) Ω
        ≤ ((2 ^ D * 2 ^ p * 4 ^ D) * (R : ℝ) ^ (-p)) * (2 ^ D * (R : ℝ) ^ D) :=
          mul_le_mul hlam_le hμ_le (measureSet_nonneg fun n _ ↦ (radialMeasure_pos D n).le)
            (by positivity)
      _ = C * ((R : ℝ) ^ (-p) * (R : ℝ) ^ D) := by dsimp only [C]; ring
      _ = C * (R : ℝ) ^ (-(p - D)) := by
          rw [← Real.rpow_add hR_pos, show -p + D = -(p - D) by ring]
  exact hnorm.trans_lt (hR₀ R hR_ge_R₀)

/-- Sharpness in the critical regime (`p = D > 1`): for every `β < D - 1` and `C_* > 0`, for all
sufficiently large `R : ℕ`, there exist a nonnegative potential `w_R` and a nontrivial Dirichlet
solution `u_R` on `B(0, R)` with `‖w_R‖_{ℓ^1(B(0, R), μ)} < C_* (log R) ^ (-β)`. -/
theorem prop_radial_path_sharp_crit {D : ℝ} (hD : 1 < D) {β C_star : ℝ} (hβ : β < D - 1)
    (hCs : 0 < C_star) :
    ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R u_R : ℕ → ℝ,
        (∀ n, 0 ≤ w_R n) ∧
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) D
          (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R u_R ∧
        u_R ≠ 0 ∧
        lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) 1 w_R <
          C_star * (Real.log (R : ℝ)) ^ (-β) := by
  let C_H : ℝ := 1 / Real.log 2 + 2
  have hC_H_pos : 0 < C_H := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hgap : 0 < (D - 1) - β := sub_pos.mpr hβ
  let L₀ : ℝ := (C_H / C_star) ^ (1 / ((D - 1) - β))
  refine ⟨max 3 (Real.exp (L₀ + 1)), by linarith [le_max_left (3 : ℝ) (Real.exp (L₀ + 1))],
    fun R hR ↦ ?_⟩
  rw [natRayGraph_ball_zero_natCast R]
  have hR2_real : 2 ≤ (R : ℝ) := by linarith [le_max_left (3 : ℝ) (Real.exp (L₀ + 1))]
  have hR2 : 2 ≤ R := by exact_mod_cast hR2_real
  have hR_pos : (0 : ℝ) < R := by positivity
  have hL_lt : L₀ < Real.log (R : ℝ) := by
    have hlog_ge := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hR)
    rw [Real.log_exp] at hlog_ge
    linarith
  have hlog_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith)
  let Ω : Finset ℕ := Finset.range (R + 1)
  let A : Finset ℕ := {0}
  have hAΩ : A ⊆ Ω := Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.succ_pos R))
  let lamR := localizedEigenvalue (radialWeight D) (radialMeasure D) D Ω A
  let wR : ℕ → ℝ := fun n ↦ if n = 0 then lamR else 0
  obtain ⟨uR, huR, huR_ne, _, _, huR_pde⟩ := localizedEigenvalue_attained
    SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D) hD
    ⟨0, Finset.mem_singleton_self 0⟩ hAΩ
  have hlam_nn : 0 ≤ lamR := localizedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg
    (radialMeasure D) D Ω A
  have hw_nn : ∀ n, 0 ≤ wR n := fun n ↦ by
    dsimp only [wR]; split_ifs <;> [exact hlam_nn; exact le_rfl]
  have hsol : IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) D
      Ω wR uR :=
    (isDirichletSol_iff _ _ _ _ _ _ _).mpr ⟨huR, fun n hn ↦ by
      have hpde := huR_pde n hn
      by_cases hn0 : n = 0
      · subst hn0
        have h0A : (0 : ℕ) ∈ (A : Set ℕ) := by simp [A]
        rw [Set.indicator_of_mem h0A, Pi.one_apply, mul_one] at hpde
        simpa only [wR, ↓reduceIte] using hpde
      · have hnA : n ∉ (A : Set ℕ) := by simp [A, hn0]
        rw [Set.indicator_of_notMem hnA, mul_zero, zero_mul] at hpde
        simpa only [wR, hn0, ↓reduceIte, zero_mul] using hpde⟩
  let ζ : ℕ → ℝ := fun n ↦ max (1 - Real.log ((n : ℝ) + 1) / Real.log ((R : ℝ) + 2)) 0
  have hlogR2_pos : 0 < Real.log ((R : ℝ) + 2) := Real.log_pos (by linarith)
  have hζ_mem : ζ ∈ dirichletSpace ℕ Ω := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    dsimp only [ζ]
    apply max_eq_right
    have hn_ge : (R : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [sub_nonpos, one_le_div hlogR2_pos]
    exact Real.log_le_log (by positivity) (by linarith)
  have hζ_norm : lpNorm (radialMeasure D) A D ζ = 1 := by
    rw [lpNorm_def, Finset.sum_singleton]
    have hζ0 : ζ 0 = 1 := by simp [ζ]
    rw [radialMeasure_apply, Nat.cast_zero, zero_add, Real.one_rpow, one_mul, hζ0, abs_one,
      Real.one_rpow, Real.one_rpow]
  have hζ_step : ∀ n : ℕ,
      |ζ (n + 1) - ζ n| ≤ (n + 1 : ℝ)⁻¹ / Real.log (R : ℝ) := fun n ↦ by
    let t₁ : ℝ := 1 - Real.log ((n : ℝ) + 1) / Real.log ((R : ℝ) + 2)
    let t₂ : ℝ := 1 - Real.log (((n + 1 : ℕ) : ℝ) + 1) / Real.log ((R : ℝ) + 2)
    have ht_le : t₂ ≤ t₁ := by
      dsimp only [t₁, t₂]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by push_cast; linarith)) hlogR2_pos.le) 1
    have hmax_sub : |max t₂ 0 - max t₁ 0| ≤ t₁ - t₂ := by
      rcases le_total 0 t₂ with h2 | h2 <;> rcases le_total 0 t₁ with h1 | h1
      · rw [max_eq_left h2, max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr ht_le), neg_sub]
      · have h20 : t₂ = 0 := le_antisymm (ht_le.trans h1) h2
        have h10 : t₁ = 0 := le_antisymm h1 (h2.trans ht_le)
        rw [h20, h10, max_self, sub_self, abs_zero]
      · rw [max_eq_right h2, max_eq_left h1, zero_sub, abs_neg, abs_of_nonneg h1]; linarith
      · rw [max_eq_right h2, max_eq_right h1, sub_self, abs_zero]; linarith
    have hdiff : t₁ - t₂ =
        (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) / Real.log ((R : ℝ) + 2) := by
      dsimp only [t₁, t₂]; push_cast; ring_nf
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_step : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ (n + 1 : ℝ)⁻¹ := by
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ) + 2) / ((n : ℝ) + 1))
      rw [Real.log_div (by positivity) hn1_pos.ne'] at hlog
      have hrhs : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = (n + 1 : ℝ)⁻¹ := by
        field_simp [hn1_pos.ne']; ring
      rwa [hrhs] at hlog
    calc |ζ (n + 1) - ζ n| = |max t₂ 0 - max t₁ 0| := rfl
      _ ≤ t₁ - t₂ := hmax_sub
      _ = (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) / Real.log ((R : ℝ) + 2) := hdiff
      _ ≤ (n + 1 : ℝ)⁻¹ / Real.log ((R : ℝ) + 2) :=
          div_le_div_of_nonneg_right hlog_step hlogR2_pos.le
      _ ≤ (n + 1 : ℝ)⁻¹ / Real.log (R : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos (Real.log_le_log hR_pos (by linarith))
  have hD_pos : 0 < D := zero_lt_one.trans hD
  have hlam_le : lamR ≤ C_H * (Real.log (R : ℝ)) ^ (1 - D) := by
    have hloc := localizedEigenvalue_le_div (isEdgeWeight_radialWeight D).nonneg hζ_mem
      (by rw [hζ_norm]; exact one_pos)
    rw [hζ_norm, Real.one_rpow, div_one] at hloc
    refine hloc.trans ?_
    rw [pEnergy_natRayGraph_eq hD_pos hζ_mem, radialOuterRadius_range R]
    calc ∑ n ∈ Finset.range (R + 1), radialWeight D n (n + 1) * |ζ (n + 1) - ζ n| ^ D
        ≤ ∑ n ∈ Finset.range (R + 1),
            (n + 1 : ℝ) ^ (D - 1) * ((n + 1 : ℝ)⁻¹ / Real.log (R : ℝ)) ^ D := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [radialWeight_step]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (hζ_step n) hD_pos.le) (by positivity)
      _ = (Real.log (R : ℝ)) ^ (-D) * ∑ n ∈ Finset.range (R + 1), (n + 1 : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [Real.div_rpow (by positivity) hlog_pos.le,
            Real.inv_rpow hn1.le, div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le, ← mul_assoc,
            show ((n : ℝ) + 1) ^ (D - 1) * (((n : ℝ) + 1) ^ D)⁻¹ = (n + 1 : ℝ)⁻¹ by
              rw [← Real.rpow_neg hn1.le, ← Real.rpow_add hn1,
                show D - 1 + -D = -1 by ring, Real.rpow_neg_one]]
          ring
      _ ≤ (Real.log (R : ℝ)) ^ (-D) * (C_H * Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_le_log hR2) (Real.rpow_nonneg hlog_pos.le _)
      _ = C_H * (Real.log (R : ℝ)) ^ (1 - D) := by
          rw [mul_left_comm, ← Real.rpow_add_one hlog_pos.ne', neg_add_eq_sub, sub_eq_add_neg]
  have hnorm_eq : lpNorm (radialMeasure D) Ω 1 wR = lamR := by
    rw [lpNorm_def, one_div_one, Real.rpow_one,
      Finset.sum_eq_single 0 (fun n _ hn0 ↦ by simp [wR, hn0])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos R)) h0)]
    simp [wR, abs_of_nonneg hlam_nn]
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hC_H_pos hCs).le _) hL_lt hgap
  rw [← Real.rpow_mul (div_pos hC_H_pos hCs).le, one_div_mul_cancel hgap.ne', Real.rpow_one,
    div_lt_iff₀ hCs] at hpow
  refine ⟨wR, uR, hw_nn, hsol, huR_ne, ?_⟩
  rw [hnorm_eq]
  calc lamR ≤ C_H * (Real.log (R : ℝ)) ^ (1 - D) := hlam_le
    _ < (Real.log (R : ℝ)) ^ (D - 1 - β) * C_star * (Real.log (R : ℝ)) ^ (1 - D) :=
        mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hlog_pos (1 - D))
    _ = C_star * ((Real.log (R : ℝ)) ^ (D - 1 - β) * (Real.log (R : ℝ)) ^ (1 - D)) := by ring
    _ = C_star * (Real.log (R : ℝ)) ^ (-β) := by
        rw [← Real.rpow_add hlog_pos, show D - 1 - β + (1 - D) = -β by ring]

/-- Sharpness in the subcritical regime (`1 < p < D`, `s > D / p`): for every `β < p - D / s`
and `C_* > 0`, for all sufficiently large `R : ℕ`, there exist a nonnegative potential `w_R` and
a nontrivial Dirichlet solution `u_R` on `B(0, R)` with
`‖w_R‖_{ℓ^s(B(0, R), μ)} < C_* R ^ (-β)`. -/
theorem prop_radial_path_sharp_subcrit {D : ℝ} (hD : 1 < D) {p s β C_star : ℝ} (hp : 1 < p)
    (hpD : p < D) (hs : D / p < s) (hβ : β < p - D / s) (hCs : 0 < C_star) :
    ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R u_R : ℕ → ℝ,
        (∀ n, 0 ≤ w_R n) ∧
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p
          (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R u_R ∧
        u_R ≠ 0 ∧
        lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) s w_R <
          C_star * (R : ℝ) ^ (-β) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs1 : 1 < s := lt_trans ((one_lt_div hp0).mpr hpD) hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  let C : ℝ := (2 ^ D * 2 ^ p * 4 ^ D) * (2 ^ D) ^ (1 / s)
  have hC_pos : 0 < C := by positivity
  obtain ⟨R₀, hR₀_gt, hR₀⟩ := exists_nat_threshold_rpow_lt hC_pos hCs hβ
  refine ⟨max R₀ 4, lt_of_lt_of_le hR₀_gt (le_max_left _ _), fun R hR ↦ ?_⟩
  rw [natRayGraph_ball_zero_natCast R]
  have hR_ge_R₀ : R₀ ≤ (R : ℝ) := (le_max_left _ _).trans hR
  have hR4 : 4 ≤ R := by exact_mod_cast ((le_max_right R₀ 4).trans hR)
  let Ω : Finset ℕ := Finset.range (R + 1)
  let lamR := localizedEigenvalue (radialWeight D) (radialMeasure D) p Ω Ω
  let wR : ℕ → ℝ := fun n ↦ if n ∈ Ω then lamR else 0
  obtain ⟨uR, hw_nn, hsol, hu_ne⟩ := radial_ball_eigensolution hp R
  refine ⟨wR, uR, hw_nn, hsol, hu_ne, ?_⟩
  have hlam_nn : 0 ≤ lamR := localizedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg
    (radialMeasure D) p Ω Ω
  have hlam_le := radial_localizedEigenvalue_ball_le hD hp hR4
  have hμ_le := radial_measureSet_ball_le hD (by omega : 1 ≤ R)
  have hR_pos : (0 : ℝ) < R := by positivity
  have hμ_pow : (measureSet (radialMeasure D) Ω) ^ (1 / s) ≤
      (2 ^ D) ^ (1 / s) * (R : ℝ) ^ (D / s) := by
    have hm := Real.rpow_le_rpow (measureSet_nonneg fun n _ ↦ (radialMeasure_pos D n).le)
      hμ_le (one_div_nonneg.mpr hs0.le)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_mul hR_pos.le, mul_one_div] at hm
    exact hm
  have hnorm : lpNorm (radialMeasure D) Ω s wR ≤ C * (R : ℝ) ^ (-(p - D / s)) := by
    rw [radial_lpNorm_const_ball hlam_nn hs0 R]
    calc lamR * (measureSet (radialMeasure D) Ω) ^ (1 / s)
        ≤ ((2 ^ D * 2 ^ p * 4 ^ D) * (R : ℝ) ^ (-p)) *
            ((2 ^ D) ^ (1 / s) * (R : ℝ) ^ (D / s)) :=
          mul_le_mul hlam_le hμ_pow
            (Real.rpow_nonneg (measureSet_nonneg fun n _ ↦ (radialMeasure_pos D n).le) _)
            (by positivity)
      _ = C * ((R : ℝ) ^ (-p) * (R : ℝ) ^ (D / s)) := by dsimp only [C]; ring
      _ = C * (R : ℝ) ^ (-(p - D / s)) := by
          rw [← Real.rpow_add hR_pos, show -p + D / s = -(p - D / s) by ring]
  exact hnorm.trans_lt (hR₀ R hR_ge_R₀)

/-- Combined sharpness of the three radial Lyapunov scales across the supercritical (`p > D`),
critical (`p = D`), and subcritical (`1 < p < D`, `s > D / p`) regimes. -/
theorem prop_radial_path_sharp {D : ℝ} (hD : 1 < D) :
    (∀ {p β C_star : ℝ}, D < p → β < p - D → 0 < C_star →
      ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
        ∃ w_R u_R : ℕ → ℝ,
          (∀ n, 0 ≤ w_R n) ∧
          IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p
            (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R u_R ∧
          u_R ≠ 0 ∧
          lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) 1 w_R <
            C_star * (R : ℝ) ^ (-β)) ∧
    (∀ {p β C_star : ℝ}, p = D → β < p - 1 → 0 < C_star →
      ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
        ∃ w_R u_R : ℕ → ℝ,
          (∀ n, 0 ≤ w_R n) ∧
          IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p
            (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R u_R ∧
          u_R ≠ 0 ∧
          lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) 1 w_R <
            C_star * (Real.log (R : ℝ)) ^ (-β)) ∧
    (∀ {p s β C_star : ℝ}, 1 < p → p < D → D / p < s → β < p - D / s → 0 < C_star →
      ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
        ∃ w_R u_R : ℕ → ℝ,
          (∀ n, 0 ≤ w_R n) ∧
          IsDirichletSol SimpleGraph.natRayGraph (radialWeight D) (radialMeasure D) p
            (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R u_R ∧
          u_R ≠ 0 ∧
          lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) s w_R <
            C_star * (R : ℝ) ^ (-β)) :=
  ⟨fun hp hβ hCs ↦ prop_radial_path_sharp_supercrit hD hp hβ hCs,
    by rintro _ _ _ rfl hβ hCs; exact prop_radial_path_sharp_crit hD hβ hCs,
    fun hp hpD hs hβ hCs ↦ prop_radial_path_sharp_subcrit hD hp hpD hs hβ hCs⟩

end Sharpness

end Papers.arxiv_2607_08405
