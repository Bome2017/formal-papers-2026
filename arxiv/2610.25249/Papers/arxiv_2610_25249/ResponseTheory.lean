module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.ResponseTheoryAllOrders
public import Papers.arxiv_2610_25249.RapidGroundStateConvergence

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ConditionalExpectationTwirl
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Low-Temperature Response Theory and Slow-Transport Bound

This module formalizes Section 1.1 (`\eqref{eq:H(t)intro}`–`\eqref{eq:linearresponseintro}`) and
Section 4 (`\label{thm:main}` proof) of
Henheik–Lemm–Wessel (`arXiv:2610.25249v1`), building on `ResponseTheoryAllOrders` and
`RapidGroundStateConvergence` under standard Lean axioms (building on
`QuantumSpin.neass_groundState_response_theory`):

- **Theorem 1.1 (`\label{thm:main}`, `response_theory_low_temperature`)**:
  uniform low-temperature response bound (`\eqref{eq:linearresponseintro}`) with temperature decay
  exponent `(1 - \alpha) / D` for weakly interacting gapped spin systems on `\Lambda \Subset \Z^D`.
- **Remark 1.2 (`\label{rmk:slow}`, `response_theory_slow_transport`)** and **non-vacuity
  witnesses** (`exists_isSwitchingFunction_witness`, `exists_isFilterFunction_witness`,
  `exists_response_theory_all_orders_joint_witness`,
  `exists_response_theory_low_temperature_joint_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### 4. Main Result (Theorem 1.1) and Slow-Transport Improvement (Remark 1.2) -/

section MainTheorem

/-- Bulk finite-range perturbation interaction `Φ_V` on `Λ ⋐ ℤ^D` supported on balls `B_R(x) ⊆ Λ`
(`\eqref{eq:H(t)intro}`). -/
@[expose] def rangeRBulkInteraction {D q R : ℕ} {Λ : Finset (Fin D → ℤ)}
    (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
    (hv_herm : ∀ x : Λ, (v x).IsHermitian) :
    TauCeti.QuantumSpin.Interaction ℂ Λ (Fin q) where
  toFun Z :=
    let _ := Classical.decPred (IsLatticeBulkSite Λ R)
    ∑ x ∈ Finset.univ.filter (fun x : Λ => IsLatticeBulkSite Λ R x),
      if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
        (v x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
          (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)
      else 0
  isHermitian' Z := by
    classical
    rw [isHermitian_iff_isSelfAdjoint]
    refine isSelfAdjoint_sum _ fun x _ => ?_
    by_cases hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z
    · simp only [hBx, ↓reduceDIte]
      exact ((hv_herm x).submatrix _).isSelfAdjoint
    · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hBx)]
      exact Matrix.isHermitian_zero.isSelfAdjoint
  apply_empty' := by
    classical
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : graphBall (latticeInducedGraph Λ) (R : ℝ) x ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp
        ⟨x, self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) x⟩
    rw [dite_eq_right_iff.mpr (fun h' => absurd h' hne)]

/-- Bulk finite-range perturbation Hamiltonian `V = ∑_{x ∈ Λ : B_R(x) ⊆ Λ} v_x`
(`\eqref{eq:H(t)intro}`). -/
@[expose] def rangeRBulkHamiltonian {D q R : ℕ} {Λ : Finset (Fin D → ℤ)}
    (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
    (hv_herm : ∀ x : Λ, (v x).IsHermitian) :
    LocalAlg (Fin q) (Finset.univ : Finset Λ) :=
  (rangeRBulkInteraction v hv_herm).localHamiltonian Finset.univ

theorem rangeRBulkHamiltonian_def {D q R : ℕ} {Λ : Finset (Fin D → ℤ)}
    (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
    (hv_herm : ∀ x : Λ, (v x).IsHermitian) :
    rangeRBulkHamiltonian v hv_herm =
      (rangeRBulkInteraction v hv_herm).localHamiltonian Finset.univ := rfl

/-- Uniform `(1, 1)`-SLT norm bound for `rangeRBulkInteraction` when `‖v_x‖ ≤ Cint`. -/
private lemma rangeRBulkInteraction_sltNorm_le {D q R : ℕ} {Cint : ℝ}
    (hD : 1 ≤ D) (hCint : 0 < Cint) :
    ∃ C_slt > 0, ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ]
      (_hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
      (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
      (hv_herm : ∀ x : Λ, (v x).IsHermitian),
      (∀ x : Λ, ‖v x‖ ≤ Cint) →
      sltNorm (latticeInducedGraph Λ) 1 1 (rangeRBulkInteraction v hv_herm) ≤ C_slt := by
  classical
  obtain ⟨Cvol, hCvol_pos, hvol⟩ := latticeInducedGraph_isVolumeGrowthGraph hD
  let χ2R : ℝ := stretchedExp 1 1 (2 * (R : ℝ))
  have hχ2R_pos : 0 < χ2R := QuantumSpin.stretchedExp_pos 1 1 _
  let C_slt : ℝ := Cint + (1 + Cvol * (R : ℝ) ^ D) * (Cint / χ2R)
  have hC_slt_pos : 0 < C_slt := by
    have : 0 ≤ (1 + Cvol * (R : ℝ) ^ D) * (Cint / χ2R) := by positivity
    linarith
  refine ⟨C_slt, hC_slt_pos, fun Λ _ hΛ v hv_herm hv_norm => ?_⟩
  change QuantumSpin.sltInteractionNorm
    (latticeInducedGraph Λ) 1 1 (rangeRBulkInteraction v hv_herm) ≤ C_slt
  rw [QuantumSpin.sltInteractionNorm_def]
  simp only [Finset.univ_nonempty, ↓reduceDIte, QuantumSpin.siteSltNorm_def, Finset.sup'_le_iff]
  intro z _
  let S_z : Finset Λ := Finset.univ.filter fun x : Λ =>
    IsLatticeBulkSite Λ R x ∧ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x
  have hterm_le : ∀ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
      ‖rangeRBulkInteraction v hv_herm Z‖ /
          stretchedExp 1 1 (finsetDiam (latticeInducedGraph Λ) Z) ≤
        ∑ x ∈ S_z, if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else 0 := by
    intro Z hZ
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hZ).2
    rw [div_le_iff₀ (QuantumSpin.stretchedExp_pos 1 1 _), Finset.sum_mul]
    have hfilt_eq : (Finset.univ.filter fun x : Λ => IsLatticeBulkSite Λ R x) =
        S_z ∪ (Finset.univ.filter fun x : Λ =>
          IsLatticeBulkSite Λ R x ∧ z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x) := by
      ext x; simp only [S_z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    have hdisj : Disjoint S_z (Finset.univ.filter fun x : Λ =>
        IsLatticeBulkSite Λ R x ∧ z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x) := by
      rw [Finset.disjoint_left]
      exact fun x h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    dsimp only [rangeRBulkInteraction]
    refine (norm_sum_le _ _).trans ?_
    have hrest0 : (∑ x ∈ Finset.univ.filter (fun x : Λ =>
        IsLatticeBulkSite Λ R x ∧ z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x),
        ‖if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then
            (v x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
              (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)
          else 0‖) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hne : graphBall (latticeInducedGraph Λ) (R : ℝ) x ≠ Z :=
          fun h => (Finset.mem_filter.mp hx).2.2 (h ▸ hzZ)
        rw [dite_eq_right_iff.mpr (fun h' => absurd h' hne), norm_zero]
    rw [hfilt_eq, Finset.sum_union hdisj, hrest0, add_zero]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z
    · simp only [hBx, ↓reduceDIte]
      have hdiam_le : finsetDiam (latticeInducedGraph Λ) Z ≤ 2 * (R : ℝ) := by
        subst hBx
        change QuantumSpin.subsetDiam
          (latticeInducedGraph Λ) (graphBall (latticeInducedGraph Λ) (R : ℝ) x) ≤ 2 * (R : ℝ)
        rw [QuantumSpin.subsetDiam_def]
        have hsup_le : ((graphBall (latticeInducedGraph Λ) (R : ℝ) x ×ˢ
            graphBall (latticeInducedGraph Λ) (R : ℝ) x).sup
            fun p : Λ × Λ => (latticeInducedGraph Λ).dist p.1 p.2) ≤ 2 * R := by
          rw [Finset.sup_le_iff]
          rintro ⟨u, w⟩ huw
          rw [Finset.mem_product, QuantumSpin.mem_graphBall_iff,
            QuantumSpin.mem_graphBall_iff] at huw
          have hu : (latticeInducedGraph Λ).dist x u ≤ R := Nat.cast_le.mp huw.1
          have hw : (latticeInducedGraph Λ).dist x w ≤ R := Nat.cast_le.mp huw.2
          have htri : (latticeInducedGraph Λ).dist u w ≤
              (latticeInducedGraph Λ).dist x u + (latticeInducedGraph Λ).dist x w := by
            rw [SimpleGraph.dist_comm (u := x) (v := u)]; exact hΛ.dist_triangle
          change (latticeInducedGraph Λ).dist u w ≤ 2 * R
          omega
        exact (Nat.cast_le.mpr hsup_le).trans_eq (by push_cast; ring)
      have hχ_le := QuantumSpin.stretchedExp_anti zero_le_one zero_le_one
        (QuantumSpin.subsetDiam_nonneg _ _) hdiam_le
      have hnorm_sub : ‖(v x).submatrix (fun σ : Z → Fin q => fun y => σ ⟨y.1, hBx ▸ y.2⟩)
          (fun τ : Z → Fin q => fun y => τ ⟨y.1, hBx ▸ y.2⟩)‖ = ‖v x‖ := by subst hBx; rfl
      rw [hnorm_sub]
      exact (hv_norm x).trans ((by field_simp [hχ2R_pos.ne'] : Cint = (Cint / χ2R) * χ2R).le.trans
        (mul_le_mul_of_nonneg_left hχ_le (by positivity)))
    · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hBx),
        ite_eq_right_iff.mpr (fun h => absurd h hBx), norm_zero, zero_mul]
  have hinner : ∀ x ∈ S_z,
      (∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
        if graphBall (latticeInducedGraph Λ) (R : ℝ) x =
          Z then Cint / χ2R else 0) ≤ Cint / χ2R := by
    intro x hx
    rw [Finset.sum_eq_single (graphBall (latticeInducedGraph Λ) (R : ℝ) x)]
    · simp
    · intro Z _ hne; exact ite_eq_right_iff.mpr (fun h => absurd h.symm hne)
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩))
  have hsub_ball : S_z ⊆ graphBall (latticeInducedGraph Λ) (R : ℝ) z := by
    intro x hx
    have hxz := (Finset.mem_filter.mp hx).2.2
    rw [QuantumSpin.mem_graphBall_iff] at hxz ⊢; rwa [SimpleGraph.dist_comm] at hxz
  have hcard_le : (S_z.card : ℝ) ≤ 1 + Cvol * (R : ℝ) ^ D := by
    rcases Nat.eq_zero_or_pos R with rfl | hR1
    · have hball0 : graphBall (latticeInducedGraph Λ) ((0 : ℕ) : ℝ) z ⊆ {z} := by
        intro x hx
        rw [QuantumSpin.mem_graphBall_iff] at hx
        exact Finset.mem_singleton.mpr
          (hΛ.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.cast_le.mp hx))).symm
      have hc : (S_z.card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card (hsub_ball.trans hball0)).trans
          (Finset.card_singleton z).le
      have : 0 ≤ Cvol * ((0 : ℕ) : ℝ) ^ D := by positivity
      linarith
    · exact (Nat.cast_le.mpr (Finset.card_le_card hsub_ball)).trans
        ((QuantumSpin.isVolumeGrowthGraph_def _ _ _).mp (hvol Λ hΛ) z (R : ℝ)
          (Nat.cast_pos.mpr hR1))
  calc ∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
        ‖rangeRBulkInteraction v hv_herm Z‖ /
          stretchedExp 1 1 (finsetDiam (latticeInducedGraph Λ) Z)
      ≤ ∑ x ∈ S_z, ∑ Z ∈ Finset.univ.filter (fun Z : Finset Λ => z ∈ Z),
          if graphBall (latticeInducedGraph Λ) (R : ℝ) x = Z then Cint / χ2R else 0 :=
        (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_comm
    _ ≤ (1 + Cvol * (R : ℝ) ^ D) * (Cint / χ2R) :=
        ((Finset.sum_le_sum hinner).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    _ ≤ C_slt := by dsimp [C_slt]; linarith

/-- Absorbing `x ^ k * exp (a * x + b * x ^ (2 / α))` into `M * exp (x ^ (2 / α))` for `x ≥ 1`,
`a ≥ 0`, `0 ≤ b ≤ 1 / 4`, and `α ∈ (0, 1)`. -/
private lemma rpow_poly_exp_absorb {x a b α : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 4) (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    x ^ k * Real.exp (a * x + b * x ^ (2 / α)) ≤
      ((k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (a * max 1 (4 * a))) *
        Real.exp (x ^ (2 / α)) := by
  have hx0 : 0 ≤ x := by linarith
  have h2α_ge2 : 2 ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
  have h2α_ge1 : 1 ≤ 2 / α := by linarith
  have hx_le_pow : x ≤ x ^ (2 / α) :=
    (Real.rpow_one x).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx h2α_ge1)
  have hpow : x ^ k ≤ ((k.factorial : ℝ) * (2 : ℝ) ^ k) * Real.exp ((1 / 2) * x ^ (2 / α)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ) * x) (by positivity) (k + 1)
    have hsingle := Finset.single_le_sum
      (f := fun j : ℕ => ((1 / 2 : ℝ) * x) ^ j / (j.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hfac, mul_comm _ (k.factorial : ℝ)] at hsingle
    have hxk : x ^ k = (2 : ℝ) ^ k * ((1 / 2 : ℝ) * x) ^ k := by rw [← mul_pow]; ring
    rw [hxk]
    exact (mul_le_mul_of_nonneg_left (hsingle.trans
      (mul_le_mul_of_nonneg_left hsum hfac.le)) (by positivity)).trans
      ((by ring : (2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp ((1 / 2) * x)) =
          ((k.factorial : ℝ) * (2 : ℝ) ^ k) * Real.exp ((1 / 2) * x)).le.trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_le_pow (by norm_num)))
          (by positivity)))
  have hax : a * x ≤ (1 / 4) * x ^ (2 / α) + a * max 1 (4 * a) := by
    by_cases hle : x ≤ max 1 (4 * a)
    · have : 0 ≤ (1 / 4 : ℝ) * x ^ (2 / α) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hle ha]
    · push Not at hle
      have hsq : x * x ≤ x ^ (2 / α) :=
        ((sq x).symm.trans (Real.rpow_natCast x 2).symm).le.trans
          (Real.rpow_le_rpow_of_exponent_le hx h2α_ge2)
      have h4ax : 4 * a * x ≤ x * x :=
        mul_le_mul_of_nonneg_right ((le_max_right 1 (4 * a)).trans hle.le) hx0
      have : 0 ≤ a * max 1 (4 * a) := by positivity
      linarith
  have hbx : b * x ^ (2 / α) ≤ (1 / 4) * x ^ (2 / α) :=
    mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg hx0 _)
  have hexp_ab : Real.exp (a * x + b * x ^ (2 / α)) ≤
      Real.exp ((1 / 4) * x ^ (2 / α) + a * max 1 (4 * a) + (1 / 4) * x ^ (2 / α)) :=
    Real.exp_le_exp.mpr (add_le_add hax hbx)
  exact (mul_le_mul hpow hexp_ab (Real.exp_pos _).le (by positivity)).trans_eq (by
    rw [mul_assoc, ← Real.exp_add,
      show (1 / 2) * x ^ (2 / α) +
          ((1 / 4) * x ^ (2 / α) + a * max 1 (4 * a) + (1 / 4) * x ^ (2 / α)) =
        a * max 1 (4 * a) + x ^ (2 / α) by ring, Real.exp_add]; ring)

/-- Young's inequality and temperature-scale evaluation of the `sInf_{r > 0}` bound at
`r = γ * β ^ ((1 - α / 2) / D)` with `p' = (1 - α) / (1 - α / 2)`. -/
private lemma young_sInf_temperature_bound {D : ℕ} {Cvol C₁ C₂ C₃ α β E : ℝ}
    (hD : 1 ≤ D) (hCvol : 0 < Cvol) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hE : 1 ≤ E) {x : ℝ} (hx : 1 ≤ x) :
    let α' : ℝ := α / 2
    let p' : ℝ := (1 - α) / (1 - α')
    let C₃' : ℝ := min C₃ (1 / α)
    let γ : ℝ := min 1 ((C₃' / (2 * C₂ * Cvol)) ^ ((1 : ℝ) / (D : ℝ)))
    let c : ℝ := min ((1 / 2) * γ ^ p') (C₃' / 2)
    0 < γ ∧ 0 < c ∧
    sInf {y : ℝ | ∃ r : ℝ, 0 < r ∧
      y = E * stretchedExp (1 / 2) p' r +
        (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r ^ D)))) * Real.exp (-C₃ * β)} ≤
      ((1 + C₁ * Real.exp c) * Real.exp (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α))) *
        (E * Real.exp (-c * β ^ ((1 - α) / (D : ℝ)))) := by
  intro α' p' C₃' γ c
  have h1α : 0 < 1 - α := by linarith
  have hα'0 : 0 < α' := by dsimp [α']; linarith
  have h1α' : 0 < 1 - α' := by dsimp [α']; linarith
  have hp'0 : 0 < p' := div_pos h1α h1α'
  have hC₃' : 0 < C₃' := lt_min hC₃ (one_div_pos.mpr hα0)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hc_pos : 0 < c :=
    lt_min (mul_pos (by norm_num) (Real.rpow_pos_of_pos hγ_pos _)) (half_pos hC₃')
  refine ⟨hγ_pos, hc_pos, ?_⟩
  let r : ℝ := γ * β ^ ((1 - α') / (D : ℝ))
  let θ : ℝ := (1 - α) / (D : ℝ)
  have hθ_pos : 0 < θ := div_pos h1α hD_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp [θ]; exact (div_le_one hD_pos).mpr (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hD])
  have hinf_le : sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
      y = E * stretchedExp (1 / 2) p' r' +
        (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)} ≤
      E * stretchedExp (1 / 2) p' r +
        (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r ^ D)))) * Real.exp (-C₃ * β) :=
    csInf_le ⟨0, by
        rintro _ ⟨r', _, rfl⟩; have := QuantumSpin.stretchedExp_pos (1 / 2) p' r'; positivity⟩
      ⟨r, mul_pos hγ_pos (Real.rpow_pos_of_pos hβ _), rfl⟩
  have hχ_bound : stretchedExp (1 / 2) p' r ≤ Real.exp (-c * β ^ θ) := by
    change QuantumSpin.stretchedExp (1 / 2) p' r ≤ Real.exp (-c * β ^ θ)
    rw [QuantumSpin.stretchedExp_def, Real.exp_le_exp]
    have hr_p' : r ^ p' = γ ^ p' * β ^ θ := by
      dsimp [r, θ, p']
      rw [Real.mul_rpow hγ_pos.le (Real.rpow_nonneg hβ.le _), ← Real.rpow_mul hβ.le]
      congr 2; rw [div_mul_div_comm, mul_comm (1 -
        α'), ← div_mul_div_comm, div_self h1α'.ne', mul_one]
    rw [hr_p']
    have : c ≤ (1 / 2) * γ ^ p' := min_le_left _ _
    have : 0 ≤ β ^ θ := Real.rpow_nonneg hβ.le θ
    nlinarith
  have hγ_powD : γ ^ D ≤ C₃' / (2 * C₂ * Cvol) :=
    (pow_le_pow_left₀ hγ_pos.le (min_le_right _ _) D).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hD_pos.ne', Real.rpow_one])
  have hrD_eq : r ^ D = γ ^ D * β ^ (1 - α') := by
    dsimp [r]
    rw [mul_pow, ← Real.rpow_natCast (β ^ ((1 - α') / (D : ℝ))) D, ← Real.rpow_mul hβ.le,
      div_mul_cancel₀ _ hD_pos.ne']
  have hyoung : x * (β ^ (1 - α')) ≤ α' * x ^ (2 / α) + (1 - α') * β := by
    have hx0 : 0 ≤ x := by linarith
    have hu_pow : (x ^ (2 / α)) ^ α' = x := by
      rw [← Real.rpow_mul hx0, show (2 / α) * α' = 1 by dsimp [α']; field_simp, Real.rpow_one]
    have hgm := Real.geom_mean_le_arith_mean2_weighted hα'0.le h1α'.le
      (Real.rpow_nonneg hx0 (2 / α)) hβ.le (add_sub_cancel α' 1)
    rwa [hu_pow] at hgm
  have hexp_Xβ :
      C₂ * (x * (1 + Cvol * r ^ D)) + (-C₃ * β) ≤
        (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α)) + (-(C₃' / 2) * β) := by
    have hC₂_coeff : C₂ * Cvol * γ ^ D ≤ C₃' / 2 :=
      (mul_le_mul_of_nonneg_left hγ_powD (by positivity)).trans_eq
        (by field_simp [hC₂.ne', hCvol.ne'])
    have h2 := mul_le_mul hC₂_coeff hyoung (mul_nonneg (by linarith) (Real.rpow_nonneg hβ.le _))
      (half_pos hC₃').le
    have h3 : (1 - α') * β ≤ β := by nlinarith
    have h4 : C₃' ≤ C₃ := min_le_left _ _
    rw [hrD_eq]; nlinarith
  have hβ_exp : Real.exp (-(C₃' / 2) * β) ≤ Real.exp c * Real.exp (-c * β ^ θ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hc2 : c ≤ C₃' / 2 := min_le_right _ _
    by_cases hβ1 : 1 ≤ β
    · have : β ^ θ ≤ β := (Real.rpow_le_rpow_of_exponent_le hβ1 hθ_le1).trans_eq (Real.rpow_one β)
      have : 0 ≤ β ^ θ := Real.rpow_nonneg hβ.le θ
      nlinarith [hc_pos]
    · push Not at hβ1
      have : β ^ θ ≤ 1 := Real.rpow_le_one hβ.le hβ1.le hθ_pos.le
      nlinarith [hc_pos, hC₃', hβ]
  have hconv_bound :
      (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r ^ D)))) * Real.exp (-C₃ * β) ≤
        (C₁ * Real.exp c) * Real.exp (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α)) *
          Real.exp (-c * β ^ θ) := by
    rw [mul_assoc, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_Xβ).trans
      ((Real.exp_add _ _).le.trans (mul_le_mul_of_nonneg_left hβ_exp (Real.exp_pos _).le)))
      hC₁.le).trans_eq (by ring)
  have hexp_x_ge1 : (1 : ℝ) ≤ Real.exp (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α)) := by
    rw [Real.one_le_exp_iff]
    have : 0 ≤ x ^ (2 / α) := Real.rpow_nonneg (by linarith) _
    positivity
  have htermA : E * Real.exp (-c * β ^ θ) ≤
      1 * Real.exp (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α)) * (E * Real.exp (-c * β ^ θ)) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hexp_x_ge1
      (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have htermB : (C₁ * Real.exp c) * Real.exp (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α)) *
      Real.exp (-c * β ^ θ) ≤
      E * ((C₁ * Real.exp c) * Real.exp (C₂ * x + ((C₃' / 2) * α') * x ^ (2 / α)) *
        Real.exp (-c * β ^ θ)) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hE
      (mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) (Real.exp_pos _).le)
        (Real.exp_pos _).le)
  exact hinf_le.trans (((add_le_add (mul_le_mul_of_nonneg_left hχ_bound (by linarith))
    hconv_bound).trans (add_le_add htermA htermB)).trans_eq (by ring))

/-- Combining `young_sInf_temperature_bound` and `rpow_poly_exp_absorb` to absorb polynomial
factors in `x = |X| ≥ 1` into `max M₁ M₂ * exp(x ^ (2 / α))`. -/
private lemma temperature_sInf_absorb {n D : ℕ} {Cvol C₁ C₂ C₃ α β E ε : ℝ}
    (hD : 1 ≤ D) (hCvol : 0 < Cvol) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (hE : 1 ≤ E) (hε : 0 < ε)
    {C_all normA x : ℝ} (hCall : 0 < C_all) (hA : 0 ≤ normA) (hx : 1 ≤ x) :
    let α' : ℝ := α / 2
    let p' : ℝ := (1 - α) / (1 - α')
    let C₃' : ℝ := min C₃ (1 / α)
    let γ : ℝ := min 1 ((C₃' / (2 * C₂ * Cvol)) ^ ((1 : ℝ) / (D : ℝ)))
    let c : ℝ := min ((1 / 2) * γ ^ p') (C₃' / 2)
    let M₁ : ℝ := (((3 + n) * D).factorial : ℝ) * (2 : ℝ) ^ ((3 + n) * D)
    let M₂ : ℝ := (1 + C₁ * Real.exp c) *
      ((n.factorial : ℝ) * (2 : ℝ) ^ n * Real.exp (C₂ * max 1 (4 * C₂)))
    ∀ (t : ℝ), 0 ≤ t →
      C_all * normA * x ^ ((3 + n) * D) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) +
        C_all * normA * x ^ n *
          sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
            y = E * stretchedExp (1 / 2) p' r' +
              (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)} ≤
      (C_all * max M₁ M₂) * normA * Real.exp (x ^ (2 / α)) * ε ^ (n + 1) *
        ((1 + t) ^ (2 * D + 1) +
          E * (ε ^ (n + 1))⁻¹ * Real.exp (-c * β ^ ((1 - α) / (D : ℝ)))) := by
  intro α' p' C₃' γ c M₁ M₂ t _
  have hC₃' : 0 < C₃' := lt_min hC₃ (one_div_pos.mpr hα.1)
  let b_X : ℝ := (C₃' / 2) * α'
  have hbX_nn : 0 ≤ b_X := by dsimp [b_X, α']; have := hα.1.le; positivity
  have hbX_le : b_X ≤ 1 / 4 := by
    dsimp [b_X, α']
    have hle : C₃' * α ≤ 1 := by
      have hmin : C₃' ≤ 1 / α := min_le_right C₃ (1 / α)
      calc C₃' * α ≤ (1 / α) * α := mul_le_mul_of_nonneg_right hmin hα.1.le
        _ = 1 := one_div_mul_cancel hα.1.ne'
    linarith
  obtain ⟨_, _, hinf_bound⟩ :=
    young_sInf_temperature_bound hD hCvol hC₁ hC₂ hC₃ hα.1 hα.2 hβ hE hx
  have hterm1_X : x ^ ((3 + n) * D) ≤ M₁ * Real.exp (x ^ (2 / α)) := by
    simpa [M₁] using rpow_poly_exp_absorb hx le_rfl le_rfl (by norm_num) hα.1 hα.2 ((3 + n) * D)
  have hterm2_X : x ^ n * ((1 + C₁ * Real.exp c) *
      Real.exp (C₂ * x + b_X * x ^ (2 / α))) ≤ M₂ * Real.exp (x ^ (2 / α)) := by
    have h0 := rpow_poly_exp_absorb hx hC₂.le hbX_nn hbX_le hα.1 hα.2 n
    calc x ^ n * ((1 + C₁ * Real.exp c) * Real.exp (C₂ * x + b_X * x ^ (2 / α)))
        = (1 + C₁ * Real.exp c) * (x ^ n * Real.exp (C₂ * x + b_X * x ^ (2 / α))) := by ring
      _ ≤ (1 + C₁ * Real.exp c) *
            ((n.factorial : ℝ) * (2 : ℝ) ^ n * Real.exp (C₂ * max 1 (4 * C₂)) *
              Real.exp (x ^ (2 / α))) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = M₂ * Real.exp (x ^ (2 / α)) := by dsimp [M₂]; ring
  let E_β : ℝ := Real.exp (-c * β ^ ((1 - α) / (D : ℝ)))
  let C : ℝ := C_all * max M₁ M₂
  have hεn_cancel : ε ^ (n + 1) * (E * (ε ^ (n + 1))⁻¹) = E := by
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), mul_one]
  have hstep : x ^ n *
      sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
        y = E * stretchedExp (1 / 2) p' r' +
          (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)} ≤
      (M₂ * Real.exp (x ^ (2 / α))) * (E * E_β) := by
    have hx_nn : 0 ≤ x := by linarith
    have hmul_inf :
        x ^ n *
          sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
            y = E * stretchedExp (1 / 2) p' r' +
              (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)} ≤
        x ^ n * ((1 + C₁ * Real.exp c) * Real.exp (C₂ * x + b_X * x ^ (2 / α)) *
          (E * E_β)) :=
      mul_le_mul_of_nonneg_left hinf_bound (pow_nonneg hx_nn n)
    have hE_β_nn : 0 ≤ E * E_β := mul_nonneg (by linarith) (Real.exp_pos _).le
    calc x ^ n *
          sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
            y = E * stretchedExp (1 / 2) p' r' +
              (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)}
        ≤ (x ^ n * ((1 + C₁ * Real.exp c) * Real.exp (C₂ * x + b_X * x ^ (2 / α)))) *
            (E * E_β) := hmul_inf.trans_eq (by ring)
      _ ≤ (M₂ * Real.exp (x ^ (2 / α))) * (E * E_β) :=
          mul_le_mul_of_nonneg_right hterm2_X hE_β_nn
  have h1 : C_all * normA * x ^ ((3 + n) * D) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) ≤
      C * normA * Real.exp (x ^ (2 / α)) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) := by
    have hM1_le : M₁ ≤ max M₁ M₂ := le_max_left M₁ M₂
    have h1a : C_all * normA * x ^ ((3 + n) * D) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) ≤
        C_all * normA * (M₁ * Real.exp (x ^ (2 / α))) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) := by
      gcongr
    have h1b : M₁ * (C_all * normA * Real.exp (x ^ (2 / α)) * (1 + t) ^ (2 * D + 1) *
          ε ^ (n + 1)) ≤
        max M₁ M₂ * (C_all * normA * Real.exp (x ^ (2 / α)) * (1 + t) ^ (2 * D + 1) *
          ε ^ (n + 1)) :=
      mul_le_mul_of_nonneg_right hM1_le (by positivity)
    exact h1a.trans ((by ring :
      C_all * normA * (M₁ * Real.exp (x ^ (2 / α))) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) =
        M₁ * (C_all * normA * Real.exp (x ^ (2 / α)) * (1 + t) ^ (2 * D + 1) *
          ε ^ (n + 1))).le.trans (h1b.trans_eq (by dsimp [C]; ring)))
  have h2 : C_all * normA * x ^ n *
      sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
        y = E * stretchedExp (1 / 2) p' r' +
          (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)} ≤
      C * normA * Real.exp (x ^ (2 / α)) * (E * E_β) := by
    have hM2_le : M₂ ≤ max M₁ M₂ := le_max_right M₁ M₂
    have h2a : C_all * normA * (x ^ n *
        sInf {y : ℝ | ∃ r' : ℝ, 0 < r' ∧
          y = E * stretchedExp (1 / 2) p' r' +
            (C₁ * Real.exp (C₂ * (x * (1 + Cvol * r' ^ D)))) * Real.exp (-C₃ * β)}) ≤
        C_all * normA * ((M₂ * Real.exp (x ^ (2 / α))) * (E * E_β)) :=
      mul_le_mul_of_nonneg_left hstep (mul_nonneg hCall.le hA)
    have h2b : M₂ * (C_all * normA * Real.exp (x ^ (2 / α)) * (E * E_β)) ≤
        max M₁ M₂ * (C_all * normA * Real.exp (x ^ (2 / α)) * (E * E_β)) :=
      mul_le_mul_of_nonneg_right hM2_le (by positivity)
    exact ((by ring : C_all * normA * x ^ n * _ = C_all * normA * (x ^ n * _)).le.trans h2a).trans
      ((by ring :
        C_all * normA * ((M₂ * Real.exp (x ^ (2 / α))) * (E * E_β)) =
          M₂ * (C_all * normA * Real.exp (x ^ (2 / α)) * (E * E_β))).le.trans
        (h2b.trans_eq (by dsimp [C]; ring)))
  exact (add_le_add h1 h2).trans_eq (by
    rw [show C * normA * Real.exp (x ^ (2 / α)) * (1 + t) ^ (2 * D + 1) * ε ^ (n + 1) +
        C * normA * Real.exp (x ^ (2 / α)) * (E * E_β) =
      C * normA * Real.exp (x ^ (2 / α)) *
        ((1 + t) ^ (2 * D + 1) * ε ^ (n + 1) +
          (ε ^ (n + 1) * (E * (ε ^ (n + 1))⁻¹)) * E_β) by rw [hεn_cancel]; ring]; ring)

/-- Uniform low-temperature adiabatic response bound for a fixed system `(Λ, sys, v)` with
time-scale growth factor `E_LR η t` (`\eqref{eq:linearresponseintro}`). -/
abbrev LowTempResponseBound {D q R : ℕ} (Cint Cswitch : ℝ)
    (n m : ℕ) (α a C c : ℝ) (E_LR : ℝ → ℝ → ℝ) (Λ : Finset (Fin D → ℤ))
    (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
    (hv_herm : ∀ x : Λ, (v x).IsHermitian) : Prop :=
  let H₀ := sys.interaction.localHamiltonian Finset.univ
  let V := rangeRBulkHamiltonian v hv_herm
  ∀ (β : ℝ), 0 < β →
    ∀ (X : Finset Λ), IsConnectedSubgraph (latticeInducedGraph Λ) X →
      ∀ (A : LocalAlg (Fin q) X),
        ∃ σ : ℕ → ℂ,
          (∃ w : ℝ → ℝ, IsFilterFunction w (1 - a) ∧
            σ 1 = kuboCoefficient H₀ V w (gibbsDensityMatrix H₀ β)
              (localEmbed (Finset.subset_univ X) A)) ∧
          ∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ (f : ℝ → ℝ),
              IsSwitchingFunction f
                (Nat.ceil ((m : ℝ) * ((n : ℝ) + 2 * (D : ℝ) + 1))) Cswitch →
              ∀ (η : ℝ), η ∈ Set.Icc (ε ^ m) (ε ^ ((1 : ℝ) / (m : ℝ))) →
                HasAdiabaticResponseBoundAt H₀ V β ε η f (Finset.subset_univ X) A n σ
                  (fun t =>
                    C * ‖A‖ * Real.exp ((X.card : ℝ) ^ (2 / α)) * ε ^ (n + 1) *
                      ((1 + t) ^ (2 * D + 1) +
                        E_LR η t * (ε ^ (n + 1))⁻¹ *
                          Real.exp (-c * β ^ ((1 - α) / (D : ℝ)))))

/-- Shared post-processing step combining `response_theory_all_orders_core` with
`temperature_sInf_absorb` for any time-scale growth factor `E_LR η t ≥ 1`. -/
private theorem response_theory_weakly_interacting_with_growth
    {D q R : ℕ} [Nonempty (Fin q)] {Cint Cswitch a C₁ C₂ C₃ : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hCint : 0 < Cint) (hCswitch : 0 < Cswitch)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hYar : ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
      IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
      ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ),
        HasUniqueGappedGroundState (sys.interaction.localHamiltonian Finset.univ)
          (sys.interaction.isHermitian_localHamiltonian Finset.univ) (1 - a) ∧
        HasConvergingGibbsState (latticeInducedGraph Λ)
          (sys.interaction.localHamiltonian Finset.univ)
          (sys.interaction.isHermitian_localHamiltonian Finset.univ)
          (fun s => C₁ * Real.exp (C₂ * s)) (fun β => Real.exp (-C₃ * β)) 0 ∧
        HasControlledLowEnergyDOS (latticeInducedGraph Λ) sys.interaction 1
          ((1 - a) / 2) (3 * Nat.ceil ((q - 1 : ℝ) / Real.log 2)))
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {C_LR : ℝ} (hC_LR : 0 < C_LR)
    (E_LR : ℝ → ℝ → ℝ)
    (hE_ge1 : ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → 1 ≤ E_LR η t) :
    ∃ C > 0, ∃ c > 0,
      ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
        IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
        ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ)
          (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
          (hv_herm : ∀ x : Λ, (v x).IsHermitian),
          (∀ x : Λ, ‖v x‖ ≤ Cint) →
          let H₀ := sys.interaction.localHamiltonian Finset.univ
          let V := rangeRBulkHamiltonian v hv_herm
          (∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ (f : ℝ → ℝ),
              IsSwitchingFunction f
                (Nat.ceil ((m : ℝ) * ((n : ℝ) + 2 * (D : ℝ) + 1))) Cswitch →
              ∀ (η : ℝ), η ∈ Set.Icc (ε ^ m) (ε ^ ((1 : ℝ) / (m : ℝ))) →
                ∀ (X : Finset Λ), IsConnectedSubgraph (latticeInducedGraph Λ) X →
                  ∀ (A : LocalAlg (Fin q) X) (r t : ℝ), 0 < r → 0 ≤ t →
                    ‖(1 - condExp (Finset.subset_univ (fattening (latticeInducedGraph Λ) X r)))
                        (heisenbergEvolution H₀ V ε η f t (-1)
                          (localEmbed (Finset.subset_univ X) A))‖ ≤
                      C_LR * ‖A‖ * (X.card : ℝ) * E_LR η t *
                        stretchedExp (1 / 2) ((1 - α) / (1 - α / 2)) r) →
          LowTempResponseBound Cint Cswitch n m α a C c E_LR Λ sys v hv_herm := by
  obtain ⟨Cvol, hCvol, hvol_lat⟩ := latticeInducedGraph_isVolumeGrowthGraph hD
  obtain ⟨C_slt1, hC_slt1, hslt_sys⟩ :=
    weaklyInteracting_sltNorm_le (q := q) (R := R) (a := a) hD hCint zero_lt_one zero_lt_one
  obtain ⟨C_slt2, hC_slt2, hslt_v⟩ :=
    rangeRBulkInteraction_sltNorm_le (q := q) (R := R) hD hCint
  let C_slt : ℝ := max C_slt1 C_slt2
  have hC_slt : 0 < C_slt := lt_max_of_lt_left hC_slt1
  let g : ℝ := 1 - a
  have hg : 0 < g := by dsimp [g]; linarith [ha.2]
  obtain ⟨w, hw, hw_even⟩ := exists_isFilterFunction hg
  let α' : ℝ := α / 2
  let p' : ℝ := (1 - α) / (1 - α')
  have hp'0 : 0 < p' := div_pos (by linarith [hα.2]) (by dsimp [α']; linarith [hα.2])
  have hp'1 : p' < 1 :=
    (div_lt_one (by dsimp [α']; linarith [hα.2])).mpr (by dsimp [α']; linarith [hα.1])
  obtain ⟨C_all, hC_all, hcore⟩ :=
    response_theory_all_orders_core.{0} (p' := p') (p := 1) (b' := 1 / 2) (b := 1)
      hn hm hD hq hp'0 hp'1 le_rfl (by norm_num) (by norm_num) (by norm_num)
      hCvol hC_slt hg hCswitch hC_LR hw hw_even
      (fun ε => ε ∈ Set.Ioo (0 : ℝ) 1) (fun _ h => ⟨h.1, h.2.le⟩)
  let C₃' : ℝ := min C₃ (1 / α)
  let γ : ℝ := min 1 ((C₃' / (2 * C₂ * Cvol)) ^ ((1 : ℝ) / (D : ℝ)))
  let c : ℝ := min ((1 / 2) * γ ^ p') (C₃' / 2)
  have hC₃' : 0 < C₃' := lt_min hC₃ (one_div_pos.mpr hα.1)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hc_pos : 0 < c :=
    lt_min (mul_pos (by norm_num) (Real.rpow_pos_of_pos hγ_pos _)) (half_pos hC₃')
  let M₁ : ℝ := (((3 + n) * D).factorial : ℝ) * (2 : ℝ) ^ ((3 + n) * D)
  let M₂ : ℝ := (1 + C₁ * Real.exp c) *
    ((n.factorial : ℝ) * (2 : ℝ) ^ n * Real.exp (C₂ * max 1 (4 * C₂)))
  let C : ℝ := C_all * max M₁ M₂
  have hM₁_pos : 0 < M₁ := by positivity
  refine ⟨C, mul_pos hC_all (lt_max_of_lt_left hM₁_pos), c, hc_pos, ?_⟩
  intro Λ _ hΛ sys v hv_herm hv_norm H₀ V hLR_sys β hβ X hXconn A
  obtain ⟨hUGGS, hCONV, _⟩ := hYar Λ hΛ sys
  have hceil_eq :
      Nat.ceil ((m : ℝ) * ((n : ℝ) + 1 + 2 * (D : ℝ) / 1)) =
        Nat.ceil ((m : ℝ) * ((n : ℝ) + 2 * (D : ℝ) + 1)) := by congr 1; ring
  obtain ⟨σ, hσ1, hσ_bound⟩ :=
    hcore (latticeInducedGraph Λ) hΛ (hvol_lat Λ hΛ)
      sys.interaction (rangeRBulkInteraction v hv_herm)
      ((hslt_sys Λ hΛ sys).trans (le_max_left _ _))
      ((hslt_v Λ hΛ v hv_herm hv_norm).trans (le_max_right _ _))
      hUGGS E_LR hE_ge1
      (fun ε hε f hf η hη Y hYconn B r t hr ht =>
        hLR_sys ε hε f (by rwa [hceil_eq] at hf) η hη Y hYconn B r t hr ht)
      (fun s => C₁ * Real.exp (C₂ * s)) (fun β' => Real.exp (-C₃ * β')) 0
      hCONV β hβ X hXconn A
  refine ⟨σ, ⟨w, hw, hσ1⟩, fun ε hε f hf η hη ρ hρ t ht => ?_⟩
  have hraw := hσ_bound ε hε f (by rwa [hceil_eq]) η hη ρ hρ t ht
  dsimp only at hraw ⊢
  have hX_ge1 : (1 : ℝ) ≤ (X.card : ℝ) := by
    have : Nonempty ↥X := hXconn.nonempty
    have hcard : 1 ≤ X.card := by simpa using (Fintype.card_pos (α := ↥X))
    exact_mod_cast hcard
  have hη_in : η ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (pow_pos hε.1 m) hη.1,
      hη.2.trans (Real.rpow_le_one hε.1.le hε.2.le (by positivity))⟩
  have h1t_eq : (1 + t) ^ (2 * (D : ℝ) / 1 + 1) = (1 + t) ^ (2 * D + 1) := by
    rw [show 2 * (D : ℝ) / 1 + 1 = ((2 * D + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [h1t_eq] at hraw
  exact hraw.trans (temperature_sInf_absorb hD hCvol hC₁ hC₂ hC₃ hα hβ
    (hE_ge1 η hη_in t ht) hε.1 hC_all (norm_nonneg A) hX_ge1 t ht)

/-- **Main Result (Theorem 1.1, Response theory at low temperature)**:
for weakly interacting gapped spin systems `(H₀, V)` on finite connected subgraphs `Λ ⋐ ℤ^D`
(`1 ≤ D`, `2 ≤ q`, `1 ≤ R`, `0 < Cint`, `0 < Cswitch`), there exist `vLR > 0` and `a ∈ (0, 1)`
such that for every order `n ≥ 1`, adiabatic exponent `m ≥ 1`, and `α ∈ (0, 1)`, the adiabatic
response at inverse temperature `β > 0` satisfies the uniform low-temperature asymptotic bound
with first-order coefficient given by Kubo's formula (`\eqref{eq:Kubo}`) and exponential
temperature error `exp(-c * β ^ ((1 - α) / D))` (`\eqref{eq:linearresponseintro}`). -/
theorem response_theory_low_temperature
    {D q R : ℕ} [Nonempty (Fin q)] {Cint Cswitch : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint) (hCswitch : 0 < Cswitch) :
    ∃ vLR > 0, ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∃ C > 0, ∃ c > 0,
          ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
            IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
            ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ)
              (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
              (hv_herm : ∀ x : Λ, (v x).IsHermitian),
              (∀ x : Λ, ‖v x‖ ≤ Cint) →
              let H₀ := sys.interaction.localHamiltonian Finset.univ
              let V := rangeRBulkHamiltonian v hv_herm
              ∀ (β : ℝ), 0 < β →
                ∀ (X : Finset Λ), IsConnectedSubgraph (latticeInducedGraph Λ) X →
                  ∀ (A : LocalAlg (Fin q) X),
                    ∃ σ : ℕ → ℂ,
                      (∃ w : ℝ → ℝ, IsFilterFunction w (1 - a) ∧
                        σ 1 = kuboCoefficient H₀ V w (gibbsDensityMatrix H₀ β)
                          (localEmbed (Finset.subset_univ X) A)) ∧
                      ∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
                        ∀ (f : ℝ → ℝ),
                          IsSwitchingFunction f
                            (Nat.ceil ((m : ℝ) * ((n : ℝ) + 2 * (D : ℝ) + 1))) Cswitch →
                          ∀ (η : ℝ), η ∈ Set.Icc (ε ^ m) (ε ^ ((1 : ℝ) / (m : ℝ))) →
                            HasAdiabaticResponseBoundAt H₀ V β ε η f (Finset.subset_univ X) A n σ
                              (fun t =>
                                C * ‖A‖ * Real.exp ((X.card : ℝ) ^ (2 / α)) * ε ^ (n + 1) *
                                  ((1 + t) ^ (2 * D + 1) +
                                    Real.exp (vLR * (1 + t) / η -
                                      ((n + 1 : ℕ) : ℝ) * Real.log ε) *
                                      Real.exp (-c * β ^ ((1 - α) / (D : ℝ))))) := by
  obtain ⟨a₀, ha₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, hYar⟩ :=
    rapid_ground_state_convergence hD hq hR hCint
  obtain ⟨Cvol, hCvol, hvol_lat⟩ := latticeInducedGraph_isVolumeGrowthGraph hD
  obtain ⟨C_slt1, hC_slt1, hslt_sys⟩ :=
    weaklyInteracting_sltNorm_le (q := q) (R := R) (a := a₀) hD hCint zero_lt_one zero_lt_one
  obtain ⟨C_slt2, hC_slt2, hslt_v⟩ := rangeRBulkInteraction_sltNorm_le (q := q) (R := R) hD hCint
  let C_slt : ℝ := max C_slt1 C_slt2
  have hC_slt : 0 < C_slt := lt_max_of_lt_left hC_slt1
  let vLR : ℝ := QuantumSpin.stretchedExpVelocity D Cvol 1 (1 / 2) 1 (1 / 2) (2 * C_slt)
  have hvLR : 0 < vLR :=
    QuantumSpin.stretchedExpVelocity_pos hCvol.le zero_lt_one (Or.inl (by norm_num)) (by positivity)
  refine ⟨vLR, hvLR, a₀, ha₀, fun n m hn hm α hα => ?_⟩
  let p' : ℝ := (1 - α) / (1 - α / 2)
  have hp'0 : 0 < p' := div_pos (by linarith [hα.2]) (by linarith [hα.2])
  have hp'1 : p' < 1 := (div_lt_one (by linarith [hα.2])).mpr (by linarith [hα.1])
  have hvLR_eq : QuantumSpin.stretchedExpVelocity D Cvol 1 (1 / 2) 1 p' (2 * C_slt) = vLR := by
    dsimp [vLR]
    rw [QuantumSpin.stretchedExpVelocity_def, QuantumSpin.stretchedExpVelocity_def]
    simp only [hp'1, show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte,
      show 2 * (1 / 2 : ℝ) / 1 = 1 by norm_num, Real.one_rpow]
  obtain ⟨C, hC, c, hc, hmain⟩ :=
    response_theory_weakly_interacting_with_growth
      hD hq hCint hCswitch ha₀ hC₁ hC₂ hC₃ hYar n m hn hm hα zero_lt_two
      (fun η t => Real.exp (vLR * (1 + t) / η))
      (fun η hη t ht => Real.one_le_exp_iff.mpr
        (div_nonneg (mul_nonneg hvLR.le (by linarith)) hη.1.le))
  refine ⟨C, hC, c, hc, ?_⟩
  intro Λ _ hΛ sys v hv_herm hv_norm H₀ V β hβ X hXconn A
  obtain ⟨σ, hσ_kubo, hσ_bound⟩ := hmain Λ hΛ sys v hv_herm hv_norm
    (fun ε hε f hf η hη Y _ B r t hr ht => by
      have hη_in : η ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (pow_pos hε.1 m) hη.1,
          hη.2.trans (Real.rpow_le_one hε.1.le hε.2.le (by positivity))⟩
      have htail := heisenbergEvolution_stretchedExp_tail_bound
        (b' := 1 / 2) (b := 1) (p := 1)
        hCvol.le zero_lt_one (by norm_num) hp'0 hp'1.le le_rfl (Or.inl hp'1) hC_slt
        (latticeInducedGraph Λ) hΛ (hvol_lat Λ hΛ)
        sys.interaction (rangeRBulkInteraction v hv_herm)
        ((hslt_sys Λ hΛ sys).trans (le_max_left _ _))
        ((hslt_v Λ hΛ v hv_herm hv_norm).trans (le_max_right _ _))
        ⟨hε.1, hε.2.le⟩ hη_in hf Y B hr ht
      rw [hvLR_eq, ← rangeRBulkHamiltonian_def] at htail
      exact htail)
    β hβ X hXconn A
  refine ⟨σ, hσ_kubo, fun ε hε f hf η hη ρ hρ t ht => ?_⟩
  have hexp_eq : Real.exp (vLR * (1 + t) / η) * (ε ^ (n + 1))⁻¹ =
      Real.exp (vLR * (1 + t) / η - ((n + 1 : ℕ) : ℝ) * Real.log ε) := by
    rw [sub_eq_add_neg, Real.exp_add,
      show -(((n + 1 : ℕ) : ℝ) * Real.log ε) = ((n + 1 : ℕ) : ℝ) * (-Real.log ε) by ring,
      ← Real.log_inv, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hε.1), inv_pow]
  simpa only [hexp_eq] using hσ_bound ε hε f hf η hη ρ hρ t ht

/-- Conditional-expectation localization tail derived from a Lieb–Robinson commutator bound via
Haar-unitary twirling (`\cite[Lemma A.6(e)]{HW2024}`). -/
private lemma condExp_tail_of_commutator_bound {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph Λ)
    {C_tail b' p' : ℝ} (hC_tail : 0 ≤ C_tail) (hb' : 0 ≤ b') (hp' : 0 ≤ p')
    {X : Finset Λ} (hXconn : IsConnectedSubgraph G X)
    (A : LocalAlg S X) (O : LocalAlg S (Finset.univ : Finset Λ))
    (hcomm : ∀ {Y : Finset Λ} (hY : Y ⊆ Finset.univ), Disjoint X Y →
      ∀ (B : LocalAlg S Y),
        ‖comm O (localEmbed hY B)‖ ≤ C_tail * ‖A‖ * ‖B‖ * (X.card : ℝ) *
          stretchedExp b' p' (setDist G X Y))
    {r : ℝ} (hr : 0 < r) :
    ‖(1 - condExp (Finset.subset_univ (fattening G X r))) O‖ ≤
      C_tail * ‖A‖ * (X.card : ℝ) * stretchedExp b' p' r := by
  let Xr := fattening G X r
  let Y := Finset.univ \ Xr
  rw [LinearMap.sub_apply, one_apply_eq_self]
  by_cases hY_empty : Y = ∅
  · have hXr_univ : Xr = Finset.univ :=
      Finset.Subset.antisymm (Finset.subset_univ _)
        (Finset.sdiff_eq_empty_iff_subset.mp hY_empty)
    have hcongr : ∀ {A₁ B₁ : Finset Λ} (hAB : A₁ = B₁) (hA : A₁ ⊆ Finset.univ)
        (hB : B₁ ⊆ Finset.univ), condExp hA O = condExp hB O := fun hAB _ _ => by subst hAB; rfl
    rw [hcongr hXr_univ (Finset.subset_univ Xr) (subset_refl (Finset.univ : Finset Λ)),
      condExp_apply, TauCeti.QuantumSpin.expectation_self,
      TauCeti.QuantumSpin.inclusion_self, StarAlgHom.coe_id, id_eq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_tail (norm_nonneg A)) (Nat.cast_nonneg _))
      (QuantumSpin.stretchedExp_pos b' p' r).le
  · have hY_ne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY_empty
    have hX_ne : X.Nonempty := by obtain ⟨⟨x₀, hx₀⟩⟩ := hXconn.nonempty; exact ⟨x₀, hx₀⟩
    have hdisjXY : Disjoint X Y :=
      Finset.disjoint_of_subset_left (QuantumSpin.subset_fattening G hr.le)
        disjoint_sdiff_self_right
    have hchi_le : stretchedExp b' p' (setDist G X Y) ≤ stretchedExp b' p' r :=
      QuantumSpin.stretchedExp_anti hb' hp' hr.le
        (QuantumSpin.le_setDist_sdiff_fattening G hX_ne hY_ne)
    rw [condExp_apply]
    refine QuantumSpin.l2_opNorm_sub_inclusion_expectation_le (Finset.subset_univ Xr) O fun U => ?_
    have hcomm_U := hcomm (Finset.subset_univ Y) hdisjXY (U : Matrix (Y → S) (Y → S) ℂ)
    rw [comm_def] at hcomm_U
    have hU_le : ‖(U : Matrix (Y → S) (Y → S) ℂ)‖ ≤ 1 := QuantumSpin.l2_opNorm_unitary_le_one U
    exact hcomm_U.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hU_le (mul_nonneg hC_tail (norm_nonneg A))).trans_eq
          (mul_one _))
        (Nat.cast_nonneg _)))
      (QuantumSpin.stretchedExp_pos b' p' _).le |>.trans
      (mul_le_mul_of_nonneg_left hchi_le
        (mul_nonneg (mul_nonneg hC_tail (norm_nonneg A)) (Nat.cast_nonneg _))))

/-- **Remark 1.2 (`\label{rmk:slow}`, Effect of slower transport)**:
whenever the Heisenberg dynamics `heisenbergEvolution H₀ V ε η f` satisfies a stronger
Lieb–Robinson commutator bound with growth factor `fLR((1 + t) / η)` in place of
`exp(vLR (1 + t) / η)`, the low-temperature response bound `\eqref{eq:linearresponseintro}` holds
with `exp(vLR (1 + t) / η)` replaced by `fLR((1 + t) / η)`. -/
theorem response_theory_slow_transport
    {D q R : ℕ} [Nonempty (Fin q)] {Cint Cswitch : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 < Cint) (hCswitch : 0 < Cswitch) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (C_slow : ℝ), 0 < C_slow →
          ∀ (fLR : ℝ → ℝ), (∀ s : ℝ, 0 ≤ s → 1 ≤ fLR s) →
            ∃ C > 0, ∃ c > 0,
              ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
                IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
                ∀ (sys : WeaklyInteractingSystem D q R Cint a Λ)
                  (v : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
                  (hv_herm : ∀ x : Λ, (v x).IsHermitian),
                  (∀ x : Λ, ‖v x‖ ≤ Cint) →
                  let H₀ := sys.interaction.localHamiltonian Finset.univ
                  let V := rangeRBulkHamiltonian v hv_herm
                  (∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
                    ∀ (f : ℝ → ℝ),
                      IsSwitchingFunction f
                        (Nat.ceil ((m : ℝ) * ((n : ℝ) + 2 * (D : ℝ) + 1))) Cswitch →
                      ∀ (η : ℝ), η ∈ Set.Icc (ε ^ m) (ε ^ ((1 : ℝ) / (m : ℝ))) →
                        ∀ {X Y : Finset Λ} (hX : X ⊆ Finset.univ) (hY : Y ⊆ Finset.univ),
                          Disjoint X Y →
                          ∀ (A : LocalAlg (Fin q) X) (B : LocalAlg (Fin q) Y) (t : ℝ), 0 ≤ t →
                            ‖comm (heisenbergEvolution H₀ V ε η f t (-1) (localEmbed hX A))
                                (localEmbed hY B)‖ ≤
                              C_slow * ‖A‖ * ‖B‖ * (X.card : ℝ) * fLR ((1 + t) / η) *
                                stretchedExp (1 / 2) ((1 - α) / (1 - α / 2))
                                  (setDist (latticeInducedGraph Λ) X Y)) →
                  LowTempResponseBound Cint Cswitch n m α a C c
                    (fun η t => fLR ((1 + t) / η)) Λ sys v hv_herm := by
  obtain ⟨a₀, ha₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, hYar⟩ :=
    rapid_ground_state_convergence hD hq hR hCint
  refine ⟨a₀, ha₀, fun n m hn hm α hα C_slow hC_slow fLR hfLR => ?_⟩
  have hp'0 : 0 < (1 - α) / (1 - α / 2) := div_pos (by linarith [hα.2]) (by linarith [hα.2])
  obtain ⟨C, hC, c, hc, hmain⟩ :=
    response_theory_weakly_interacting_with_growth
      hD hq hCint hCswitch ha₀ hC₁ hC₂ hC₃ hYar n m hn hm hα hC_slow
      (fun η t => fLR ((1 + t) / η))
      (fun η hη t ht => hfLR ((1 + t) / η) (div_nonneg (by linarith) hη.1.le))
  refine ⟨C, hC, c, hc, ?_⟩
  intro Λ _ hΛ sys v hv_herm hv_norm H₀ V hSlowLR
  refine hmain Λ hΛ sys v hv_herm hv_norm fun ε hε f hf η hη Y hYconn B r t hr ht => ?_
  have hη_pos : 0 < η := lt_of_lt_of_le (pow_pos hε.1 m) hη.1
  have hfLR_nn : 0 ≤ C_slow * fLR ((1 + t) / η) :=
    mul_nonneg hC_slow.le (zero_le_one.trans (hfLR _ (div_nonneg (by linarith) hη_pos.le)))
  exact (condExp_tail_of_commutator_bound (latticeInducedGraph Λ)
    (b' := 1 / 2) (p' := (1 - α) / (1 - α / 2))
    hfLR_nn (by norm_num) hp'0.le hYconn B
    (heisenbergEvolution H₀ V ε η f t (-1) (localEmbed (Finset.subset_univ Y) B))
    (fun {Z} hZ hdisj C_op =>
      (hSlowLR ε hε f hf η hη (Finset.subset_univ Y) hZ hdisj B C_op t ht).trans_eq (by ring))
    hr).trans_eq (by ring)

end MainTheorem

/-! ### 5. Unconditional Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-vacuity witness for `IsSwitchingFunction` at every derivative order `k : ℕ`,
realized by `smoothSwitch`. -/
theorem exists_isSwitchingFunction_witness (k : ℕ) :
    ∃ Cswitch > 0, IsSwitchingFunction smoothSwitch k Cswitch :=
  exists_isSwitchingFunction k

/-- Unconditional non-vacuity witness for `IsFilterFunction` at every spectral gap `g > 0`,
realized by the even normalized Ingham filter `Fourier.inghamFilter g`. -/
theorem exists_isFilterFunction_witness {g : ℝ} (hg : 0 < g) :
    ∃ w : ℝ → ℝ, IsFilterFunction w g ∧ ∀ t : ℝ, w (-t) = w t :=
  exists_isFilterFunction hg

/-- Non-degenerate concrete two-site spin-`1/2` witness jointly inhabiting all hypotheses of
Theorem 3.1 (`response_theory_all_orders`). -/
theorem exists_response_theory_all_orders_joint_witness :
    ∃ (Cswitch : ℝ) (w : ℝ → ℝ) (G : SimpleGraph (Fin 2))
      (Φ₀ ΦV : TauCeti.QuantumSpin.Interaction ℂ (Fin 2) (Fin 2))
      (fCONV zeCONV : ℝ → ℝ)
      (X : Finset (Fin 2)) (A : LocalAlg (Fin 2) X)
      (ρ : ℝ → LocalAlg (Fin 2) (Finset.univ : Finset (Fin 2))),
      0 < Cswitch ∧
      IsFilterFunction w 1 ∧
      (∀ t : ℝ, w (-t) = w t) ∧
      G.Connected ∧
      IsVolumeGrowthGraph G 1 2 ∧
      Φ₀ {0} ≠ 0 ∧
      ΦV {0} ≠ 0 ∧
      sltNorm G 1 1 Φ₀ ≤ 1 ∧
      sltNorm G 1 1 ΦV ≤ 1 ∧
      HasUniqueGappedGroundState
        (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) 1 ∧
      HasConvergingGibbsState G
        (Φ₀.localHamiltonian Finset.univ)
        (Φ₀.isHermitian_localHamiltonian Finset.univ) fCONV zeCONV 0 ∧
      IsConnectedSubgraph G X ∧
      A ≠ 0 ∧
      IsSwitchingFunction smoothSwitch
        (Nat.ceil ((1 : ℝ) * ((1 : ℝ) + 1 + 2 * (1 : ℝ) / 1))) Cswitch ∧
      ((1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) ∈ Set.Icc ((1 / 2 : ℝ) ^ (1 : ℕ)) ((1 / 2 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)))) ∧
      IsAdiabaticEvolution
        (Φ₀.localHamiltonian Finset.univ) (ΦV.localHamiltonian Finset.univ)
        (1 / 2) (1 / 2) smoothSwitch
        (gibbsDensityMatrix (Φ₀.localHamiltonian Finset.univ) 1) ρ := by
  obtain ⟨Cswitch, hCswitch, hf_switch⟩ :=
    exists_isSwitchingFunction (Nat.ceil ((1 : ℝ) * ((1 : ℝ) + 1 + 2 * (1 : ℝ) / 1)))
  obtain ⟨w, hw, hw_even⟩ := exists_isFilterFunction zero_lt_one
  obtain ⟨G, Φ₀, ΦV, hG, hvol_qs, hΦ₀_ne, hΦV_ne, hslt₀_qs, hsltV_qs, hUGGS_qs⟩ :=
    QuantumSpin.exists_nontrivial_neass_groundState_input
  let H₀ := Φ₀.localHamiltonian Finset.univ
  let V := ΦV.localHamiltonian Finset.univ
  let hH₀ := Φ₀.isHermitian_localHamiltonian Finset.univ
  have hCONV : HasConvergingGibbsState G H₀ hH₀ (fun _ => 6) (fun β => Real.exp (-1 * β)) 0 := by
    refine ⟨fun _ _ => by norm_num, fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ h => Real.exp_le_exp.mpr (by linarith),
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id),
      le_rfl, fun Y hY _ B β hβ => ?_⟩
    have hcard4 : Fintype.card (↥(Finset.univ : Finset (Fin 2)) → Fin 2) = 4 := by decide
    have hraw := norm_gibbsDensity_sub_groundStateProj_le hH₀ zero_lt_one (by omega)
      (((QuantumSpin.hasUniqueGappedGroundState_def H₀ hH₀ 1).mp hUGGS_qs).2 (by omega))
      hβ (localEmbed hY B)
    rw [hcard4] at hraw
    have h6 : 2 * (((4 : ℕ) : ℝ) - 1) = 6 := by norm_num
    rw [h6] at hraw
    refine hraw.trans ((mul_le_mul_of_nonneg_right (norm_localEmbed_le hY B)
      (by positivity)).trans_eq (by dsimp only; ring))
  have hXconn : IsConnectedSubgraph G ({0} : Finset (Fin 2)) :=
    { preconnected := fun a b => by
        have ha : a = ⟨0, Finset.mem_singleton_self 0⟩ :=
          Subtype.ext (Finset.mem_singleton.mp a.2)
        have hb : b = ⟨0, Finset.mem_singleton_self 0⟩ :=
          Subtype.ext (Finset.mem_singleton.mp b.2)
        rw [ha, hb]
      nonempty := ⟨⟨0, Finset.mem_singleton_self 0⟩⟩ }
  let ρ := adiabaticEvolution H₀ V (1 / 2) (1 / 2) smoothSwitch (gibbsDensityMatrix H₀ 1)
  have hf_sw := (QuantumSpin.isSwitchingFunction_def _ _ _).mp hf_switch
  have hρ : IsAdiabaticEvolution H₀ V (1 / 2) (1 / 2) smoothSwitch (gibbsDensityMatrix H₀ 1) ρ :=
    isAdiabaticEvolution_adiabaticEvolution hH₀ (ΦV.isHermitian_localHamiltonian Finset.univ)
      (ε := 1 / 2) (η := 1 / 2) (by norm_num) hf_sw.1.continuous hf_sw.2.2.1
      (commute_gibbsDensityMatrix hH₀ 1)
  refine ⟨Cswitch, w, G, Φ₀, ΦV, (fun _ => 6), (fun β => Real.exp (-1 * β)), {0}, 1, ρ,
    hCswitch, hw, hw_even, hG, hvol_qs, hΦ₀_ne, hΦV_ne,
    hslt₀_qs, hsltV_qs, hUGGS_qs, hCONV, hXconn, one_ne_zero, hf_switch,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hρ⟩

/-- Non-degenerate concrete interacting witness jointly inhabiting all hypotheses of Theorem 1.1
(`response_theory_low_temperature`) at `D = 1`, `q = 2`, `R = 1`, `Cint = 1` for every
`a ∈ (0, 1)`. -/
theorem exists_response_theory_low_temperature_joint_witness {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Cswitch : ℝ) (Λ : Finset (Fin 1 → ℤ)) (_inst : Nonempty Λ) (x₀ : Λ)
      (sys : WeaklyInteractingSystem 1 2 1 1 a Λ)
      (v : ∀ x : Λ, LocalAlg (Fin 2) (graphBall (latticeInducedGraph Λ) ((1 : ℕ) : ℝ) x))
      (hv_herm : ∀ x : Λ, (v x).IsHermitian)
      (X : Finset Λ) (A : LocalAlg (Fin 2) X)
      (ρ : ℝ → LocalAlg (Fin 2) (Finset.univ : Finset Λ)),
      0 < Cswitch ∧
      IsConnectedSubgraph (SimpleGraph.intLatticeGraph 1) Λ ∧
      sys.j x₀ ≠ 0 ∧
      v x₀ ≠ 0 ∧
      (∀ x : Λ, ‖v x‖ ≤ 1) ∧
      IsConnectedSubgraph (latticeInducedGraph Λ) X ∧
      A ≠ 0 ∧
      IsSwitchingFunction smoothSwitch
        (Nat.ceil ((1 : ℝ) * ((1 : ℝ) + 2 * (1 : ℝ) + 1))) Cswitch ∧
      ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((1 / 2 : ℝ) ∈ Set.Icc ((1 / 2 : ℝ) ^ (1 : ℕ)) ((1 / 2 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)))) ∧
      IsAdiabaticEvolution
        (sys.interaction.localHamiltonian Finset.univ)
        (rangeRBulkHamiltonian (R := 1) v hv_herm)
        (1 / 2) (1 / 2) smoothSwitch
        (gibbsDensityMatrix (sys.interaction.localHamiltonian Finset.univ) 1) ρ := by
  obtain ⟨Cswitch, hCswitch, hf_switch⟩ :=
    exists_isSwitchingFunction (Nat.ceil ((1 : ℝ) * ((1 : ℝ) + 2 * (1 : ℝ) + 1)))
  obtain ⟨Λ, x₀, hΛ, _, _, sys, hj_ne⟩ :=
    exists_nontrivial_weaklyInteractingSystem (D := 1) (q := 2) (R := 1) (Cint := 1)
      le_rfl le_rfl le_rfl le_rfl ha
  let _ : Nonempty Λ := ⟨x₀⟩
  let v : ∀ x : Λ, LocalAlg (Fin 2) (graphBall (latticeInducedGraph Λ) ((1 : ℕ) : ℝ) x) :=
    fun _ => 1
  have hv_herm : ∀ x : Λ, (v x).IsHermitian := fun _ => Matrix.isHermitian_one
  have hXconn : IsConnectedSubgraph (latticeInducedGraph Λ) ({x₀} : Finset Λ) :=
    { preconnected := fun a b => by
        have ha : a = ⟨x₀, Finset.mem_singleton_self x₀⟩ :=
          Subtype.ext (Finset.mem_singleton.mp a.2)
        have hb : b = ⟨x₀, Finset.mem_singleton_self x₀⟩ :=
          Subtype.ext (Finset.mem_singleton.mp b.2)
        rw [ha, hb]
      nonempty := ⟨⟨x₀, Finset.mem_singleton_self x₀⟩⟩ }
  let H₀ := sys.interaction.localHamiltonian Finset.univ
  let V := rangeRBulkHamiltonian (R := 1) v hv_herm
  have hH₀_herm : H₀.IsHermitian := sys.interaction.isHermitian_localHamiltonian Finset.univ
  have hV_herm : V.IsHermitian :=
    (rangeRBulkInteraction (R := 1) v hv_herm).isHermitian_localHamiltonian Finset.univ
  have hcomm_ρ₀ : H₀ * gibbsDensityMatrix H₀ 1 = gibbsDensityMatrix H₀ 1 * H₀ :=
    commute_gibbsDensityMatrix hH₀_herm 1
  have hf_sw := (QuantumSpin.isSwitchingFunction_def _ _ _).mp hf_switch
  have hρ := isAdiabaticEvolution_adiabaticEvolution
    hH₀_herm hV_herm (ε := 1 / 2) (η := 1 / 2) (by norm_num)
    hf_sw.1.continuous hf_sw.2.2.1 hcomm_ρ₀
  have hpow_le1 : ((1 / 2 : ℝ) ^ (1 : ℕ)) ≤ (1 / 2 : ℝ) := by norm_num
  have hle_pow1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) := by norm_num
  refine ⟨Cswitch, Λ, ⟨x₀⟩, x₀, sys, v, hv_herm, {x₀}, 1,
    adiabaticEvolution H₀ V (1 / 2) (1 / 2) smoothSwitch (gibbsDensityMatrix H₀ 1),
    hCswitch, hΛ, hj_ne, one_ne_zero, fun _ => Matrix.l2_opNorm_one_le, hXconn, one_ne_zero,
    hf_switch, ⟨by norm_num, by norm_num⟩, ⟨hpow_le1, hle_pow1⟩, hρ⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_25249
