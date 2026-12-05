module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09991.Defs
public import Papers.arxiv_2605_09991.ImplicitBias
public import Papers.arxiv_2605_09991.IntraRot
public import Papers.arxiv_2605_09991.IntraSignum
public import Papers.arxiv_2605_09991.InterConnectivity
public import Papers.arxiv_2605_09991.FiniteWidth
public import Papers.arxiv_2605_09991.FiniteWidthSeparation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Benchmarks (`arXiv:2605.09991v1`)

Machine-checked genuine-carrier counterexamples for the three statement discrepancies documented
in `README.md#formalization-notes`, together with intended-domain joint satisfiability
witnesses for the large-width intra- and inter-optimizer connectivity theorems of Fangzhao Zhang,
Sungyoon Kim, Erica Zhang, Yiqi Jiang, and Mert Pilanci, *Optimizer-Induced Mode Connectivity: From
AdamW to Muon* (`arXiv:2605.09991v1`), formalized under standard Lean axioms.

## Main declarations

- `erratum_appxprop2_adamW_eps_pos`: genuine two-layer ReLU squared-loss fixed point
  (`n = d = m = 1`, `X = [[1]]`, `y = ![5 / 4]`, `λ = 1`, `η = 1 / 2`, `β₁ = 1 / 4`,
  `β₂ = 1 / 2`, `ε = 1 / 2 > 0`) satisfying all hypotheses of `\label{appxprop2:decoupleweights}`
  while failing KKT stationarity for `adamWBoxNLP`.
- `erratum_prop5_computation_Rop_min`: for every `d ≥ 16` at `L = √d / 2`, `compOpVal d L (h2 d)`
  equals `d ^ (1 / 4)` and is strictly unequal to `d ^ (1 / 4) / √2`.
- `erratum_appxt1_nonstrict_upper_bound`: at `d = 4`, `L = 3 / 2`, `lam_Muon = 1 / 2`
  (`1 / lam_Muon = R_op_2 4 (3 / 2) = 2`), and `lam_AdamW = 1`, the non-strict upper bounds of
  `\label{appxt1:Finitewidth_construction}` hold while component containment, same-optimizer
  permutation connectivity, and cross-optimizer separation all fail.
- `nonvacuity_large_width_disjoint_and_overlap`: concrete `2 × 2` identity dataset `X = 1`,
  `y = ![2, -2]` at width `m = 17` jointly instantiating `thm_inter_connectivity_disjoint`
  (`lam₁ = 4 / 7`), `thm_inter_connectivity_overlap` (`lam₁ = 1 / 2`), and `prop9_nontrivial_l1`.

## Source correspondence

- `neurips_2026.tex`, `\label{appxprop2:decoupleweights}`
  (lines 977–1012), `\label{prop5:computation}` (lines 2228 and 2592),
  `\label{appxt1:Finitewidth_construction}` (lines 2658, 2663, 2681, and 2691), and
  `\label{thm:inter-connectivity}` (lines 592–599 and 1527–1555).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_09991

open Filter Set
open scoped Topology InnerProductSpace Matrix

/-! ### 1. Discrepancy 1: Decoupled AdamW KKT Stationarity for `ε > 0` -/

/-- For `ε > 0`, a convergent trajectory of decoupled AdamW on a realizable two-layer ReLU
squared-loss objective need not converge to a KKT point of `adamWBoxNLP L lam`: at `n = d = m = 1`,
`X = [[1]]`, `y = ![5 / 4]`, `lam = 1`, `η = 1 / 2`, `β₁ = 1 / 4`, `β₂ = 1 / 2`, and `ε = 1 / 2`,
the constant trajectory at `W = [[1 / 2]]`, `α = ![1 / 2]` satisfies exact gradient updates and all
decoupled AdamW recurrence hypotheses, yet is not a KKT point. -/
theorem erratum_appxprop2_adamW_eps_pos :
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let y : Fin 1 → ℝ := fun _ ↦ 5 / 4
    let L : JointEuc (Fin 1) 1 → ℝ := fun θ ↦
      twoLayerSqLoss (twoLayerReLU X (eucToMat (unpackJointW θ)) (unpackJointAlpha θ).ofLp) y
    let θ_star : JointEuc (Fin 1) 1 :=
      packJoint (WithLp.toLp 2 fun _ ↦ 1 / 2) (WithLp.toLp 2 fun _ ↦ 1 / 2)
    let g_vec : JointEuc (Fin 1) 1 :=
      packJoint (WithLp.toLp 2 fun _ ↦ -(1 / 2)) (WithLp.toLp 2 fun _ ↦ -(1 / 2))
    let g_dual : StrongDual ℝ (JointEuc (Fin 1) 1) :=
      InnerProductSpace.toDual ℝ (JointEuc (Fin 1) 1) g_vec
    let β₁ : ℝ := 1 / 4
    let β₂ : ℝ := 1 / 2
    let lam : ℝ := 1
    let η : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let θ : ℕ → JointEuc (Fin 1) 1 := fun _ ↦ θ_star
    let M : ℕ → JointEuc (Fin 1) 1 := fun _ ↦ g_vec
    let V : ℕ → JointEuc (Fin 1) 1 :=
      fun _ ↦ packJoint (WithLp.toLp 2 fun _ ↦ 1 / 4) (WithLp.toLp 2 fun _ ↦ 1 / 4)
    let g : ℕ → JointEuc (Fin 1) 1 := fun _ ↦ g_vec
    TwoLayerRealizable X y 1 ∧
      0 ≤ β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧ 0 < lam ∧ 0 < η ∧ η < 1 / lam ∧ 0 < ε ∧
      (∀ k j, 0 ≤ V k j) ∧
      (∀ k j, M (k + 1) j = β₁ * M k j + (1 - β₁) * g k j) ∧
      (∀ k j, V (k + 1) j = β₂ * V k j + (1 - β₂) * g k j ^ 2) ∧
      (∀ k j, HasFDerivAt L g_dual (θ k) ∧
        g k j = ((InnerProductSpace.toDual ℝ (JointEuc (Fin 1) 1)).symm g_dual) j) ∧
      (∀ k j, θ (k + 1) j =
        θ k j - η * (M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε) + lam * θ k j)) ∧
      Tendsto θ atTop (𝓝 θ_star) ∧
      HasFDerivAt L g_dual θ_star ∧
      ¬ ∃ lamMult : (((Fin 1 × Fin 1) ⊕ Fin 1) × Bool) → ℝ,
        (adamWBoxNLP L lam).IsKKTPoint θ_star Empty.elim lamMult := by
  intro X y L θ_star g_vec g_dual β₁ β₂ lam η ε θ M V g
  have hreal : TwoLayerRealizable X y 1 := by
    rw [twoLayerRealizable_def]
    refine ⟨1, le_rfl, Matrix.of fun _ _ ↦ 1, fun _ ↦ 5 / 4, ?_⟩
    ext i; fin_cases i
    simp [Matrix.mul_apply, X, y, relu_of_nonneg zero_le_one]
  let jW : (Fin 1 × Fin 1) ⊕ Fin 1 := Sum.inl (0, 0)
  let jA : (Fin 1 × Fin 1) ⊕ Fin 1 := Sum.inr 0
  let pW := EuclideanSpace.proj (𝕜 := ℝ) (ι := (Fin 1 × Fin 1) ⊕ Fin 1) jW
  let pA := EuclideanSpace.proj (𝕜 := ℝ) (ι := (Fin 1 × Fin 1) ⊕ Fin 1) jA
  let P : JointEuc (Fin 1) 1 → ℝ := fun z ↦ (1 / 2 : ℝ) * (pW z * pA z - 5 / 4) ^ 2
  have hLP : L =ᶠ[𝓝 θ_star] P := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds θ_star (by norm_num : (0 : ℝ) < 1 / 4))
      fun z hz ↦ ?_
    have hzw : |z jW - θ_star jW| < 1 / 4 := by
      have hle : |z jW - θ_star jW| ≤ ‖z - θ_star‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - θ_star) jW
      exact hle.trans_lt (by simpa [dist_eq_norm] using hz)
    have hw_nn : 0 ≤ z jW := by
      have hst : θ_star jW = 1 / 2 := rfl
      rw [hst] at hzw; linarith [(abs_lt.mp hzw).1]
    dsimp only [L, P, pW, pA]
    rw [twoLayerSqLoss_def, Fin.sum_univ_one]
    simp [Matrix.mul_apply, X, y, jW, jA, relu_of_nonneg hw_nn]
  have hP_fderiv : HasFDerivAt P g_dual θ_star := by
    have hprod : HasFDerivAt (fun z ↦ pW z * pA z - 5 / 4)
        (pW θ_star • pA + pA θ_star • pW) θ_star :=
      ((pW.hasFDerivAt (x := θ_star)).mul (pA.hasFDerivAt (x := θ_star))).sub_const (5 / 4 : ℝ)
    have hsq : HasFDerivAt (fun z ↦ (pW z * pA z - 5 / 4) ^ 2)
        (((2 : ℝ) * (pW θ_star * pA θ_star - 5 / 4)) • (pW θ_star • pA + pA θ_star • pW))
        θ_star := by
      simpa [sq] using hprod.pow 2
    have hP0 := hsq.const_mul (1 / 2 : ℝ)
    refine hP0.congr_fderiv ?_
    ext v
    change (1 / 2 : ℝ) * ((2 : ℝ) * (θ_star jW * θ_star jA - 5 / 4) *
        (θ_star jW * v jA + θ_star jA * v jW)) = g_dual v
    have hgv : g_dual v = ∑ j : (Fin 1 × Fin 1) ⊕ Fin 1, g_vec j * v j := by
      change ⟪g_vec, v⟫_ℝ = _
      simp [PiLp.inner_apply, mul_comm]
    rw [hgv, Fintype.sum_sum_type, Fin.sum_univ_one]
    have hprod_sum : (∑ x : Fin 1 × Fin 1, g_vec (Sum.inl x) * v (Sum.inl x)) =
        g_vec jW * v jW := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    rw [hprod_sum]
    have h1 : θ_star jW = 1 / 2 := rfl
    have h2 : θ_star jA = 1 / 2 := rfl
    have hg1 : g_vec jW = -(1 / 2) := rfl
    have hg2 : g_vec jA = -(1 / 2) := rfl
    change _ = g_vec jW * v jW + g_vec jA * v jA
    rw [h1, h2, hg1, hg2]; ring
  have hL_fderiv : HasFDerivAt L g_dual θ_star := hP_fderiv.congr_of_eventuallyEq hLP
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hreal, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_, tendsto_const_nhds, hL_fderiv, ?_⟩
  · rintro k (⟨i, j⟩ | j) <;> simp [V]
  · rintro k (⟨i, j⟩ | j) <;>
      [change (- (1 / 2) : ℝ) = (1 / 4) * (-(1 / 2)) + (1 - 1 / 4) * (-(1 / 2));
       change (- (1 / 2) : ℝ) = (1 / 4) * (-(1 / 2)) + (1 - 1 / 4) * (-(1 / 2))] <;> norm_num
  · rintro k (⟨i, j⟩ | j) <;>
      [change (1 / 4 : ℝ) = (1 / 2) * (1 / 4) + (1 - 1 / 2) * (-(1 / 2)) ^ 2;
       change (1 / 4 : ℝ) = (1 / 2) * (1 / 4) + (1 - 1 / 2) * (-(1 / 2)) ^ 2] <;> norm_num
  · intro k j
    exact ⟨hL_fderiv, by rw [(InnerProductSpace.toDual ℝ (JointEuc (Fin 1) 1)).symm_apply_apply]⟩
  · rintro k (⟨i, j⟩ | j) <;>
      [change (1 / 2 : ℝ) =
        1 / 2 - (1 / 2) * (-(1 / 2) / (Real.sqrt (1 / 4) + 1 / 2) + 1 * (1 / 2));
       change (1 / 2 : ℝ) =
        1 / 2 - (1 / 2) * (-(1 / 2) / (Real.sqrt (1 / 4) + 1 / 2) + 1 * (1 / 2))]
      <;> rw [hsqrt] <;> norm_num
  · rintro ⟨lamMult, hkkt⟩
    rcases ((adamWBoxNLP L lam).isKKTPoint_iff θ_star Empty.elim lamMult).mp hkkt with
      ⟨_, _, hcomp, hstat⟩
    have hmult_zero : ∀ jb : ((Fin 1 × Fin 1) ⊕ Fin 1) × Bool, lamMult jb = 0 := by
      rintro ⟨j, (_ | _)⟩
      · have hc := hcomp (j, false)
        have hineq : (adamWBoxNLP L lam).ineqCon (j, false) θ_star = 3 / 2 := by
          rcases j with ⟨_, _⟩ | _ <;>
            change (1 : ℝ) / 1 + 1 / 2 = 3 / 2 <;> norm_num
        rw [hineq] at hc; linarith
      · have hc := hcomp (j, true)
        have hineq : (adamWBoxNLP L lam).ineqCon (j, true) θ_star = 1 / 2 := by
          rcases j with ⟨_, _⟩ | _ <;>
            change (1 : ℝ) / 1 - 1 / 2 = 1 / 2 <;> norm_num
        rw [hineq] at hc; linarith
    rw [show (adamWBoxNLP L lam).obj = L from rfl, hL_fderiv.fderiv] at hstat
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hmult_zero, zero_smul,
      Finset.sum_const_zero] at hstat
    have hev := ContinuousLinearMap.ext_iff.mp hstat (packJoint (WithLp.toLp 2 fun _ ↦ 1) 0)
    have hgv : g_dual (packJoint (WithLp.toLp 2 fun _ ↦ 1) 0) = -(1 / 2) := by
      change ⟪g_vec, packJoint (WithLp.toLp 2 fun _ ↦ 1) 0⟫_ℝ = -(1 / 2)
      rw [inner_joint_eq_add]
      simp [g_vec, PiLp.inner_apply]
    rw [hgv, zero_apply] at hev
    norm_num at hev

/-! ### 2. Discrepancy 2: Asymptotic Value of `R_op(C_{h_2 | -h_2})` at `L = √d / 2` -/

/-- For every `d ≥ 16` at `L = √d / 2`, the minimum operator-norm value `compOpVal d L (h2 d)`
equals `d ^ (1 / 4)` and does not equal `d ^ (1 / 4) / √2`. -/
theorem erratum_prop5_computation_Rop_min {d : ℕ} (hd : 16 ≤ d) :
    let L : ℝ := Real.sqrt d / 2
    compOpVal d L (h2 d) = (d : ℝ) ^ (1 / 4 : ℝ) ∧
      compOpVal d L (h2 d) ≠ (d : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by
  intro L
  have hd2 : 2 ≤ d := by omega
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt4 : 4 ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hL1 : 1 < L := by dsimp [L]; linarith
  have hL2 : L < Real.sqrt d := by dsimp [L]; linarith
  have hmins := prop5_computation_minimizers hd2 hL1 hL2
  have hasymp := prop5_computation_asymptotic hd
  have heq : compOpVal d L (h2 d) = (d : ℝ) ^ (1 / 4 : ℝ) :=
    hmins.2.2.2.2.1.trans (hmins.2.2.2.2.2.2.2.symm.trans hasymp.2.2.1)
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hbad
  have hd_pos : 0 < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_eq_one : Real.sqrt 2 = 1 := by
    have hmul := (eq_div_iff hs2_pos.ne').mp hbad
    nlinarith
  have h2_eq_1 : (2 : ℝ) = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hs2_eq_one
    rw [Real.sq_sqrt zero_le_two, one_pow] at hsq
    exact hsq
  norm_num at h2_eq_1

/-! ### 3. Discrepancy 3: Non-Strict Runner-Up Upper Bounds -/

/-- At `d = 4`, `L = 3 / 2`, `lam_Muon = 1 / 2`, and `lam_AdamW = 1`, all standing hypotheses and
non-strict inequalities `R_op_1 d L ≤ 1 / lam_Muon ≤ R_op_2 d L` and
`R_max_1 d L ≤ 1 / lam_AdamW ≤ R_max_2 d L` hold (`1 / lam_Muon = R_op_2 4 (3 / 2) = 2`), yet
`twoLayerRegSolSet X y opRegNorm lam_Muon` is not contained in
`compSet A y (h2 4) ∪ compSet A y (!h2 4)`, fails intra-optimizer connectivity in `zeroLossSet`
even modulo `swapNeurons`, and intersects `twoLayerRegSolSet X y maxRegNorm lam_AdamW`'s component
with zero loss barrier. -/
theorem erratum_appxt1_nonstrict_upper_bound :
    let d : ℕ := 4
    let L : ℝ := 3 / 2
    let A := A_mat d L
    let X := stackNeg A
    let y := onesVec (Fin d ⊕ Fin d)
    let lam_Muon : ℝ := 1 / 2
    let lam_AdamW : ℝ := 1
    2 ≤ d ∧ 1 < L ∧ L < Real.sqrt d ∧ 0 < lam_Muon ∧ 0 < lam_AdamW ∧
      R_op_1 d L ≤ 1 / lam_Muon ∧ 1 / lam_Muon ≤ R_op_2 d L ∧
      R_max_1 d L ≤ 1 / lam_AdamW ∧ 1 / lam_AdamW ≤ R_max_2 d L ∧
      ¬ (twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon ⊆
        compSet A y (h2 d) ∪ compSet A y (fun i ↦ !(h2 d i))) ∧
      (∃ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
        ∃ b ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
          ¬ JoinedIn (zeroLossSet X y 2) a b ∧
            ¬ JoinedIn (zeroLossSet X y 2) a (swapNeurons b)) ∧
      (∃ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
        ∃ b ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
          JoinedIn (zeroLossSet X y 2) a b) := by
  intro d L A X y lam_Muon lam_AdamW
  have hd : 2 ≤ d := by decide
  have hsqrt4 : Real.sqrt (d : ℝ) = 2 := by
    change Real.sqrt ((4 : ℕ) : ℝ) = 2
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hL1 : 1 < L := by norm_num [L]
  have hL2 : L < Real.sqrt d := by rw [hsqrt4]; norm_num [L]
  have hA : IsUnit A.det := isUnit_det_A_mat d L hd (by norm_num [L])
  have hmins := prop5_computation_minimizers hd hL1 hL2
  have hrun := prop5_computation_runners hd hL1 hL2
  have hop2_eq : R_op_2 d L = 2 := by
    rw [hrun.2]
    have hmin : min (d : ℝ) ((L - (L - 1) / ((d : ℝ) - 1)) ^ 2 + 4 - 3 / ((d : ℝ) - 1)) = 4 := by
      change min ((4 : ℕ) : ℝ)
        ((3 / 2 - (3 / 2 - 1) / (((4 : ℕ) : ℝ) - 1)) ^ 2 + 4 - 3 / (((4 : ℕ) : ℝ) - 1)) = 4
      norm_num
    have h4_rpow : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
      have h4 : (4 : ℝ) = (Real.sqrt 2) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
        norm_num
      conv_lhs => arg 1; rw [h4]
      rw [← Real.rpow_mul (Real.sqrt_nonneg 2)]
      norm_num
    rw [hmin, h4_rpow, Real.mul_self_sqrt zero_le_two]
  have hop1_le : R_op_1 d L ≤ 1 / lam_Muon := by
    rw [hmins.2.2.2.2.2.2.2, show (1 : ℝ) / lam_Muon = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num [lam_Muon]]
    exact Real.sqrt_le_sqrt (by norm_num [L])
  have hmax2_ge : 1 / lam_AdamW ≤ R_max_2 d L := by
    rw [hrun.1]; simp only [show d ≠ 2 by decide, ↓reduceIte]
    rw [show (1 : ℝ) / lam_AdamW = Real.sqrt 1 by norm_num [lam_AdamW]]
    refine Real.sqrt_le_sqrt (le_min (by norm_num [L]) ?_)
    change (1 : ℝ) ≤ 1 + max (3 / 2 - 1) 1 / (((4 : ℕ) : ℝ) - 1)
    norm_num
  have hcc := appxp2_connectedComponentChar A hA y fun _ ↦ one_pos
  have hB_h1 : B_mat d L *ᵥ signedVec (h1 d) = onesVec (Fin d) := by
    ext i
    have hi := prop4_formula_Rinf A (h1 d)
    rw [inv_A_mat_eq_B_mat d L hd (by norm_num [L])] at hi
    fin_cases i <;> simp [B_mat_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct, d, L] <;> ring
  let s2 := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr zero_lt_two
  let W₁ : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then s2⁻¹ else -s2⁻¹
  let α₁ : Fin 2 → ℝ := fun _ ↦ s2
  have hcomp₁ : (W₁, α₁) ∈ compSet A y (h1 d) := by
    rw [mem_compSet_iff, inv_A_mat_eq_B_mat d L hd (by norm_num [L]), signedTarget_onesVec,
      signedTarget_onesVec, signedVec_not, Matrix.mulVec_neg, hB_h1]
    exact ⟨hs2_pos, hs2_pos, by ext i; simp [W₁, α₁], by ext i; simp [W₁, α₁]⟩
  have hzl₁ : (W₁, α₁) ∈ zeroLossSet X y 2 :=
    hcc.1.symm.subset (mem_iUnion.mpr ⟨h1 d, hcomp₁⟩)
  have hmem₁_op : (W₁, α₁) ∈ twoLayerRegSolSet X y opRegNorm lam_Muon := by
    rw [mem_twoLayerRegSolSet_iff]
    refine ⟨mem_zeroLossSet_iff.mp hzl₁, ?_⟩
    rw [opRegNorm_apply, show (1 : ℝ) / lam_Muon = 2 by norm_num [lam_Muon]]
    refine max_le ?_ ?_
    · refine matOpNorm_le_of_mulVec_bound zero_le_two fun x ↦
        le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_two (vecTwoNorm_nonneg x)) ?_
      rw [vecTwoNorm_sq_eq_sum, mul_pow, vecTwoNorm_sq_eq_sum, Fin.sum_univ_four, Fin.sum_univ_two]
      have hrow : ∀ i : Fin d, (W₁ *ᵥ x) i ^ 2 = (1 / 2 : ℝ) * (x 0 - x 1) ^ 2 := fun i ↦ by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp only [W₁, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
        rw [show s2⁻¹ * x 0 + -s2⁻¹ * x 1 = s2⁻¹ * (x 0 - x 1) by ring, mul_pow, inv_pow,
          Real.sq_sqrt zero_le_two]; ring
      simp only [hrow]; nlinarith [sq_nonneg (x 0 + x 1)]
    · refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
      rw [vecTwoNorm_sq_eq_sum, Fin.sum_univ_two]
      simp [α₁, s2, Real.sq_sqrt zero_le_two]; norm_num
  let c3 := Real.sqrt L
  have hc3_pos : 0 < c3 := Real.sqrt_pos.mpr (by norm_num [L])
  let v₂ := B_mat d L *ᵥ signedVec (h2 d)
  have hv₂ : ∀ i : Fin d, v₂ i = if i.1 = 0 then L else 0 := fun i ↦ by
    fin_cases i <;> simp [v₂, B_mat_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct, d, L] <;>
      ring
  let W₂ : Matrix (Fin d) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then c3⁻¹ * v₂ i else c3⁻¹ * (-v₂ i)
  let α₂ : Fin 2 → ℝ := fun _ ↦ c3
  have hcomp₂ : (W₂, α₂) ∈ compSet A y (h2 d) := by
    rw [mem_compSet_iff, inv_A_mat_eq_B_mat d L hd (by norm_num [L]), signedTarget_onesVec,
      signedTarget_onesVec, signedVec_not, Matrix.mulVec_neg]
    exact ⟨hc3_pos, hc3_pos,
      by ext i; simp [W₂, α₂, v₂],
      by ext i; simp [W₂, α₂, v₂]⟩
  have hzl₂ : (W₂, α₂) ∈ zeroLossSet X y 2 :=
    hcc.1.symm.subset (mem_iUnion.mpr ⟨h2 d, hcomp₂⟩)
  have hmem₂_op : (W₂, α₂) ∈ twoLayerRegSolSet X y opRegNorm lam_Muon := by
    rw [mem_twoLayerRegSolSet_iff]
    refine ⟨mem_zeroLossSet_iff.mp hzl₂, ?_⟩
    rw [opRegNorm_apply, show (1 : ℝ) / lam_Muon = 2 by norm_num [lam_Muon]]
    refine max_le ?_ ?_
    · refine matOpNorm_le_of_mulVec_bound zero_le_two fun x ↦
        le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_two (vecTwoNorm_nonneg x)) ?_
      have hrow : ∀ i : Fin d, (W₂ *ᵥ x) i ^ 2 =
          if i.1 = 0 then L * (x 0 - x 1) ^ 2 else 0 := fun i ↦ by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp only [W₂, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, hv₂ i]
        split_ifs with hi
        · have hcv : c3⁻¹ * L = c3 := (inv_mul_eq_iff_eq_mul₀ hc3_pos.ne').mpr
            (Real.mul_self_sqrt (by norm_num [L])).symm
          rw [show c3⁻¹ * L * x 0 + c3⁻¹ * -L * x 1 = c3 * (x 0 - x 1) by
            linear_combination (x 0 - x 1) * hcv, mul_pow, Real.sq_sqrt (by norm_num [L])]
        · ring
      have hsum_row : ∑ i : Fin d, (W₂ *ᵥ x) i ^ 2 = L * (x 0 - x 1) ^ 2 := by
        change ∑ i : Fin 4, (W₂ *ᵥ x) i ^ 2 = L * (x 0 - x 1) ^ 2
        rw [Fin.sum_univ_four]
        simp only [hrow]
        change (if (0 : ℕ) = 0 then L * (x 0 - x 1) ^ 2 else 0) +
          (if (1 : ℕ) = 0 then L * (x 0 - x 1) ^ 2 else 0) +
          (if (2 : ℕ) = 0 then L * (x 0 - x 1) ^ 2 else 0) +
          (if (3 : ℕ) = 0 then L * (x 0 - x 1) ^ 2 else 0) = L * (x 0 - x 1) ^ 2
        norm_num
      rw [vecTwoNorm_sq_eq_sum, mul_pow, vecTwoNorm_sq_eq_sum, hsum_row, Fin.sum_univ_two]
      dsimp only [L]; nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
    · refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
      rw [vecTwoNorm_sq_eq_sum, Fin.sum_univ_two]
      simp only [α₂, c3, Real.sq_sqrt (by norm_num [L] : (0 : ℝ) ≤ L)]
      norm_num [L]
  let W₀ : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let α₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hcomp₀ : (W₀, α₀) ∈ compSet A y (h1 d) := by
    rw [mem_compSet_iff, inv_A_mat_eq_B_mat d L hd (by norm_num [L]), signedTarget_onesVec,
      signedTarget_onesVec, signedVec_not, Matrix.mulVec_neg, hB_h1]
    exact ⟨one_pos, one_pos, by ext i; simp [W₀, α₀], by ext i; simp [W₀, α₀]⟩
  have hzl₀ : (W₀, α₀) ∈ zeroLossSet X y 2 :=
    hcc.1.symm.subset (mem_iUnion.mpr ⟨h1 d, hcomp₀⟩)
  have hmem₀_max : (W₀, α₀) ∈ twoLayerRegSolSet X y maxRegNorm lam_AdamW := by
    rw [mem_twoLayerRegSolSet_iff]
    refine ⟨mem_zeroLossSet_iff.mp hzl₀, ?_⟩
    rw [maxRegNorm_apply, show (1 : ℝ) / lam_AdamW = 1 by norm_num [lam_AdamW]]
    exact max_le
      ((matMaxNorm_le_iff zero_le_one).mpr fun _ j ↦ by dsimp [W₀]; split_ifs <;> norm_num)
      ((vecInfNorm_le_iff zero_le_one).mpr fun _ ↦ by norm_num [α₀])
  have hne_12 : h1 d ≠ h2 d := fun h ↦ by
    have := congrFun h (1 : Fin 4); simp [h1_apply, h2_apply, d] at this
  have hne_1n2 : h1 d ≠ (fun i ↦ !(h2 d i)) := fun h ↦ by
    have := congrFun h (0 : Fin 4); simp [h1_apply, h2_apply, d] at this
  have hne_n12 : (fun i ↦ !(h1 d i)) ≠ h2 d := fun h ↦ by
    have := congrFun h (0 : Fin 4); simp [h1_apply, h2_apply, d] at this
  have hcomp_swap₁ : swapNeurons (W₁, α₁) ∈ compSet A y (fun i ↦ !(h1 d i)) := by
    rw [mem_compSet_iff] at hcomp₁ ⊢
    refine ⟨hcomp₁.2.1, hcomp₁.1,
      by ext i; simpa only [swapNeurons_def, weightCol_apply, Matrix.of_apply, sub_zero]
        using congrFun hcomp₁.2.2.2 i, ?_⟩
    ext i
    have hnot : (fun k ↦ !(!(h1 d k))) = h1 d := funext fun k ↦ Bool.not_not _
    simpa only [swapNeurons_def, weightCol_apply, Matrix.of_apply, sub_self, hnot]
      using congrFun hcomp₁.2.2.1 i
  refine ⟨hd, hL1, hL2, by norm_num [lam_Muon], by norm_num [lam_AdamW], hop1_le,
    by rw [hop2_eq]; norm_num [lam_Muon], by rw [hmins.2.2.2.1]; norm_num [lam_AdamW], hmax2_ge,
    ?_, ?_, ?_⟩
  · intro hsub
    rcases hsub hmem₁_op with h2m | hn2m
    · exact Set.disjoint_left.mp (hcc.2.1 hne_12) hcomp₁ h2m
    · exact Set.disjoint_left.mp (hcc.2.1 hne_1n2) hcomp₁ hn2m
  · refine ⟨(W₂, α₂), hmem₂_op, (W₁, α₁), hmem₁_op, fun hj ↦ ?_, fun hjs ↦ ?_⟩
    · have hcc_in : (W₁, α₁) ∈ connectedComponentIn (zeroLossSet X y 2) (W₂, α₂) := by
        rwa [connectedComponentIn_zeroLossSet_eq_pathComponentIn]
      rw [← (hcc.2.2.1 (h2 d)).2 (W₂, α₂) hcomp₂] at hcc_in
      exact Set.disjoint_left.mp (hcc.2.1 hne_12.symm) hcc_in hcomp₁
    · have hcc_in : swapNeurons (W₁, α₁) ∈ connectedComponentIn (zeroLossSet X y 2) (W₂, α₂) := by
        rwa [connectedComponentIn_zeroLossSet_eq_pathComponentIn]
      rw [← (hcc.2.2.1 (h2 d)).2 (W₂, α₂) hcomp₂] at hcc_in
      exact Set.disjoint_left.mp (hcc.2.1 hne_n12.symm) hcc_in hcomp_swap₁
  · exact ⟨(W₁, α₁), hmem₁_op, (W₀, α₀), hmem₀_max,
      ((hcc.2.2.1 (h1 d)).1.joinedIn (W₁, α₁) hcomp₁ (W₀, α₀) hcomp₀).mono
        fun _ hp ↦ hcc.1.symm.subset (mem_iUnion.mpr ⟨h1 d, hp⟩)⟩

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness for Large-Width Connectivity -/

/-- Concrete intended-domain dataset (`X = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `y = ![2, -2]`, width
`m = 17`) on which all hypotheses of `thm_inter_connectivity_disjoint` (at `R₁ = opRegNorm`,
`R₂ = frobRegNorm`, `lam₁ = 4 / 7`), `thm_inter_connectivity_overlap` (at `lam₁ = 1 / 2`), and
`prop9_nontrivial_l1` hold simultaneously, exhibiting the sharp `interCritLam` transition. -/
theorem nonvacuity_large_width_disjoint_and_overlap :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 2 else -2
    let m : ℕ := 17
    y ≠ 0 ∧ TwoLayerRealizable X y m ∧
      max (regMinWidth X (opRegNorm (m := m))) (regMinWidth X (frobRegNorm (m := m))) ≤ m ∧
      4 * patternCount X + 1 ≤ m ∧
      (4 / 7 : ℝ) ≤ regCritLam X y (opRegNorm (m := m)) ∧
      twoLayerRegSolSet X y (opRegNorm (m := m)) (4 / 7) ∩
        twoLayerRegSolSet X y (frobRegNorm (m := m))
          (regCritLam X y (frobRegNorm (m := m))) = ∅ ∧
      0 < interCritLam X y (opRegNorm (m := m)) (frobRegNorm (m := m)) (4 / 7) ∧
      interCritLam X y (opRegNorm (m := m)) (frobRegNorm (m := m)) (4 / 7) <
        regCritLam X y (frobRegNorm (m := m)) ∧
      (1 / 2 : ℝ) ≤ regCritLam X y (opRegNorm (m := m)) ∧
      (twoLayerRegSolSet X y (opRegNorm (m := m)) (1 / 2) ∩
        twoLayerRegSolSet X y (frobRegNorm (m := m))
          (regCritLam X y (frobRegNorm (m := m)))).Nonempty ∧
      0 < min (critFitReg X y m maxRegNorm) (critSignumReg X y m) ∧
      IsConnected (twoLayerRegSolSet X y (maxRegNorm (m := m))
        (min (critFitReg X y m maxRegNorm) (critSignumReg X y m))) := by
  intro X y m
  classical
  have hy : y ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [y] at this
  have hreal : TwoLayerRealizable X y m := by
    rw [twoLayerRealizable_def]
    refine ⟨2, by decide, 1, fun j ↦ if j.1 = 0 then 2 else -2, ?_⟩
    ext i; fin_cases i <;>
      simp [Fin.sum_univ_two, X, y, relu_of_nonneg zero_le_one]
  have hP_le : patternCount X ≤ 4 := by
    change (patternsFinset X).card ≤ 4
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      Finset.card_le_univ (patternsFinset X)
  have hm_4p1 : 4 * patternCount X + 1 ≤ m := by omega
  have hminW : ∀ R : Matrix (Fin 2) (Fin m) ℝ × (Fin m → ℝ) → ℝ, regMinWidth X R ≤ m := fun R ↦ by
    rw [regMinWidth_def]; split_ifs <;> omega
  have hm_max :
      max (regMinWidth X (opRegNorm (m := m))) (regMinWidth X (frobRegNorm (m := m))) ≤ m :=
    max_le (hminW _) (hminW _)
  have hfrob_ne_max : (frobRegNorm : Matrix (Fin 2) (Fin m) ℝ × (Fin m → ℝ) → ℝ) ≠ maxRegNorm := by
    intro heq
    let α1 : Fin m → ℝ := fun _ ↦ 1
    have h1 : frobRegNorm ((0 : Matrix (Fin 2) (Fin m) ℝ), α1) = Real.sqrt 17 := by
      rw [frobRegNorm_apply, matFrobNorm_zero, max_eq_right (vecTwoNorm_nonneg _),
        vecTwoNorm_eq_sqrt_sum]; simp [α1, m]
    have h2 : maxRegNorm ((0 : Matrix (Fin 2) (Fin m) ℝ), α1) = 1 := by
      rw [maxRegNorm_apply, matMaxNorm_zero, max_eq_right (vecInfNorm_nonneg _)]
      exact le_antisymm ((vecInfNorm_le_iff zero_le_one).mpr fun _ ↦ by simp [α1])
        (by simpa [α1] using abs_apply_le_vecInfNorm α1 0)
    have hsq : Real.sqrt 17 = 1 := h1.symm.trans ((congrFun heq (0, α1)).trans h2)
    have h17 := congrArg (fun z : ℝ ↦ z ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num), one_pow] at h17; norm_num at h17
  have hop_ne_max : (opRegNorm : Matrix (Fin 2) (Fin m) ℝ × (Fin m → ℝ) → ℝ) ≠ maxRegNorm := by
    intro heq
    let α1 : Fin m → ℝ := fun _ ↦ 1
    have h1 : opRegNorm ((0 : Matrix (Fin 2) (Fin m) ℝ), α1) = Real.sqrt 17 := by
      rw [opRegNorm_apply, matOpNorm_zero, max_eq_right (vecTwoNorm_nonneg _),
        vecTwoNorm_eq_sqrt_sum]; simp [α1, m]
    have h2 : maxRegNorm ((0 : Matrix (Fin 2) (Fin m) ℝ), α1) = 1 := by
      rw [maxRegNorm_apply, matMaxNorm_zero, max_eq_right (vecInfNorm_nonneg _)]
      exact le_antisymm ((vecInfNorm_le_iff zero_le_one).mpr fun _ ↦ by simp [α1])
        (by simpa [α1] using abs_apply_le_vecInfNorm α1 0)
    have hsq : Real.sqrt 17 = 1 := h1.symm.trans ((congrFun heq (0, α1)).trans h2)
    have h17 := congrArg (fun z : ℝ ↦ z ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num), one_pow] at h17; norm_num at h17
  have hcrit_frob_eq : regCritLam X y (frobRegNorm (m := m)) = critFitReg X y m frobRegNorm := by
    rw [regCritLam_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfrob_ne_max]
  have hcrit_op_eq : regCritLam X y (opRegNorm (m := m)) = critFitReg X y m opRegNorm := by
    rw [regCritLam_def, ite_eq_right_iff.mpr fun h ↦ absurd h hop_ne_max]
  have hprod_ge : ∀ p ∈ zeroLossSet X y m, 16 ≤ matFrobNorm p.1 ^ 2 * vecTwoNorm p.2 ^ 2 := by
    rintro ⟨W, α⟩ hp
    have hfit := mem_zeroLossSet_iff.mp hp
    have hy0 := congrFun hfit 0
    have hy1 := congrFun hfit 1
    simp only [twoLayerReLU_eq_sum_col, X, Matrix.one_mulVec, weightCol_apply, y, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero] at hy0 hy1
    have hdiff : (4 : ℝ) = ∑ j : Fin m, (relu (W 0 j) - relu (W 1 j)) * α j := by
      have hsub : (∑ j : Fin m, relu (W 0 j) * α j) - ∑ j : Fin m, relu (W 1 j) * α j = 4 := by
        linarith
      rw [← hsub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs : (4 : ℝ) ^ 2 ≤
        (∑ j : Fin m, (relu (W 0 j) - relu (W 1 j)) ^ 2) * (∑ j : Fin m, α j ^ 2) := by
      rw [hdiff]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ α
    have hrelu_sq : ∀ a : ℝ, relu a ^ 2 ≤ a ^ 2 := fun a ↦ by
      rcases le_or_gt 0 a with ha | ha
      · rw [relu_of_nonneg ha]
      · rw [relu_of_nonpos ha.le]; simpa using sq_nonneg a
    have hW_le : (∑ j : Fin m, (relu (W 0 j) - relu (W 1 j)) ^ 2) ≤ matFrobNorm W ^ 2 := by
      rw [matFrobNorm_sq_eq_sum, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hprod_nn : 0 ≤ relu (W 0 j) * relu (W 1 j) := mul_nonneg (relu_nonneg _) (relu_nonneg _)
      linarith [hrelu_sq (W 0 j), hrelu_sq (W 1 j)]
    rw [← vecTwoNorm_sq_eq_sum α] at hcs
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ (∑ j : Fin m, (relu (W 0 j) - relu (W 1 j)) ^ 2) * vecTwoNorm α ^ 2 := hcs
      _ ≤ matFrobNorm W ^ 2 * vecTwoNorm α ^ 2 :=
        mul_le_mul_of_nonneg_right hW_le (sq_nonneg _)
  let pairParam (c a : ℝ) : Matrix (Fin 2) (Fin m) ℝ × (Fin m → ℝ) :=
    (Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then c else 0,
     fun j ↦ if j = 0 then a else if j = 1 then -a else 0)
  have hpair_zl : ∀ {c a : ℝ}, 0 ≤ c → c * a = 2 → pairParam c a ∈ zeroLossSet X y m := by
    intro c a hc hca
    rw [mem_zeroLossSet_iff]; ext i; fin_cases i
    · change twoLayerReLU X (pairParam c a).1 (pairParam c a).2 0 = y 0
      rw [twoLayerReLU_eq_sum_col,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin m),
          relu ((X *ᵥ weightCol (pairParam c a).1 x) 0) * (pairParam c a).2 x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
          by_cases hx1 : x = 1 <;>
            simp [pairParam, X, Matrix.one_mulVec, weightCol_apply, hx0, hx1]
      rw [hrest, add_zero]
      simp [pairParam, X, y, Matrix.one_mulVec, weightCol_apply, relu_of_nonneg hc, hca]
    · change twoLayerReLU X (pairParam c a).1 (pairParam c a).2 1 = y 1
      rw [twoLayerReLU_eq_sum_col,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin m))]
      have hrest : ∑ x ∈ Finset.univ.erase (1 : Fin m),
          relu ((X *ᵥ weightCol (pairParam c a).1 x) 1) * (pairParam c a).2 x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 : x ≠ 1 := Finset.ne_of_mem_erase hx
          by_cases hx0 : x = 0 <;>
            simp [pairParam, X, Matrix.one_mulVec, weightCol_apply, hx0, hx1]
      rw [hrest, add_zero]
      simp [pairParam, X, y, Matrix.one_mulVec, weightCol_apply, relu_of_nonneg hc, hca]
  have hpair_vec2 : ∀ (c a : ℝ), vecTwoNorm (pairParam c a).2 ^ 2 = 2 * a ^ 2 := fun c a ↦ by
    rw [vecTwoNorm_sq_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin m)) _
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin m)⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase (0 : Fin m)).erase (1 : Fin m),
        (pairParam c a).2 x ^ 2 = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [pairParam, hx0, hx1]
    rw [hrest, add_zero]; simp [pairParam]; ring
  have hpair_op : ∀ {c : ℝ}, 0 ≤ c → ∀ a : ℝ, matOpNorm (pairParam c a).1 ≤ c := by
    intro c hc a
    refine matOpNorm_le_of_mulVec_bound hc fun x ↦
      le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc (vecTwoNorm_nonneg x)) ?_
    rw [vecTwoNorm_sq_eq_sum, Fin.sum_univ_two, mul_pow, vecTwoNorm_sq_eq_sum]
    have h0 : ((pairParam c a).1 *ᵥ x) 0 = c * x 0 := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
      have hr : ∑ j ∈ Finset.univ.erase (0 : Fin m), (pairParam c a).1 0 j * x j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          simp [pairParam, hj0]
      rw [hr, add_zero]; simp [pairParam]
    have h1 : ((pairParam c a).1 *ᵥ x) 1 = c * x 1 := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin m))]
      have hr : ∑ j ∈ Finset.univ.erase (1 : Fin m), (pairParam c a).1 1 j * x j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
          simp [pairParam, hj1]
      rw [hr, add_zero]; simp [pairParam]
    rw [h0, h1, show (c * x 0) ^ 2 + (c * x 1) ^ 2 = c ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin m)) _
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin m)⟩)]
    have hnn : 0 ≤ ∑ j ∈ (Finset.univ.erase (0 : Fin m)).erase (1 : Fin m), x j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hop_mem_47 : pairParam (7 / 4) (8 / 7) ∈ twoLayerRegSolSet X y opRegNorm (4 / 7) := by
    rw [mem_twoLayerRegSolSet_iff]
    refine ⟨mem_zeroLossSet_iff.mp (hpair_zl (by norm_num) (by norm_num)), ?_⟩
    rw [opRegNorm_apply, show (1 : ℝ) / (4 / 7) = 7 / 4 by norm_num]
    refine max_le (hpair_op (by norm_num) (8 / 7)) ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [hpair_vec2 (7 / 4) (8 / 7)]; norm_num
  have h47_le : (4 / 7 : ℝ) ≤ regCritLam X y (opRegNorm (m := m)) := by
    rw [hcrit_op_eq]
    exact (appxlem2_regcrit_fit X y opRegNorm (Or.inr (Or.inr rfl)) hy hreal (4 / 7)
      (by norm_num)).2.2.mp ⟨_, hop_mem_47⟩
  let s2 := Real.sqrt 2
  have hfrob_mem_half : pairParam s2 s2 ∈ twoLayerRegSolSet X y frobRegNorm (1 / 2) := by
    rw [mem_twoLayerRegSolSet_iff]
    refine ⟨mem_zeroLossSet_iff.mp (hpair_zl (Real.sqrt_nonneg 2) (Real.mul_self_sqrt zero_le_two)),
      ?_⟩
    rw [frobRegNorm_apply, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    refine max_le ?_ ?_
    · refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
      rw [matFrobNorm_sq_eq_sum, Fin.sum_univ_two]
      have hs0 : ∑ j : Fin m, (pairParam s2 s2).1 0 j ^ 2 = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
        have hr : ∑ j ∈ Finset.univ.erase (0 : Fin m), (pairParam s2 s2).1 0 j ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
            simp [pairParam, hj0]
        rw [hr, add_zero]; simp [pairParam, s2, Real.sq_sqrt zero_le_two]
      have hs1 : ∑ j : Fin m, (pairParam s2 s2).1 1 j ^ 2 = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin m))]
        have hr : ∑ j ∈ Finset.univ.erase (1 : Fin m), (pairParam s2 s2).1 1 j ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
            simp [pairParam, hj1]
        rw [hr, add_zero]; simp [pairParam, s2, Real.sq_sqrt zero_le_two]
      rw [hs0, hs1]; norm_num
    · refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
      rw [hpair_vec2 s2 s2, Real.sq_sqrt zero_le_two]; norm_num
  have hcrit_frob_val : regCritLam X y (frobRegNorm (m := m)) = 1 / 2 := by
    rw [hcrit_frob_eq]
    have hfit := appxlem2_regcrit_fit X y frobRegNorm (Or.inl rfl) hy hreal (1 / 2) (by norm_num)
    have hge : (1 / 2 : ℝ) ≤ critFitReg X y m frobRegNorm :=
      hfit.2.2.mp ⟨_, hfrob_mem_half⟩
    rcases hfit.2.1 with ⟨A_min, hAZ, _, hRA⟩
    have hRA_ge : 2 ≤ frobRegNorm A_min := by
      have hp := hprod_ge A_min hAZ
      have h4 : frobRegNorm A_min ^ 4 ≥ 16 := by
        have hW : matFrobNorm A_min.1 ^ 2 ≤ frobRegNorm A_min ^ 2 :=
          pow_le_pow_left₀ (matFrobNorm_nonneg _)
            (frobRegNorm_def A_min ▸ le_max_left _ _) 2
        have hα : vecTwoNorm A_min.2 ^ 2 ≤ frobRegNorm A_min ^ 2 :=
          pow_le_pow_left₀ (vecTwoNorm_nonneg _)
            (frobRegNorm_def A_min ▸ le_max_right _ _) 2
        calc frobRegNorm A_min ^ 4 = frobRegNorm A_min ^ 2 * frobRegNorm A_min ^ 2 := by ring
          _ ≥ matFrobNorm A_min.1 ^ 2 * vecTwoNorm A_min.2 ^ 2 :=
            mul_le_mul hW hα (sq_nonneg _) (sq_nonneg _)
          _ ≥ 16 := hp
      by_contra! hlt
      have : frobRegNorm A_min ^ 4 < 2 ^ 4 :=
        pow_lt_pow_left₀ hlt (frobRegNorm_nonneg A_min) (by norm_num)
      linarith
    have hle : critFitReg X y m frobRegNorm ≤ 1 / 2 := by
      rw [hRA, le_div_iff₀ hfit.1] at hRA_ge
      linarith
    exact le_antisymm hle hge
  have hdisj : twoLayerRegSolSet X y (opRegNorm (m := m)) (4 / 7) ∩
      twoLayerRegSolSet X y (frobRegNorm (m := m))
        (regCritLam X y (frobRegNorm (m := m))) = ∅ := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp_op hp_frob
    rw [hcrit_frob_val] at hp_frob
    have hp_zl : p ∈ zeroLossSet X y m :=
      mem_zeroLossSet_iff.mpr (mem_twoLayerRegSolSet_iff.mp hp_op).1
    have h16 := hprod_ge p hp_zl
    have hα_le : vecTwoNorm p.2 ≤ 7 / 4 :=
      (le_max_right _ _).trans ((opRegNorm_def p ▸ (mem_twoLayerRegSolSet_iff.mp hp_op).2).trans_eq
        (by norm_num))
    have hW_le : matFrobNorm p.1 ≤ 2 :=
      (le_max_left _ _).trans
        ((frobRegNorm_def p ▸ (mem_twoLayerRegSolSet_iff.mp hp_frob).2).trans_eq (by norm_num))
    have hα_sq : vecTwoNorm p.2 ^ 2 ≤ (7 / 4) ^ 2 :=
      pow_le_pow_left₀ (vecTwoNorm_nonneg _) hα_le 2
    have hW_sq : matFrobNorm p.1 ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (matFrobNorm_nonneg _) hW_le 2
    have hmul := mul_le_mul hW_sq hα_sq (sq_nonneg _) (by positivity)
    linarith
  have hthm_disj := thm_inter_connectivity_disjoint X y opRegNorm frobRegNorm
    (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hy hreal hm_max (4 / 7) (by norm_num) h47_le hdisj
  have hop_mem_half : pairParam s2 s2 ∈ twoLayerRegSolSet X y opRegNorm (1 / 2) := by
    rw [mem_twoLayerRegSolSet_iff]
    refine ⟨(mem_twoLayerRegSolSet_iff.mp hfrob_mem_half).1, ?_⟩
    have hle : opRegNorm (pairParam s2 s2) ≤ frobRegNorm (pairParam s2 s2) := by
      rw [opRegNorm_apply, frobRegNorm_apply]
      exact max_le_max (matOpNorm_le_matFrobNorm _) le_rfl
    exact hle.trans (mem_twoLayerRegSolSet_iff.mp hfrob_mem_half).2
  have hhalf_le : (1 / 2 : ℝ) ≤ regCritLam X y (opRegNorm (m := m)) := by
    rw [hcrit_op_eq]
    exact (appxlem2_regcrit_fit X y opRegNorm (Or.inr (Or.inr rfl)) hy hreal (1 / 2)
      (by norm_num)).2.2.mp ⟨_, hop_mem_half⟩
  have hover : (twoLayerRegSolSet X y (opRegNorm (m := m)) (1 / 2) ∩
      twoLayerRegSolSet X y (frobRegNorm (m := m))
        (regCritLam X y (frobRegNorm (m := m)))).Nonempty := by
    rw [hcrit_frob_val]
    exact ⟨pairParam s2 s2, hop_mem_half, hfrob_mem_half⟩
  have hmax_pos : 0 < min (critFitReg X y m maxRegNorm) (critSignumReg X y m) :=
    lt_min (appxlem2_regcrit_fit X y maxRegNorm (Or.inr (Or.inl rfl)) hy hreal 1 one_pos).1
      (critSignumReg_pos X y hm_4p1)
  exact ⟨hy, hreal, hm_max, hm_4p1, h47_le, hdisj, hthm_disj.1, hthm_disj.2.1, hhalf_le, hover,
    hmax_pos, prop9_nontrivial_l1 X y hy hreal hm_4p1 _ hmax_pos le_rfl⟩

end Papers.arxiv_2605_09991
