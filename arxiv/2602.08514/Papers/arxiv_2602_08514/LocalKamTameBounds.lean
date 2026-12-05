module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514, https://arxiv.org/abs/2602.08514. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_08514.LocalKamStep
import PaperLib.Dynamics.Hamiltonian.TameBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Zero-Loss Tame `C^r` Bounds for Local KAM Steps

Zero-loss `cNorm r` bounds for `fourierTruncC`, `fourierTruncR`, `fourierTruncCoord`,
`homologicalSolveTrunc`, `kamUpdatedPerturbation`, and `(su2Exp (B ·) : Mat2ℂ) - 1`.
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib
open scoped ContDiff

/-! ### Section 1: Zero-Loss Tame `C^r` Bounds -/

section ZeroLossTame

private noncomputable def cexpModeLNF (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

private lemma norm_cexpModeLNF (k : ℤ) (x : ℝ) : ‖cexpModeLNF k x‖ = 1 := by
  rw [cexpModeLNF, show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
    (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma contDiff_cexpModeLNF (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (cexpModeLNF k) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma iteratedDeriv_cexpModeLNF (j : ℕ) (k : ℤ) (x : ℝ) :
    iteratedDeriv j (cexpModeLNF k) x =
      (2 * Real.pi * Complex.I * (k : ℂ)) ^ j * cexpModeLNF k x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hd : HasDerivAt (cexpModeLNF k)
        (2 * Real.pi * Complex.I * (k : ℂ) * cexpModeLNF k x) x :=
      ((Complex.hasDerivAt_exp _).scomp x (by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (2 * Real.pi * Complex.I * (k : ℂ)))).congr_deriv (by simp [cexpModeLNF])
    rw [iteratedDeriv_succ, show iteratedDeriv j (cexpModeLNF k) = _ from funext ih,
      deriv_const_mul _ hd.differentiableAt, hd.deriv]; ring

private lemma norm_two_pi_I_mul_intLNF (k : ℤ) :
    ‖2 * Real.pi * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
  simp [abs_of_nonneg Real.pi_nonneg]

private lemma norm_iteratedDeriv_trigSum_le (S : Finset ℤ) (a : ℤ → ℂ) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (fun y : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k y) x‖ ≤
      ∑ k ∈ S, ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j := by
  rw [iteratedDeriv_fun_sum fun k _ ↦
    (contDiff_const.mul (contDiff_cexpModeLNF k)).contDiffAt.of_le (by simp)]
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexpModeLNF, norm_mul, norm_mul, norm_pow,
    norm_two_pi_I_mul_intLNF, norm_cexpModeLNF, mul_one]

private lemma cNorm_trigSum_tame_le (S : Finset ℤ) (a : ℤ → ℂ) (r : ℕ) {M : ℝ}
    (ha : ∀ j ≤ r, ∀ k ∈ S, ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j ≤ M) :
    Dynamics.cNorm r (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x) ≤
      ((r + 1 : ℕ) : ℝ) * (S.card : ℝ) * M := by
  have hj (j : ℕ) (hjr : j ≤ r) :
      Dynamics.derivSup j (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x) ≤ (S.card : ℝ) * M :=
    Dynamics.derivSup_le fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (norm_iteratedDeriv_trigSum_le S a j x).trans
        ((Finset.sum_le_sum fun k hk ↦ ha j hjr k hk).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
  calc Dynamics.cNorm r (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x)
      = ∑ j ∈ Finset.range (r + 1),
          Dynamics.derivSup j (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x) := rfl
    _ ≤ ∑ _j ∈ Finset.range (r + 1), (S.card : ℝ) * M :=
        Finset.sum_le_sum fun j hjr ↦ hj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr))
    _ = ((r + 1 : ℕ) : ℝ) * (S.card : ℝ) * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma cNorm_trigSum_ceil_le (S : Finset ℤ) (a : ℤ → ℂ) (r N : ℕ) {K γ τ M : ℝ}
    (hK : 0 ≤ K) (hγ : 0 ≤ 1 + γ) (hM : 0 ≤ M) (hcard : (S.card : ℝ) ≤ 2 * (N : ℝ) + 3)
    (ha : ∀ j ≤ r, ∀ k ∈ S, ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j ≤
      K * (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * M) :
    Dynamics.cNorm r (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x) ≤
      ((r + 1 : ℕ) : ℝ) * K * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) * M := by
  have hN_ge : (1 : ℝ) ≤ 2 * (N : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow : (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 1) ≤ (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) :=
    pow_le_pow_right₀ hN_ge (by omega)
  have h0 : 0 ≤ K * (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * M :=
    mul_nonneg (mul_nonneg (mul_nonneg hK hγ) (by positivity)) hM
  calc Dynamics.cNorm r (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x)
      ≤ ((r + 1 : ℕ) : ℝ) * (S.card : ℝ) * (K * (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * M) :=
        cNorm_trigSum_tame_le S a r ha
    _ ≤ ((r + 1 : ℕ) : ℝ) * (2 * (N : ℝ) + 3) *
          (K * (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)) h0
    _ = ((r + 1 : ℕ) : ℝ) * K * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 1) * M := by
        rw [pow_succ']; ring
    _ ≤ ((r + 1 : ℕ) : ℝ) * K * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) * M := by
        have h1 := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg (r + 1)) hK) hγ)
        exact mul_le_mul_of_nonneg_right h1 hM

private lemma cNorm_re_comp_le_lnf {f : ℝ → ℂ} (k : ℕ) (hf : Dynamics.IsSmoothBounded f) :
    Dynamics.cNorm k (fun x ↦ (f x).re) ≤ Dynamics.cNorm k f :=
  (Dynamics.cNorm_comp_clm_left_le k Complex.reCLM hf).trans
    (mul_le_of_le_one_left (Dynamics.cNorm_nonneg k f)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z))

private lemma cNorm_complexOfReal_le_lnf (k : ℕ) {f : ℝ → ℝ} (hf : Dynamics.IsSmoothBounded f) :
    Dynamics.cNorm k (fun t ↦ (f t : ℂ)) ≤ Dynamics.cNorm k f :=
  (Dynamics.cNorm_comp_clm_left_le k Complex.ofRealCLM hf).trans
    (mul_le_of_le_one_left (Dynamics.cNorm_nonneg k f)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp))

private lemma cNorm_comp_add_lnf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : ℝ → F) (α : ℝ) : Dynamics.cNorm k (fun x ↦ f (x + α)) = Dynamics.cNorm k f :=
  Finset.sum_congr rfl fun j _ ↦ by
    have heq : (fun x : ℝ ↦ ‖iteratedFDeriv ℝ j (fun y ↦ f (y + α)) x‖) =
        fun x : ℝ ↦ ‖iteratedFDeriv ℝ j f (x + α)‖ := funext fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (congrArg iSup heq).trans
      ((Equiv.addRight α).iSup_comp (g := fun x : ℝ ↦ ‖iteratedFDeriv ℝ j f x‖))

private lemma isSmoothBounded_comp_add_lnf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Dynamics.IsSmoothBounded f) (α : ℝ) :
    Dynamics.IsSmoothBounded (fun x ↦ f (x + α)) :=
  ⟨hf.1.comp (contDiff_id.add contDiff_const), fun j ↦ let ⟨M, hM⟩ := hf.2 j; ⟨M, by
    rintro _ ⟨x, rfl⟩; dsimp only; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_add_const, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hM ⟨x + α, rfl⟩⟩⟩

private lemma norm_cexp_add_one_ge_lnf {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α) (k : ℤ) :
    (k = 0 → ‖cexpModeLNF k α + 1‖ = 2) ∧
      (k ≠ 0 → 4 * γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ ‖cexpModeLNF k α + 1‖) := by
  refine ⟨fun hk ↦ by subst hk; simp [cexpModeLNF]; norm_num, fun hk ↦ ?_⟩
  have hbd := (Dynamics.isHalfShiftedDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).2).2.2 k hk
  have htrig := Dynamics.four_mul_intDist_sub_half_le_norm_cexp_add_one ((k : ℝ) * α)
  rw [show 2 * Real.pi * ((k : ℝ) * α : ℝ) * Complex.I =
    2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ) by push_cast; ring] at htrig
  change 4 * γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ ‖Complex.exp _ + 1‖; linarith

private lemma norm_cexp_odd_sub_one_ge_lnf {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α)
    (m : ℤ) :
    4 * γ⁻¹ * |((2 * m + 1 : ℤ) : ℝ)| ^ (-τ) ≤ ‖cexpModeLNF (2 * m + 1) α - 1‖ := by
  have hbd := (Dynamics.isDiophantineDC_iff.mp
    (Dynamics.isDualDC_iff.mp hdual).1).2.2 (2 * m + 1) (by omega)
  have htrig := Dynamics.four_mul_intDist_le_norm_cexp_sub_one (((2 * m + 1 : ℤ) : ℝ) * α)
  rw [show 2 * Real.pi * (((2 * m + 1 : ℤ) : ℝ) * α : ℝ) * Complex.I =
    2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (α : ℂ) by push_cast; ring] at htrig
  dsimp only [cexpModeLNF]; push_cast at hbd htrig ⊢; linarith

private lemma inv_rpow_le_ceil_lnf {γ τ : ℝ} (hγ : 0 < γ) (hτ0 : 0 ≤ τ) (N : ℕ) {z : ℂ}
    {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 2 * (N : ℝ) + 3) (hz : 4 * γ⁻¹ * |x| ^ (-τ) ≤ ‖z‖) :
    ‖z‖⁻¹ ≤ (γ / 4) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ :=
  (inv_anti₀ (by positivity) hz).trans ((by
    rw [mul_inv, mul_inv, inv_inv, Real.rpow_neg (abs_nonneg _), inv_inv]; ring :
    (4 * γ⁻¹ * |x| ^ (-τ))⁻¹ = (γ / 4) * |x| ^ τ).trans_le (mul_le_mul_of_nonneg_left
    (((Real.rpow_le_rpow (abs_nonneg _) hx hτ0).trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (Nat.le_ceil τ))).trans_eq
      (Real.rpow_natCast _ _)) (by positivity)))

/-- Zero-loss `C^r` tame bound for `fourierTruncC`. -/
theorem cNorm_fourierTruncC_tame_le (r : ℕ) :
    ∃ C > 0, ∀ (N : ℕ) (f : ℝ → ℂ),
      Dynamics.IsSmoothBounded f → Function.Periodic f 1 →
      Dynamics.cNorm r (fourierTruncC N f) ≤ C * (2 * (N : ℝ) + 3) * Dynamics.cNorm r f := by
  refine ⟨((r + 1 : ℕ) : ℝ), by positivity, fun N f hf hf_per ↦ ?_⟩
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hcard : (S.card : ℝ) ≤ 2 * (N : ℝ) + 3 := by
    have hS : (S.card : ℤ) = (N : ℤ) + 1 - -(N : ℤ) :=
      Int.card_Icc_of_le (a := -(N : ℤ)) (b := (N : ℤ)) (by omega)
    exact_mod_cast (by omega : S.card ≤ 2 * N + 3)
  have hbd (j : ℕ) (hjr : j ≤ r) (k : ℤ) (_ : k ∈ S) :
      ‖periodicFourierCoeff f k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j ≤ Dynamics.cNorm r f := by
    rw [mul_comm]
    exact (norm_periodicFourierCoeff_mul_pow_le hf hf_per j k).trans (Dynamics.cNorm_mono hjr f)
  have hsum := cNorm_trigSum_tame_le S (periodicFourierCoeff f) r hbd
  have htrunc_eq : fourierTruncC N f =
      fun x : ℝ ↦ ∑ k ∈ S, periodicFourierCoeff f k * cexpModeLNF k x := by
    rw [fourierTruncC_def]; rfl
  rw [htrunc_eq]
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)) (Dynamics.cNorm_nonneg r f))

/-- Zero-loss `C^r` tame bound for `fourierTruncR`. -/
theorem cNorm_fourierTruncR_tame_le (r : ℕ) :
    ∃ C > 0, ∀ (N : ℕ) (u : ℝ → ℝ),
      Dynamics.IsSmoothBounded u → Function.Periodic u 1 →
      Dynamics.cNorm r (fourierTruncR N u) ≤ C * (2 * (N : ℝ) + 3) * Dynamics.cNorm r u := by
  obtain ⟨C, hC, hbd⟩ := cNorm_fourierTruncC_tame_le r
  refine ⟨C, hC, fun N u hu hu_per ↦ ?_⟩
  have hc := cNorm_re_comp_le_lnf r (isSmoothBounded_fourierTruncC N (fun t ↦ (u t : ℂ)))
  have hfc := hbd N (fun t ↦ (u t : ℂ)) (hu.comp_clm_left Complex.ofRealCLM)
    (fun t ↦ by simp [hu_per t])
  rw [fourierTruncR_def]
  exact hc.trans (hfc.trans (mul_le_mul_of_nonneg_left
    (cNorm_complexOfReal_le_lnf r hu) (by positivity)))

/-- Zero-loss `C^r` tame bound for `fourierTruncCoord`. -/
theorem cNorm_fourierTruncCoord_tame_le (r : ℕ) :
    ∃ C > 0, ∀ (N : ℕ) (U : ℝ → ℝ × ℂ),
      Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm r (fourierTruncCoord N U) ≤ C * (2 * (N : ℝ) + 3) * Dynamics.cNorm r U := by
  obtain ⟨Cr, hCr, hR⟩ := cNorm_fourierTruncR_tame_le r
  obtain ⟨Cc, hCc, hC⟩ := cNorm_fourierTruncC_tame_le r
  refine ⟨Cr + Cc, by positivity, fun N U hU hU_per ↦ ?_⟩
  have h1 := (hR N (fun t ↦ (U t).1) (hU.comp_clm_left (ContinuousLinearMap.fst ℝ ℝ ℂ))
    (fun t ↦ congrArg Prod.fst (hU_per t))).trans
    (mul_le_mul_of_nonneg_left (Dynamics.cNorm_fst_le r hU) (by positivity))
  have h2 := (hC N (fun t ↦ (U t).2) (hU.comp_clm_left (ContinuousLinearMap.snd ℝ ℝ ℂ))
    (fun t ↦ congrArg Prod.snd (hU_per t))).trans
    (mul_le_mul_of_nonneg_left (Dynamics.cNorm_snd_le r hU) (by positivity))
  rw [fourierTruncCoord_def]
  exact (Dynamics.cNorm_prodMk_le r (isSmoothBounded_fourierTruncR N _)
    (isSmoothBounded_fourierTruncC N _)).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Zero-loss `C^r` tame bound for `homologicalSolveTrunc α N U` under `IsDualDC γ τ α`. -/
theorem cNorm_homologicalSolveTrunc_tame_le (r : ℕ) :
    ∃ C > 0, ∀ (γ τ α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ),
      Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm r (homologicalSolveTrunc α N U) ≤
        C * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) * Dynamics.cNorm r U := by
  let K : ℝ := 1 + (2 * Real.pi) ^ r
  let C : ℝ := ((r + 1 : ℕ) : ℝ) * (1 + K)
  refine ⟨C, by positivity, fun γ τ α N U hdual hU_sb hU_per ↦ ?_⟩
  obtain ⟨hγ, hτ1, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
  have hN_ge : (1 : ℝ) ≤ 2 * (N : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let u1c : ℝ → ℂ := fun t ↦ ((U t).1 : ℂ)
  have hu1c_sb : Dynamics.IsSmoothBounded u1c :=
    (hU_sb.comp_clm_left (ContinuousLinearMap.fst ℝ ℝ ℂ)).comp_clm_left Complex.ofRealCLM
  have hu1c_per : Function.Periodic u1c 1 := fun t ↦ by simp [u1c, congrArg Prod.fst (hU_per t)]
  have hu1c_le : Dynamics.cNorm r u1c ≤ Dynamics.cNorm r U :=
    (cNorm_complexOfReal_le_lnf r (hU_sb.comp_clm_left
      (ContinuousLinearMap.fst ℝ ℝ ℂ))).trans (Dynamics.cNorm_fst_le r hU_sb)
  let Sd := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let ad (k : ℤ) := periodicFourierCoeff u1c k / (cexpModeLNF k α + 1)
  have hSd_card : (Sd.card : ℝ) ≤ 2 * (N : ℝ) + 3 := by
    have hcard_int : (Sd.card : ℤ) = 2 * (N : ℤ) + 1 := by
      rw [show Sd = Finset.Icc (-(N : ℤ)) (N : ℤ) from rfl, Int.card_Icc]; omega
    exact_mod_cast (by omega : Sd.card ≤ 2 * N + 3)
  have had_bd (j : ℕ) (hjr : j ≤ r) (k : ℤ) (hkS : k ∈ Sd) :
      ‖ad k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j ≤
        (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * Dynamics.cNorm r U := by
    have ⟨hl, hr⟩ := Finset.mem_Icc.mp hkS
    have hinv : ‖cexpModeLNF k α + 1‖⁻¹ ≤ (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [(norm_cexp_add_one_ge_lnf hdual 0).1 rfl]
        exact le_trans (by norm_num)
          (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hN_ge))
      · exact (inv_rpow_le_ceil_lnf hγ hτ0 N (Int.cast_ne_zero.mpr hk0)
          ((by exact_mod_cast abs_le.mpr ⟨hl, hr⟩ : |(k : ℝ)| ≤ (N : ℝ)).trans (by linarith))
          ((norm_cexp_add_one_ge_lnf hdual k).2 hk0)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hc : ‖periodicFourierCoeff u1c k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j ≤
        Dynamics.cNorm r U := by
      rw [mul_comm]
      exact (norm_periodicFourierCoeff_mul_pow_le hu1c_sb hu1c_per j k).trans
        ((Dynamics.cNorm_mono hjr u1c).trans hu1c_le)
    rw [show ad k = _ from rfl, norm_div, div_eq_mul_inv, mul_comm ‖_‖ ‖_‖⁻¹, mul_assoc]
    exact mul_le_mul hinv hc (by positivity) (by positivity)
  have htrig_sb (S : Finset ℤ) (a : ℤ → ℂ) :
      Dynamics.IsSmoothBounded (fun x : ℝ ↦ ∑ k ∈ S, a k * cexpModeLNF k x) :=
    ⟨ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_cexpModeLNF k), fun j ↦
      ⟨∑ k ∈ S, ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j, by
        rintro _ ⟨x, rfl⟩; dsimp only; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact norm_iteratedDeriv_trigSum_le S a j x⟩⟩
  have hdiagC_eq : homologicalSolveTruncDiagC α N (fun t ↦ (U t).1) =
      fun x : ℝ ↦ ∑ k ∈ Sd, ad k * cexpModeLNF k x :=
    funext fun x ↦ by rw [homologicalSolveTruncDiagC_def]; rfl
  have hdiag_le : Dynamics.cNorm r (homologicalSolveTruncDiag α N fun t ↦ (U t).1) ≤
      ((r + 1 : ℕ) : ℝ) * 1 * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) *
        Dynamics.cNorm r U := by
    rw [homologicalSolveTruncDiag_def, hdiagC_eq]
    exact (cNorm_re_comp_le_lnf r (hdiagC_eq ▸ htrig_sb Sd ad)).trans
      (cNorm_trigSum_ceil_le Sd ad r N zero_le_one (by linarith) (Dynamics.cNorm_nonneg r U)
        hSd_card fun j hj k hk ↦ by simpa only [one_mul] using had_bd j hj k hk)
  let u2 : ℝ → ℂ := fun t ↦ (U t).2
  have hu2_sb : Dynamics.IsSmoothBounded u2 := hU_sb.comp_clm_left (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hu2_per : Function.Periodic u2 1 := fun t ↦ congrArg Prod.snd (hU_per t)
  have hu2_le : Dynamics.cNorm r u2 ≤ Dynamics.cNorm r U := Dynamics.cNorm_snd_le r hU_sb
  let So := Finset.Icc (-(N + 1 : ℤ)) (N : ℤ)
  have hSo_card : (So.card : ℝ) ≤ 2 * (N : ℝ) + 3 := by
    have hcard_int : (So.card : ℤ) = 2 * (N : ℤ) + 2 := by
      rw [show So = Finset.Icc (-(N + 1 : ℤ)) (N : ℤ) from rfl, Int.card_Icc]; omega
    exact_mod_cast (by omega : So.card ≤ 2 * N + 3)
  let ao (m : ℤ) := (-truncCoeff N u2 m -
    cexpModeLNF (m + 1) α * starRingEnd ℂ (truncCoeff N u2 (-m - 1))) /
    (cexpModeLNF (2 * m + 1) α - 1)
  have hao_bd (j : ℕ) (hjr : j ≤ r) (m : ℤ) (hmS : m ∈ So) :
      ‖ao m‖ * (2 * Real.pi * |(m : ℝ)|) ^ j ≤
        K * (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * Dynamics.cNorm r U := by
    have ⟨hl, hr⟩ := Finset.mem_Icc.mp hmS
    have htrunc1 : ‖truncCoeff N u2 m‖ * (2 * Real.pi * |(m : ℝ)|) ^ j ≤ Dynamics.cNorm r U := by
      rw [truncCoeff_def]; split_ifs
      · rw [mul_comm]
        exact (norm_periodicFourierCoeff_mul_pow_le hu2_sb hu2_per j m).trans
          ((Dynamics.cNorm_mono hjr u2).trans hu2_le)
      · rw [norm_zero, zero_mul]; exact Dynamics.cNorm_nonneg r U
    have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have htwo_le : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have htrunc2 : ‖truncCoeff N u2 (-m - 1)‖ * (2 * Real.pi * |(m : ℝ)|) ^ j ≤
        (2 * Real.pi) ^ r * Dynamics.cNorm r U := by
      rw [truncCoeff_def]; split_ifs
      · by_cases hm1 : m = -1
        · subst hm1
          have hc0 := (norm_periodicFourierCoeff_le hu2_sb.1.continuous hu2_per 0).trans
            ((Dynamics.cNorm_mono (Nat.zero_le r) u2).trans hu2_le)
          rw [show |((-1 : ℤ) : ℝ)| = 1 by simp, mul_one,
            show (-(-1 : ℤ) - 1 : ℤ) = 0 by omega, mul_comm ((2 * Real.pi) ^ r)]
          exact mul_le_mul hc0 (pow_le_pow_right₀ h2pi_ge hjr) (by positivity)
            (Dynamics.cNorm_nonneg r U)
        · have hm_le : |(m : ℝ)| ≤ 2 * |((-m - 1 : ℤ) : ℝ)| := by
            exact_mod_cast (by
              rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;>
                rcases abs_cases (-m - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega : |m| ≤ 2 * |-m - 1|)
          have hpow1 : (2 * Real.pi * |(m : ℝ)|) ^ j ≤
              2 ^ j * (2 * Real.pi * |((-m - 1 : ℤ) : ℝ)|) ^ j := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) j
          have hpow2 : (2 : ℝ) ^ j ≤ (2 * Real.pi) ^ r :=
            (pow_le_pow_left₀ (by norm_num) htwo_le j).trans (pow_le_pow_right₀ h2pi_ge hjr)
          have hfc := (norm_periodicFourierCoeff_mul_pow_le hu2_sb hu2_per j (-m - 1)).trans
            ((Dynamics.cNorm_mono hjr u2).trans hu2_le)
          calc ‖periodicFourierCoeff u2 (-m - 1)‖ * (2 * Real.pi * |(m : ℝ)|) ^ j
              ≤ 2 ^ j * ((2 * Real.pi * |((-m - 1 : ℤ) : ℝ)|) ^ j *
                  ‖periodicFourierCoeff u2 (-m - 1)‖) := by
                have := mul_le_mul_of_nonneg_left hpow1
                  (norm_nonneg (periodicFourierCoeff u2 (-m - 1)))
                linarith
            _ ≤ (2 * Real.pi) ^ r * Dynamics.cNorm r U :=
                mul_le_mul hpow2 hfc (by positivity) (by positivity)
      · rw [norm_zero, zero_mul]; exact mul_nonneg (by positivity) (Dynamics.cNorm_nonneg r U)
    have hnum : ‖-truncCoeff N u2 m - cexpModeLNF (m + 1) α *
          starRingEnd ℂ (truncCoeff N u2 (-m - 1))‖ * (2 * Real.pi * |(m : ℝ)|) ^ j ≤
        K * Dynamics.cNorm r U := by
      have htri : ‖-truncCoeff N u2 m - cexpModeLNF (m + 1) α *
            starRingEnd ℂ (truncCoeff N u2 (-m - 1))‖ ≤
          ‖truncCoeff N u2 m‖ + ‖truncCoeff N u2 (-m - 1)‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_neg, norm_mul, norm_cexpModeLNF, one_mul, Complex.norm_conj])
      calc _ ≤ (‖truncCoeff N u2 m‖ + ‖truncCoeff N u2 (-m - 1)‖) *
              (2 * Real.pi * |(m : ℝ)|) ^ j := mul_le_mul_of_nonneg_right htri (by positivity)
        _ ≤ Dynamics.cNorm r U + (2 * Real.pi) ^ r * Dynamics.cNorm r U := by
            rw [add_mul]; exact add_le_add htrunc1 htrunc2
        _ = K * Dynamics.cNorm r U := by simp only [K]; ring
    have hinv : ‖cexpModeLNF (2 * m + 1) α - 1‖⁻¹ ≤
        (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ :=
      (inv_rpow_le_ceil_lnf hγ hτ0 N (by exact_mod_cast (show (2 * m + 1 : ℤ) ≠ 0 by omega))
        ((by exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩ :
          |((2 * m + 1 : ℤ) : ℝ)| ≤ 2 * (N : ℝ) + 1).trans (by linarith))
        (norm_cexp_odd_sub_one_ge_lnf hdual m)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [show ao m = _ from rfl, norm_div, div_eq_mul_inv, mul_comm _ ‖_‖⁻¹, mul_assoc]
    exact (mul_le_mul hinv hnum (by positivity) (by positivity)).trans_eq (by ring)
  have hoff_eq : homologicalSolveTruncOff α N (fun t ↦ (U t).2) =
      fun x : ℝ ↦ ∑ m ∈ So, ao m * cexpModeLNF m x := by
    rw [homologicalSolveTruncOff_def]; rfl
  have hoff_le : Dynamics.cNorm r (homologicalSolveTruncOff α N fun t ↦ (U t).2) ≤
      ((r + 1 : ℕ) : ℝ) * K * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) *
        Dynamics.cNorm r U := by
    rw [hoff_eq]
    exact cNorm_trigSum_ceil_le So ao r N (by positivity) (by linarith)
      (Dynamics.cNorm_nonneg r U) hSo_card hao_bd
  have hB_sb := isSmoothBounded_homologicalSolveTrunc α N U
  have h1_eq : ContinuousLinearMap.fst ℝ ℝ ℂ ∘ homologicalSolveTrunc α N U =
      homologicalSolveTruncDiag α N fun t ↦ (U t).1 :=
    funext fun x ↦ by rw [Function.comp_apply, homologicalSolveTrunc_apply]; rfl
  have h1_sb : Dynamics.IsSmoothBounded (homologicalSolveTruncDiag α N fun t ↦ (U t).1) :=
    h1_eq ▸ hB_sb.comp_clm_left (ContinuousLinearMap.fst ℝ ℝ ℂ)
  have h2_eq : ContinuousLinearMap.snd ℝ ℝ ℂ ∘ homologicalSolveTrunc α N U =
      homologicalSolveTruncOff α N fun t ↦ (U t).2 :=
    funext fun x ↦ by rw [Function.comp_apply, homologicalSolveTrunc_apply]; rfl
  have h2_sb : Dynamics.IsSmoothBounded (homologicalSolveTruncOff α N fun t ↦ (U t).2) :=
    h2_eq ▸ hB_sb.comp_clm_left (ContinuousLinearMap.snd ℝ ℝ ℂ)
  rw [homologicalSolveTrunc_def]
  exact (Dynamics.cNorm_prodMk_le r h1_sb h2_sb).trans ((add_le_add hdiag_le hoff_le).trans_eq
    (by simp only [C]; ring))

/-- Zero-loss `C^r` tame bound for `kamUpdatedPerturbation`. -/
theorem cNorm_kamUpdatedPerturbation_tame_le (r : ℕ) :
    ∃ C > 0, ∀ (γ τ α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ),
      Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm 0 U ≤ 1 / 16 →
      Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16 →
      Dynamics.cNorm r (kamUpdatedPerturbation α N U) ≤
        C * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) * Dynamics.cNorm r U := by
  obtain ⟨Ct, hCt, hT⟩ := cNorm_fourierTruncCoord_tame_le r
  obtain ⟨CB, hCB, hBbd⟩ := cNorm_homologicalSolveTrunc_tame_le r
  obtain ⟨Cad, hCad, hAd⟩ := cNorm_su2ModelAdInv_comp_le r
  obtain ⟨Cbch, hCbch, hbch⟩ := Dynamics.cNorm_bchRemainderCoord_le r
  let C : ℝ := (1 + Ct) + Cbch * (1 + (Cad + 1) * CB)
  refine ⟨C, by positivity, fun γ τ α N U hdual hU_sb hU_per hU0 hB0 ↦ ?_⟩
  obtain ⟨hγ, _, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  have hN_ge : (1 : ℝ) ≤ 2 * (N : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow1 : 2 * (N : ℝ) + 3 ≤ (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hN_ge (by omega : 1 ≤ Nat.ceil τ + 3)
  have hpow0 : (1 : ℝ) ≤ (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) := one_le_pow₀ hN_ge
  have hfac_ge : (1 : ℝ) ≤ (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hpow0
  let B := homologicalSolveTrunc α N U
  let X : ℝ → ℝ × ℂ := fun x ↦ su2ModelAdInv x (B (x + α))
  let P : ℝ := (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) * Dynamics.cNorm r U
  have hB_sb := isSmoothBounded_homologicalSolveTrunc α N U
  have hB_per := periodic_homologicalSolveTrunc α N U
  obtain ⟨hX_sb, hX_cr⟩ := hAd (fun x ↦ B (x + α)) (isSmoothBounded_comp_add_lnf hB_sb α)
    (fun x ↦ by dsimp only; rw [add_right_comm]; exact hB_per (x + α))
  have hX0 : Dynamics.cNorm 0 X ≤ 1 / 16 :=
    (cNorm_zero_su2ModelAdInv_comp_add_le α B).trans hB0
  have hZ_sb : Dynamics.IsSmoothBounded (-B) := hB_sb.neg
  have hZ0 : Dynamics.cNorm 0 (-B) ≤ 1 / 16 := by simpa [Dynamics.cNorm_neg] using hB0
  have hsum := Dynamics.cNorm_add_le r (hU_sb.sub (isSmoothBounded_fourierTruncCoord N U))
    (Dynamics.isSmoothBounded_bchRemainderCoord hX_sb hU_sb hZ_sb hX0 hU0 hZ0)
  have hU_le_P : Dynamics.cNorm r U ≤ P :=
    le_mul_of_one_le_left (Dynamics.cNorm_nonneg r U) hfac_ge
  have hT_le_P : Dynamics.cNorm r (fourierTruncCoord N U) ≤ Ct * P := by
    refine (hT N U hU_sb hU_per).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hpow1 hCt.le
    have h2 : Ct * (2 * (N : ℝ) + 3) ≤
        Ct * ((1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3)) :=
      calc Ct * (2 * (N : ℝ) + 3)
          ≤ Ct * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3) := h1
        _ ≤ (Ct * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3)) * (1 + γ) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ = Ct * ((1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 3)) := by ring
    exact (mul_le_mul_of_nonneg_right h2 (Dynamics.cNorm_nonneg r U)).trans_eq
      (by simp only [P]; ring)
  have hB_le : Dynamics.cNorm r B ≤ CB * P := by
    simpa only [P, B, mul_assoc] using hBbd γ τ α N U hdual hU_sb hU_per
  have hX_le : Dynamics.cNorm r X ≤ Cad * CB * P := by
    change Dynamics.cNorm r (fun x ↦ su2ModelAdInv x (B (x + α))) ≤ _
    rw [cNorm_comp_add_lnf r B α] at hX_cr
    exact hX_cr.trans ((mul_le_mul_of_nonneg_left hB_le hCad.le).trans_eq (by ring))
  have hrem_le : Dynamics.cNorm r (fun t ↦ Dynamics.bchRemainderCoord (X t) (U t) ((-B) t)) ≤
      Cbch * (1 + (Cad + 1) * CB) * P := by
    have hb := hbch X U (-B) hX_sb hU_sb hZ_sb hX0 hU0 hZ0
    have h0_le : Dynamics.cNorm 0 X + Dynamics.cNorm 0 U + Dynamics.cNorm 0 (-B) ≤ 1 := by linarith
    have hr_le : Dynamics.cNorm r X + Dynamics.cNorm r U + Dynamics.cNorm r (-B) ≤
        (1 + (Cad + 1) * CB) * P := by
      rw [Dynamics.cNorm_neg]
      calc Dynamics.cNorm r X + Dynamics.cNorm r U + Dynamics.cNorm r B
          ≤ Cad * CB * P + P + CB * P := add_le_add (add_le_add hX_le hU_le_P) hB_le
        _ = (1 + (Cad + 1) * CB) * P := by ring
    exact hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h0_le hCbch.le) hr_le
      (add_nonneg (add_nonneg (Dynamics.cNorm_nonneg _ _) (Dynamics.cNorm_nonneg _ _))
        (Dynamics.cNorm_nonneg _ _)) (by positivity)).trans_eq (by ring))
  rw [kamUpdatedPerturbation_def]
  exact (hsum.trans (add_le_add ((Dynamics.cNorm_sub_le r hU_sb
    (isSmoothBounded_fourierTruncCoord N U)).trans (add_le_add hU_le_P hT_le_P))
    hrem_le)).trans_eq (by simp only [C, P]; ring)

section MatrixExpTame
open scoped Matrix.Norms.L2Operator

private lemma cNorm_comp_ball_small_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : g 0 = 0) (k : ℕ) :
    ∃ C > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (f : D → E),
      Dynamics.IsSmoothBounded f → Dynamics.cNorm 0 f ≤ 1 / 16 →
      Dynamics.IsSmoothBounded (g ∘ f) ∧ Dynamics.cNorm k (g ∘ f) ≤ C * Dynamics.cNorm k f := by
  have hbd (j : ℕ) : ∃ Cj ≥ 0, ∀ y ∈ Metric.closedBall (0 : E) (1 / 16),
      ‖iteratedFDeriv ℝ j g y‖ ≤ Cj := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (1 / 16)).exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    exact ⟨max 0 C, le_max_left _ _, fun y hy ↦ (hC y hy).trans (le_max_right _ _)⟩
  choose Cj hCj0 hCj using hbd
  set Cg : ℝ := max 1 (Cj 1 + ∑ j ∈ Finset.range (k + 1), Cj j)
  set C : ℝ := ((k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) + 1) * Cg
  have hCg_pos : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, by positivity, fun {D} _ _ f hf hf0 ↦ ?_⟩
  have hfK (x : D) : f x ∈ Metric.closedBall (0 : E) (1 / 16) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Dynamics.norm_apply_le_cNorm_zero hf x).trans hf0
  have hsb : Dynamics.IsSmoothBounded (g ∘ f) :=
    Dynamics.isSmoothBounded_comp_of_bounds isOpen_univ (Set.subset_univ _)
      hg.contDiffOn hf.1 (fun j _ ↦ hf.2 j) fun j ↦ ⟨Cj j, fun x ↦ hCj j (f x) (hfK x)⟩
  have hCg_bd (i : ℕ) (hi : i ≤ k) (y : E) (hy : y ∈ Metric.closedBall (0 : E) (1 / 16)) :
      ‖iteratedFDeriv ℝ i g y‖ ≤ Cg := (hCj i y hy).trans <|
    ((Finset.single_le_sum (fun m _ ↦ hCj0 m) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left (hCj0 1))).trans (le_max_right _ _)
  have hfderiv_bd (y : E) (hy : y ∈ Metric.closedBall (0 : E) (1 / 16)) : ‖fderiv ℝ g y‖ ≤ Cg := by
    rw [← norm_iteratedFDeriv_one]
    exact (hCj 1 y hy).trans (le_trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ hCj0 i)) (le_max_right _ _))
  have h0_le : Dynamics.derivSup 0 (g ∘ f) ≤ Cg * Dynamics.derivSup 0 f :=
    Dynamics.derivSup_le fun x ↦ by
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, ← sub_zero (g (f x)), ← hg0]
      have hmvt := (convex_closedBall (0 : E) (1 / 16)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hg.contDiffAt.differentiableAt (by simp)))
        hfderiv_bd (Metric.mem_closedBall_self (by norm_num)) (hfK x)
      rw [sub_zero] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        ((Dynamics.norm_apply_le_cNorm_zero hf x).trans_eq (Dynamics.cNorm_zero_eq f))
        hCg_pos.le)
  have hj_le (j : ℕ) (hj : j ≤ k) : Dynamics.derivSup j (g ∘ f) ≤ C * Dynamics.derivSup j f := by
    rcases eq_or_ne j 0 with rfl | hj0
    · exact h0_le.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hCg_pos.le (le_add_of_nonneg_left (by positivity)))
        (Dynamics.derivSup_nonneg 0 f))
    · have hcoeff : (j.factorial : ℝ) * (3 : ℝ) ^ (j ^ 3) * Cg ≤ C :=
        mul_le_mul_of_nonneg_right ((mul_le_mul (by exact_mod_cast Nat.factorial_le hj)
          (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hj 3))
          (by positivity) (by positivity)).trans (le_add_of_nonneg_right zero_le_one))
          hCg_pos.le
      refine (Dynamics.derivSup_le fun x ↦ ?_).trans
        (mul_le_mul_of_nonneg_right hcoeff (Dynamics.derivSup_nonneg j f))
      set M := Dynamics.derivSup j f; have hM0 : 0 ≤ M := Dynamics.derivSup_nonneg j f
      set K : ℝ := (3 : ℝ) ^ (j ^ 2) * M ^ ((1 : ℝ) / (j : ℝ))
      have hKn : K ^ j = (3 : ℝ) ^ (j ^ 3) * M := by
        rw [mul_pow, ← pow_mul, show j ^ 2 * j = j ^ 3 by ring,
          ← Real.rpow_natCast (M ^ ((1 : ℝ) / (j : ℝ))) j, ← Real.rpow_mul hM0,
          one_div_mul_cancel (Nat.cast_ne_zero.2 hj0), Real.rpow_one]
      have hD (i : ℕ) (_ : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i f x‖ ≤ K ^ i := by
        have hlk := Dynamics.landau_kolmogorov_multistep hf.1 (fun m _ _ ↦ hf.2 m)
          (Nat.zero_le i) hij
        simp only [Nat.sub_zero] at hlk
        have h0_pow : Dynamics.derivSup 0 f ^ (j - i) ≤ 1 := pow_le_one₀
          (Dynamics.derivSup_nonneg 0 f)
          (by simpa only [Dynamics.cNorm_zero_eq] using hf0.trans (by norm_num))
        have h3_pow : (3 : ℝ) ^ (i * (j - i) * j) ≤ (3 : ℝ) ^ (i * j ^ 2 * j) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right j
            (Nat.mul_le_mul_left i ((Nat.sub_le j i).trans (by nlinarith))))
        have hKij : (K ^ i) ^ j = (3 : ℝ) ^ (i * j ^ 2 * j) * M ^ i := by
          rw [← pow_mul, mul_comm i j, pow_mul, hKn, mul_pow, ← pow_mul,
            show j ^ 3 * i = i * j ^ 2 * j by ring]
        have hpow_le : Dynamics.derivSup i f ^ j ≤ (K ^ i) ^ j := by
          calc Dynamics.derivSup i f ^ j
              ≤ (3 : ℝ) ^ (i * (j - i) * j) * Dynamics.derivSup 0 f ^ (j - i) * M ^ i := hlk
            _ ≤ (3 : ℝ) ^ (i * (j - i) * j) * 1 * M ^ i := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h0_pow (by positivity)) (by positivity)
            _ ≤ (3 : ℝ) ^ (i * j ^ 2 * j) * M ^ i := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right h3_pow (by positivity)
            _ = (K ^ i) ^ j := hKij.symm
        exact (Dynamics.norm_iteratedFDeriv_le_derivSup (hf.2 i) x).trans
          (le_of_pow_le_pow_left₀ hj0 (by positivity) hpow_le)
      have hcomp := norm_iteratedFDeriv_comp_le' (Set.subset_univ _) uniqueDiffOn_univ
        hg.contDiffOn hf.1 (by simp) x (C := Cg) (D := K) (fun i hi ↦ by
          rw [iteratedFDerivWithin_univ]; exact hCg_bd i (hi.trans hj) (f x) (hfK x)) hD
      exact hcomp.trans_eq (by rw [hKn]; ring)
  refine ⟨hsb, ?_⟩
  calc Dynamics.cNorm k (g ∘ f)
      = ∑ j ∈ Finset.range (k + 1), Dynamics.derivSup j (g ∘ f) := rfl
    _ ≤ ∑ j ∈ Finset.range (k + 1), C * Dynamics.derivSup j f :=
        Finset.sum_le_sum fun j hj ↦ hj_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = C * Dynamics.cNorm k f := by rw [← Finset.mul_sum]; rfl

/-- Smooth boundedness and linear `C^r` bound for `su2Exp (B ·) - 1` when `cNorm 0 B ≤ 1 / 16`. -/
theorem cNorm_coe_su2Exp_sub_one_le (r : ℕ) :
    ∃ C > 0, ∀ (B : ℝ → ℝ × ℂ), Dynamics.IsSmoothBounded B → Dynamics.cNorm 0 B ≤ 1 / 16 →
      Dynamics.IsSmoothBounded
        (fun x ↦ (Dynamics.su2Exp (B x).1 (B x).2 : Matrix (Fin 2) (Fin 2) ℂ) - 1) ∧
      Dynamics.cNorm r
        (fun x ↦ (Dynamics.su2Exp (B x).1 (B x).2 : Matrix (Fin 2) (Fin 2) ℂ) - 1) ≤
          C * Dynamics.cNorm r B := by
  let g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦
    (Dynamics.su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := Dynamics.contDiff_coe_su2Exp.sub contDiff_const
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨C, hC, hbd⟩ := cNorm_comp_ball_small_le hg_sm hg0 r
  exact ⟨C, hC, fun B hB hB0 ↦ hbd B hB hB0⟩

end MatrixExpTame

end ZeroLossTame


end Papers.arxiv_2602_08514
