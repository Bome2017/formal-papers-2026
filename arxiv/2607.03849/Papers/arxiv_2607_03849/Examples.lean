module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.BoundedSAS
public import Papers.arxiv_2607_03849.LPVForgetting

/-!
# Concrete Non-Commuting Witness Systems across SLS, SAS, LPV-SSA, and LSS

Constructs explicit 2-state non-commuting matrix systems demonstrating the joint satisfiability of
minimality, span-reachability/affine-reachability, observability, Hankel rank, GUES, UED/UD,
UEF/UF, $\psi$-boundedness, `IRR-UED`/`IRR-UD`, and exponential $\ell_\infty$-forgetting across
state-linear, $\psi$-bounded state-affine, LPV-SSA, and linear switched systems.

## Main declarations

- `Papers.arxiv_2607_03849.witnessA0`, `Papers.arxiv_2607_03849.witnessA1`:
  non-commuting $2 \times 2$ real contraction matrices with `l2Norm ≤ 1 / 2`.
- `Papers.arxiv_2607_03849.witnessA0_mul_witnessA1_ne`: proof that `witnessA0 * witnessA1 ≠
  witnessA1 * witnessA0`.
- `Papers.arxiv_2607_03849.l2Norm_witnessA0_le`,
  `Papers.arxiv_2607_03849.l2Norm_witnessA1_le`: spectral norm bounds `≤ 1 / 2`.
- `Papers.arxiv_2607_03849.witness_sls_sas_psiBounded`: concrete 2-state non-commuting
  $\psi$-bounded SAS and associated SLS witness satisfying all realization, minimality, Hankel
  rank `2`, and `1 / 2`-exponential stability/forgetting properties jointly.
- `Papers.arxiv_2607_03849.witness_lpv_and_lss`: concrete 2-state non-commuting LPV-SSA over
  `stdSimplexSet 2` and LSS over `lssSchedulingSet 2` satisfying all realization, minimality,
  Hankel rank `2`, `1 / 2`-GUES, `IRR-UED`, and exponential $\ell_\infty$-forgetting properties
  jointly.

## Source correspondence

Concrete non-commuting 2-state witness systems illustrating the joint realization, stability, and
forgetting frameworks of Sections 3–4 of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. Non-Commuting Contracting 2x2 Witness Matrices -/

/-- First non-commuting contracting $2 \times 2$ witness matrix. -/
def witnessA0 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 1 / 8; 0, 1 / 8]

/-- Unfolded definition of `witnessA0`. -/
theorem witnessA0_def :
    witnessA0 = !![(1 / 4 : ℝ), 1 / 8; 0, 1 / 8] := by rfl

/-- Second non-commuting contracting $2 \times 2$ witness matrix. -/
def witnessA1 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 8 : ℝ), 0; 1 / 8, 1 / 4]

/-- Unfolded definition of `witnessA1`. -/
theorem witnessA1_def :
    witnessA1 = !![(1 / 8 : ℝ), 0; 1 / 8, 1 / 4] := by rfl

/-- The witness matrices `witnessA0` and `witnessA1` do not commute (`1 / 32 ≠ 1 / 64` in entry
`(0, 1)`). -/
theorem witnessA0_mul_witnessA1_ne :
    witnessA0 * witnessA1 ≠ witnessA1 * witnessA0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [witnessA0, witnessA1, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01
  norm_num at h01

/-- Spectral norm bound `l2Norm witnessA0 ≤ 1 / 2`. -/
theorem l2Norm_witnessA0_le : l2Norm witnessA0 ≤ 1 / 2 := by
  refine le_trans (l2Norm_le_sum_abs witnessA0) ?_
  simp only [witnessA0, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Spectral norm bound `l2Norm witnessA1 ≤ 1 / 2`. -/
theorem l2Norm_witnessA1_le : l2Norm witnessA1 ≤ 1 / 2 := by
  refine le_trans (l2Norm_le_sum_abs witnessA1) ?_
  simp only [witnessA1, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private lemma l2Norm_wordProd_le_pow {U : Type*} {n : ℕ}
    (A : U → Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ u, l2Norm (A u) ≤ r) (w : List U) :
    l2Norm (wordProd A w) ≤ r ^ w.length := by
  induction w with
  | nil => simp [wordProd_nil, l2Norm_one_le]
  | cons u w ih =>
    rw [wordProd_cons, List.length_cons, pow_succ]
    exact (l2Norm_mul _ _).trans (mul_le_mul ih (hA u) (l2Norm_nonneg _) (pow_nonneg hr _))

private lemma span_single_fin2_eq_top {S : Set (Fin 2 → ℝ)}
    (h0 : Pi.single 0 (1 : ℝ) ∈ S) (h1 : Pi.single 1 (1 : ℝ) ∈ S) :
    Submodule.span ℝ S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1))

/-! ### 2. Concrete 2-State SAS, psi-Bounded SAS, and Associated SLS Witness -/

/-- Concrete 2-state non-commuting $\psi$-bounded SAS witness satisfying all realization,
minimality, Hankel rank `2`, GUES, UED/UD, UEF/UF, and finite Hankel matrix rank properties
jointly with decay rate `1 / 2`. -/
theorem witness_sls_sas_psiBounded :
    let S_sas : SAS (Fin 2) 2 1 :=
      { A := ![witnessA0, witnessA1]
        b := ![fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 1 then 1 else 0]
        x₀ := 0
        C := !![1, 0]
        d := 0 }
    let H_sas : List (Fin 2) → Fin 1 → ℝ := fun w ↦
      S_sas.C *ᵥ S_sas.toSSR.state S_sas.x₀ w + S_sas.d
    let ψ : Fin 2 → Fin 2 → ℝ :=
      ![fun q ↦ if q = 0 then 1 else 0, fun q ↦ if q = 1 then 1 else 0]
    S_sas.IsPsiBounded ψ ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range ψ) ∧
      S_sas.Realizes H_sas ∧
      S_sas.toSSR.IsAffineReachable ∧
      S_sas.toSSR.IsObservable ∧
      S_sas.IsMinimal H_sas ∧
      S_sas.IsMinimalPsiBounded ψ H_sas ∧
      S_sas.assocSLS.IsMinimal (assocΨ H_sas) ∧
      S_sas.assocSLS.IsGUESWith (1 / 2) ∧
      IsUEDWith (assocΨ H_sas) (1 / 2) ∧
      IsUD (assocΨ H_sas) ∧
      S_sas.IsGUESWith (1 / 2) ∧
      IsUEFWith H_sas (1 / 2) ∧
      IsUF H_sas ∧
      IsBoundedOfType ψ H_sas ∧
      FiniteHankelMatrixRank ψ H_sas ∧
      Module.Finite ℝ (hankelSpace (assocΨ H_sas)) ∧
      hankelRank (assocΨ H_sas) = 2 := by
  intro S_sas H_sas ψ
  have hli : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    fin_cases q
    · have h0 := congrFun hc 0
      simpa [ψ, Fin.sum_univ_two] using h0
    · have h1 := congrFun hc 1
      simpa [ψ, Fin.sum_univ_two] using h1
  have hpsi : S_sas.IsPsiBounded ψ := by
    refine (SAS.isPsiBounded_def ψ S_sas).mpr ⟨one_pos, hli, S_sas.A, S_sas.b, fun x u ↦ ?_⟩
    fin_cases u <;> simp [S_sas, ψ, Fin.sum_univ_two]
  have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range ψ) := by
    have heq : (fun _ : Fin 2 ↦ (1 : ℝ)) = ψ 0 + ψ 1 := by
      ext q
      fin_cases q <;> simp [ψ]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hreal : S_sas.Realizes H_sas := (SAS.realizes_def S_sas H_sas).mpr fun _ ↦ rfl
  have hB0 : S_sas.assocSLS.B 0 = Pi.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [SAS.assocSLS_B, S_sas]
  have hB1 : S_sas.assocSLS.B 1 = Pi.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [SAS.assocSLS_B, S_sas]
  have hreach_sls : S_sas.assocSLS.toSSR.IsSpanReachable := by
    rw [SLS.isSpanReachable_iff]
    refine span_single_fin2_eq_top ?_ ?_
    · exact ⟨0, [], by rw [wordProd_nil, Matrix.one_mulVec, hB0]⟩
    · exact ⟨1, [], by rw [wordProd_nil, Matrix.one_mulVec, hB1]⟩
  have hreach : S_sas.toSSR.IsAffineReachable :=
    S_sas.isAffineReachable_iff_assocSLS.mpr hreach_sls
  have hobs_sls : S_sas.assocSLS.toSSR.IsObservable := by
    rw [SLS.isObservable_iff]
    intro x hx
    have hnil := congrFun (hx []) 0
    have hstep := congrFun (hx [0]) 0
    simp only [SAS.assocSLS_C, SAS.assocSLS_A_eq, wordProd_nil, wordProd_singleton,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, S_sas, witnessA0,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply] at hnil hstep
    norm_num at hnil hstep
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i <;> assumption
  have hobs : S_sas.toSSR.IsObservable := S_sas.isObservable_iff_assocSLS.mpr hobs_sls
  have hmin : S_sas.IsMinimal H_sas := (isMinimal_sas_iff S_sas H_sas hreal).mpr ⟨hreach, hobs⟩
  have hmin_psi : S_sas.IsMinimalPsiBounded ψ H_sas :=
    (SAS.isMinimalPsiBounded_def ψ S_sas H_sas).mpr
      ⟨hpsi, hreal, fun {n'} S' _ hS' ↦ ((SAS.isMinimal_def S_sas H_sas).mp hmin).2 S' hS'⟩
  have hmin_sls : S_sas.assocSLS.IsMinimal (assocΨ H_sas) := hmin.assocSLS
  have hgues_sls : S_sas.assocSLS.IsGUESWith (1 / 2) := by
    rw [SLS.isGUESWith_def]
    refine ⟨by norm_num, by norm_num, ⟨1, zero_le_one, fun u ↦ ?_⟩, 1, le_rfl, fun w ↦ ?_⟩
    · fin_cases u
      · dsimp; rw [hB0, euclidNorm_single]; norm_num
      · dsimp; rw [hB1, euclidNorm_single]; norm_num
    · rw [one_mul]
      refine l2Norm_wordProd_le_pow S_sas.assocSLS.A (r := 1 / 2) (by norm_num) (fun u ↦ ?_) w
      rw [SAS.assocSLS_A]
      fin_cases u
      · exact l2Norm_witnessA0_le
      · exact l2Norm_witnessA1_le
  have hued_assoc : IsUEDWith (assocΨ H_sas) (1 / 2) :=
    sls_guesWith_implies_isUEDWith S_sas.assocSLS (assocΨ H_sas)
      ((S_sas.realizes_iff_assocSLS H_sas).mp hreal).1 hgues_sls
  have hud_assoc : IsUD (assocΨ H_sas) := hued_assoc.isUD
  have hgues_sas : S_sas.IsGUESWith (1 / 2) := (SAS.isGUESWith_def S_sas (1 / 2)).mpr hgues_sls
  have huef : IsUEFWith H_sas (1 / 2) :=
    (isUEDWith_assocΨ_iff_isUEFWith H_sas (1 / 2)).mp hued_assoc
  have huf : IsUF H_sas := huef.isUF
  have hfm : FiniteHankelMatrixRank ψ H_sas :=
    (realizes_psiBounded_iff_of_one_mem_span ψ h1 H_sas).mp ⟨2, S_sas, hpsi, hreal⟩
  have hbd : IsBoundedOfType ψ H_sas := ((finiteHankelMatrixRank_def ψ H_sas).mp hfm).1
  have hfin : Module.Finite ℝ (hankelSpace (assocΨ H_sas)) :=
    (realizes_sas_iff_finite_hankelSpace H_sas).mp ⟨2, S_sas, hreal⟩
  have hrank : hankelRank (assocΨ H_sas) = 2 := (minimal_sas_dim_eq_hankelRank hmin).symm
  exact ⟨hpsi, h1, hreal, hreach, hobs, hmin, hmin_psi, hmin_sls, hgues_sls, hued_assoc,
    hud_assoc, hgues_sas, huef, huf, hbd, hfm, hfin, hrank⟩

/-! ### 3. Concrete 2-State LPV-SSA and LSS Witness -/

/-- Concrete 2-state non-commuting LPV-SSA witness over `stdSimplexSet 2` and LSS witness over
`lssSchedulingSet 2` satisfying all realization, minimality, Hankel rank `2`, `1 / 2`-GUES,
`IRR-UED`/`IRR-UD`, and exponential $\ell_\infty$-forgetting properties jointly. -/
theorem witness_lpv_and_lss :
    let S_lpv : LPVSSA 2 1 2 1 :=
      { A := ![witnessA0, witnessA1]
        B := ![fun i _ ↦ if i = 0 then 1 else 0, fun i _ ↦ if i = 1 then 1 else 0]
        C := ![fun _ j ↦ if j = 0 then 1 else 0, fun _ j ↦ if j = 1 then 1 else 0] }
    let P : Set (Fin 2 → ℝ) := stdSimplexSet 2
    let H_lpv : List (↥P × (Fin 1 → ℝ)) → (↥P × (Fin 1 → ℝ)) → Fin 1 → ℝ :=
      fun pref last ↦ (S_lpv.toSSR P).output 0 pref last
    let P_lss : Set (Fin 2 → ℝ) := lssSchedulingSet 2
    let H_lss : List (↥P_lss × (Fin 1 → ℝ)) → (↥P_lss × (Fin 1 → ℝ)) → Fin 1 → ℝ :=
      fun pref last ↦ (S_lpv.toSSR P_lss).output 0 pref last
    IsAdmissibleScheduling P ∧
      S_lpv.Realizes P H_lpv ∧
      IsIRRWith P H_lpv S_lpv.subMarkov ∧
      (S_lpv.toSSR P).IsSpanReachable ∧
      (S_lpv.toSSR P).IsObservable ∧
      S_lpv.IsMinimal P H_lpv ∧
      S_lpv.lpvAssocSLS.IsMinimal (lpvAssocΨ S_lpv.subMarkov) ∧
      S_lpv.IsGUESWith P (1 / 2) ∧
      IsIRR_UEDWith P S_lpv.subMarkov (1 / 2) ∧
      IsIRR_UD P S_lpv.subMarkov ∧
      IsLInfForgetting P H_lpv ∧
      IsExpLInfForgettingWith P H_lpv (1 / 2) ∧
      Module.Finite ℝ (hankelSpace (lpvAssocΨ S_lpv.subMarkov)) ∧
      hankelRank (lpvAssocΨ S_lpv.subMarkov) = 2 ∧
      IsAdmissibleScheduling P_lss ∧
      S_lpv.Realizes P_lss H_lss ∧
      S_lpv.IsMinimal P_lss H_lss ∧
      S_lpv.IsGUESWith P_lss (1 / 2) ∧
      IsExpLInfForgettingWith P_lss H_lss (1 / 2) := by
  intro S_lpv P H_lpv P_lss H_lss
  have hP : IsAdmissibleScheduling P := isAdmissibleScheduling_stdSimplexSet 2
  have hreal_lpv : S_lpv.Realizes P H_lpv :=
    (LPVSSA.realizes_def S_lpv P H_lpv).mpr fun _ _ _ ↦ by rw [LPVSSA.toSSR_B]
  have hIRR_lpv : IsIRRWith P H_lpv S_lpv.subMarkov := S_lpv.realizes_subMarkov P H_lpv hreal_lpv
  have hB0 : S_lpv.lpvAssocSLS.B (0, 0) = Pi.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [LPVSSA.lpvAssocSLS_B, S_lpv]
  have hB1 : S_lpv.lpvAssocSLS.B (1, 0) = Pi.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [LPVSSA.lpvAssocSLS_B, S_lpv]
  have hreach_assoc : S_lpv.lpvAssocSLS.toSSR.IsSpanReachable := by
    rw [SLS.isSpanReachable_iff]
    refine span_single_fin2_eq_top ?_ ?_
    · exact ⟨(0, 0), [], by rw [wordProd_nil, Matrix.one_mulVec, hB0]⟩
    · exact ⟨(1, 0), [], by rw [wordProd_nil, Matrix.one_mulVec, hB1]⟩
  have hreach_lpv : (S_lpv.toSSR P).IsSpanReachable :=
    (S_lpv.isSpanReachable_iff_assocSLS hP.single_mem).mpr hreach_assoc
  have hobs_assoc : S_lpv.lpvAssocSLS.toSSR.IsObservable := by
    rw [SLS.isObservable_iff]
    intro x hx
    have h0 := congrFun (hx []) (finProdFinEquiv (0, 0))
    have h1 := congrFun (hx []) (finProdFinEquiv (1, 0))
    rw [wordProd_nil, Matrix.one_mulVec] at h0 h1
    simp only [Matrix.mulVec, dotProduct, LPVSSA.lpvAssocSLS_C_apply, Fin.sum_univ_two,
      Pi.zero_apply, S_lpv] at h0 h1
    have hx0 : x 0 = 0 := by simpa using h0
    have hx1 : x 1 = 0 := by simpa using h1
    ext i
    fin_cases i <;> assumption
  have hobs_lpv : (S_lpv.toSSR P).IsObservable :=
    (S_lpv.isObservable_iff_assocSLS hP.single_mem).mpr hobs_assoc
  have hmin_lpv : S_lpv.IsMinimal P H_lpv :=
    (isMinimal_lpv_iff hP.single_mem S_lpv H_lpv hreal_lpv).mpr ⟨hreach_lpv, hobs_lpv⟩
  have hmin_assoc : S_lpv.lpvAssocSLS.IsMinimal (lpvAssocΨ S_lpv.subMarkov) :=
    (S_lpv.isMinimal_iff_assocSLS hP.single_mem H_lpv S_lpv.subMarkov hIRR_lpv).mp hmin_lpv
  have hgues_lpv : S_lpv.IsGUESWith P (1 / 2) := by
    rw [LPVSSA.isGUESWith_def]
    refine ⟨by norm_num, by norm_num, 1, le_rfl, fun t p ↦ ?_⟩
    rw [one_mul]
    refine (l2Norm_wordProd_le_pow (fun x : ↥P ↦ S_lpv.evalA x.1) (r := 1 / 2) (by norm_num)
      (fun q ↦ ?_) (List.ofFn p)).trans_eq (by rw [List.length_ofFn])
    have hq := (mem_stdSimplexSet_iff q.1).mp q.2
    have hq0 : 0 ≤ q.1 0 := hq.1 0
    have hq1 : 0 ≤ q.1 1 := hq.1 1
    have hsum : q.1 0 + q.1 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    rw [LPVSSA.evalA_def, Fin.sum_univ_two]
    calc l2Norm (q.1 0 • S_lpv.A 0 + q.1 1 • S_lpv.A 1)
        ≤ l2Norm (q.1 0 • S_lpv.A 0) + l2Norm (q.1 1 • S_lpv.A 1) := l2Norm_add_le _ _
      _ = q.1 0 * l2Norm witnessA0 + q.1 1 * l2Norm witnessA1 := by
          rw [l2Norm_smul, l2Norm_smul, abs_of_nonneg hq0, abs_of_nonneg hq1]; rfl
      _ ≤ q.1 0 * (1 / 2) + q.1 1 * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left l2Norm_witnessA0_le hq0)
            (mul_le_mul_of_nonneg_left l2Norm_witnessA1_le hq1)
      _ = 1 / 2 := by rw [← add_mul, hsum, one_mul]
  have hgues_assoc : S_lpv.lpvAssocSLS.IsGUESWith (1 / 2) :=
    (lpv_isGUESWith_iff_assocSLS S_lpv hP (1 / 2)).mp hgues_lpv
  have hued_assoc : IsUEDWith (lpvAssocΨ S_lpv.subMarkov) (1 / 2) :=
    sls_guesWith_implies_isUEDWith S_lpv.lpvAssocSLS (lpvAssocΨ S_lpv.subMarkov)
      hmin_assoc.1 hgues_assoc
  have hirr_ued_lpv : IsIRR_UEDWith P S_lpv.subMarkov (1 / 2) :=
    (isIRR_UEDWith_iff_isUEDWith hP S_lpv.subMarkov (1 / 2)).mpr hued_assoc
  have hirr_ud_lpv : IsIRR_UD P S_lpv.subMarkov := hirr_ued_lpv.isIRR_UD
  have hexp_for_lpv : IsExpLInfForgettingWith P H_lpv (1 / 2) :=
    isExpLInfForgettingWith_of_isIRR_UEDWith P H_lpv S_lpv.subMarkov hIRR_lpv hirr_ued_lpv
  have hfor_lpv : IsLInfForgetting P H_lpv := hexp_for_lpv.isLInfForgetting
  have hfin_lpv : Module.Finite ℝ (hankelSpace (lpvAssocΨ S_lpv.subMarkov)) :=
    (realizes_lpv_iff_finite_hankelSpace hP.single_mem H_lpv S_lpv.subMarkov hIRR_lpv).mp
      ⟨2, S_lpv, hreal_lpv⟩
  have hrank_lpv : hankelRank (lpvAssocΨ S_lpv.subMarkov) = 2 :=
    (minimal_sls_dim_eq_hankelRank S_lpv.lpvAssocSLS (lpvAssocΨ S_lpv.subMarkov) hmin_assoc).symm
  have hP_lss : IsAdmissibleScheduling P_lss := isAdmissibleScheduling_lssSchedulingSet 2
  have hreal_lss : S_lpv.Realizes P_lss H_lss :=
    (LPVSSA.realizes_def S_lpv P_lss H_lss).mpr fun _ _ _ ↦ by rw [LPVSSA.toSSR_B]
  have hIRR_lss : IsIRRWith P_lss H_lss S_lpv.subMarkov :=
    S_lpv.realizes_subMarkov P_lss H_lss hreal_lss
  have hmin_lss : S_lpv.IsMinimal P_lss H_lss :=
    (S_lpv.isMinimal_iff_assocSLS hP_lss.single_mem H_lss S_lpv.subMarkov hIRR_lss).mpr hmin_assoc
  have hgues_lss : S_lpv.IsGUESWith P_lss (1 / 2) :=
    (lpv_isGUESWith_iff_assocSLS S_lpv hP_lss (1 / 2)).mpr hgues_assoc
  have hirr_ued_lss : IsIRR_UEDWith P_lss S_lpv.subMarkov (1 / 2) :=
    (isIRR_UEDWith_iff_isUEDWith hP_lss S_lpv.subMarkov (1 / 2)).mpr hued_assoc
  have hexp_for_lss : IsExpLInfForgettingWith P_lss H_lss (1 / 2) :=
    isExpLInfForgettingWith_of_isIRR_UEDWith P_lss H_lss S_lpv.subMarkov hIRR_lss hirr_ued_lss
  exact ⟨hP, hreal_lpv, hIRR_lpv, hreach_lpv, hobs_lpv, hmin_lpv, hmin_assoc, hgues_lpv,
    hirr_ued_lpv, hirr_ud_lpv, hfor_lpv, hexp_for_lpv, hfin_lpv, hrank_lpv, hP_lss, hreal_lss,
    hmin_lss, hgues_lss, hexp_for_lss⟩

end

end Papers.arxiv_2607_03849
