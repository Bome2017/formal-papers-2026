module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27069.Defs

import Papers.arxiv_2605_27069.Examples
import Papers.arxiv_2605_27069.PenaltyWellPosed

/-!
# Babuška–Brezzi Equivalence, Perturbed `(2,2)` Penalty Systems, and Penalty Error Estimates

This module proves the Babuška–Brezzi well-posedness equivalence on real Hilbert spaces, the
generalized `(2,2)` block penalty perturbation theory, the penalty method error estimates across all
four stability regimes, the energy-norm error sharpenings with a genuine saddle-point counterexample
clarifying the nonsymmetric coercive case, and the Rayleigh-quotient lower bound on `leftAOrth`.

## Main declarations

- **Babuška–Brezzi equivalence**: `existsUnique_saddleSolution_iff`.
- **Generalized `(2,2)` block penalty perturbation**: `IsPenalizedCSolution`,
  `isPenalizedCSolution_def`, `mDC`, `mDC_def`, `mDC_pos`, `betaC`, `betaC_def`, `betaC_pos`,
  `existsUnique_penalizedCSolution_{gen,A1,A2,A3}`, `penalizedCSolution_bounds_{gen,A1,A2,A3}`.
- **Penalty method error estimates**: `penalized_error_{gen,A1,A2,A3}`.
- **Energy-norm bounds and nonsymmetric `(A2)` counterexample**: `penalized_error_energyNorm_A3`,
  `penalized_error_energyNorm_A2`, `nonsymmCoerciveWitness`, `nonsymmCoerciveWitness_def`,
  `nonsymmCoerciveWitness_apply`, `nonsymmCoerciveWitness_energyNorm_counterexample`.
- **Rayleigh-quotient lower bound**: `neg_one_div_eps0Gen_le_rayleigh_leftAOrth`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - Section 2, lines 399–438:
    `existsUnique_saddleSolution_iff`.
  - Section 3.1, Corollary 3.2, lines 1065–1190:
    `IsPenalizedCSolution`, `mDC`, `betaC`, `existsUnique_penalizedCSolution_{gen,A1,A2,A3}`,
    `penalizedCSolution_bounds_{gen,A1,A2,A3}`.
  - Section 3.2, Lemma 3.3, lines 1195–1301: `penalized_error_{gen,A1,A2,A3}`.
  - Section 3.2, Remark 3.1, lines 1303–1311: `penalized_error_energyNorm_{A3,A2}`,
    `nonsymmCoerciveWitness`, `nonsymmCoerciveWitness_energyNorm_counterexample`.
  - Section 7.2, lines 3126–3134:
    `neg_one_div_eps0Gen_le_rayleigh_leftAOrth`.

## Formalization Notes

- **Section 3.2, Remark 3.1 (lines 1303–1311 of `paper-ima.tex`, arXiv:2605.27069v1)**:
  Remark 3.1 states that under `(A2)` (`\ref{asmp:a-coercive-all}`), equipping `V` with the energy
  norm `|·|_a := √(a(·, ·))` yields `α̃_X = M_a = 1` in `\cref{eqn:saddle-perturb-error}`. Under
  `(A3)` (`a` symmetric), `a(·, ·)` is an inner product and Cauchy–Schwarz gives `M_a = 1`
  (`penalized_error_energyNorm_A3`). Under nonsymmetric `(A2)`, the skew-symmetric part vanishes on
  `|v|_a^2 = a(v, v)` while contributing to `a(u, v)`, giving continuity bound `M_a / α̃_X` on
  `(V, |·|_a)` (`penalized_error_energyNorm_A2`). On `V = ℝ²`, `Q = ℝ` with `D(x₀, x₁) = x₁` and
  `a(x, y) = x₀ y₀ + x₁ y₁ + 2 (x₀ y₁ - x₁ y₀)`, `nonsymmCoerciveWitness_energyNorm_counterexample`
  shows `|v|_a = ‖v‖`, `(A2)` with `α̃_X = 1`, `‖D‖ ≤ 1`, and `β_X = 1`, yet `1 < ‖a‖` and both
  unadjusted `(M_a = 1, α̃_X = 1)` error bounds fail strictly at `ε = 1`.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2605_27069

/-! ### 1. Babuška–Brezzi Well-Posedness Equivalence -/

section BabuskaBrezzi

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- **Babuška–Brezzi well-posedness equivalence**: on complete real Hilbert spaces `V` and `Q`,
the linear saddle-point problem admits a unique solution `(u, p) : V × Q` for every `(F, G)` if and
only if `IsSaddleWellPosed a D α β` holds for some constants `α, β : ℝ`. -/
theorem existsUnique_saddleSolution_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    (∀ (F : StrongDual ℝ V) (G : StrongDual ℝ Q),
      ∃! up : V × Q, IsSaddleSolution a D F G up.1 up.2) ↔
      ∃ α β : ℝ, IsSaddleWellPosed a D α β := by
  refine ⟨fun hsol ↦ ?_, fun ⟨α, β, hwp⟩ F G ↦ existsUnique_saddleSolution hwp F G⟩
  have hsurj : Function.Surjective D := fun q₀ ↦ by
    obtain ⟨⟨u, _⟩, hs, -⟩ := hsol 0 ((InnerProductSpace.toDual ℝ Q) q₀)
    refine ⟨u, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
    rw [inner_sub_left (𝕜 := ℝ), ((isSaddleSolution_def a D _ _ u _).mp hs).2 (D u - q₀),
      InnerProductSpace.toDual_apply_apply, sub_self]
  obtain ⟨β, -, hβ⟩ := dStar_satisfiesInfSupWith_of_surjective hsurj
  obtain ⟨R, hR_eq, -⟩ := exists_rightInverse_D hβ
  have hker : (aOnKer a D).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hz_apply (w : kerD D) : a z.1 w.1 = 0 := by
      have hz' : aOnKer a D z = 0 := hz; simpa [aOnKer_apply] using congr($hz' w)
    let p : Q := (InnerProductSpace.toDual ℝ Q).symm ((-a z.1).comp R)
    have hsol_zp : IsSaddleSolution a D 0 0 z.1 p := (isSaddleSolution_def a D 0 0 z.1 p).mpr
      ⟨fun v ↦ by
        have hv_ker : v - R (D v) ∈ kerD D := mem_kerD_iff.mpr (by rw [map_sub, hR_eq, sub_self])
        have haz : a z.1 v = a z.1 (R (D v)) :=
          sub_eq_zero.mp (by rw [← map_sub]; exact hz_apply ⟨v - R (D v), hv_ker⟩)
        have hp : ⟪D v, p⟫_ℝ = -a z.1 (R (D v)) :=
          (real_inner_comm p (D v)).trans InnerProductSpace.toDual_symm_apply
        simp only [zero_apply]; linarith, fun q ↦ by simp [mem_kerD_iff.mp z.2]⟩
    have h00 : IsSaddleSolution a D 0 0 (0 : V × Q).1 (0 : V × Q).2 := by
      simp [isSaddleSolution_def]
    exact Subtype.ext (congrArg Prod.fst ((hsol 0 0).unique (y₁ := (z.1, p)) hsol_zp h00))
  have hrange : (aOnKer a D).range = ⊤ := by
    rw [Submodule.eq_top_iff']; intro f
    let F : StrongDual ℝ V := f.comp (kerD D).orthogonalProjectionOnto
    obtain ⟨⟨u, _⟩, hs, -⟩ := hsol F 0; rw [isSaddleSolution_def] at hs
    refine ⟨⟨u, mem_kerD_iff_inner.mpr fun q ↦ by simpa using hs.2 q⟩, ?_⟩; ext w
    have hw_eq := hs.1 w.1; rw [mem_kerD_iff.mp w.2, inner_zero_left, add_zero] at hw_eq
    have hproj : (kerD D).orthogonalProjectionOnto w.1 = w :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr w.2)
    simpa [aOnKer_apply, F, hproj] using hw_eq
  let e : kerD D ≃L[ℝ] StrongDual ℝ (kerD D) :=
    ContinuousLinearEquiv.ofBijective (aOnKer a D) hker hrange
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hC_pos : 0 < C := by positivity
  have hα : (aOnKer a D).SatisfiesInfSupWith C⁻¹ := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨inv_pos.mpr hC_pos, fun z ↦ (inv_mul_le_iff₀ hC_pos).mpr ?_⟩
    calc ‖z‖ = ‖e.symm (e z)‖ := by rw [e.symm_apply_apply]
      _ = ‖e.symm (aOnKer a D z)‖ := rfl
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖aOnKer a D z‖ :=
          e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C * ‖aOnKer a D z‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  have hα_flip : (aOnKer a D).flip.SatisfiesInfSupWith C⁻¹ := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨inv_pos.mpr hC_pos, fun w ↦ ?_⟩
    by_cases hw : ‖w‖ = 0
    · rw [hw, mul_zero]; exact norm_nonneg _
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      let fw : StrongDual ℝ (kerD D) := (InnerProductSpace.toDual ℝ (kerD D)) w
      have hz_norm : ‖e.symm fw‖ ≤ C * ‖w‖ := (e.symm.toContinuousLinearMap.le_opNorm fw).trans <|
        ((InnerProductSpace.toDual ℝ (kerD D)).norm_map w).symm ▸
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg w)
      have hzw : (aOnKer a D).flip w (e.symm fw) = ‖w‖ ^ 2 := by
        change e (e.symm fw) w = ‖w‖ ^ 2; rw [e.apply_symm_apply]
        exact real_inner_self_eq_norm_sq w
      have hsq : ‖w‖ ^ 2 ≤ (C * ‖(aOnKer a D).flip w‖) * ‖w‖ := by
        calc ‖w‖ ^ 2 = (aOnKer a D).flip w (e.symm fw) := hzw.symm
          _ ≤ ‖(aOnKer a D).flip w‖ * ‖e.symm fw‖ :=
              ((Real.norm_eq_abs _).symm ▸ le_abs_self _).trans (((aOnKer a D).flip w).le_opNorm _)
          _ ≤ ‖(aOnKer a D).flip w‖ * (C * ‖w‖) := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
          _ = (C * ‖(aOnKer a D).flip w‖) * ‖w‖ := by ring
      rwa [inv_mul_le_iff₀ hC_pos, ← mul_le_mul_iff_left₀ hw_pos, ← sq]
  exact ⟨C⁻¹, β, isSaddleWellPosed_def a D C⁻¹ β ▸ ⟨hα, hα_flip, hβ⟩⟩

end BabuskaBrezzi

/-! ### 2. Perturbed `(2,2)` Block `c(p, q)` -/

section PerturbedBlock

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Variational solution predicate for the penalized saddle-point problem with `(2,2)` block `c`:
`a u v + ⟪D v, p⟫_ℝ = F v` (`∀ v : V`) and `⟪D u, q⟫_ℝ - ε * c p q = G q` (`∀ q : Q`). -/
def IsPenalizedCSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (c : Q →L[ℝ] Q →L[ℝ] ℝ)
    (ε : ℝ) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) : Prop :=
  (∀ v : V, a u v + ⟪D v, p⟫_ℝ = F v) ∧ (∀ q : Q, ⟪D u, q⟫_ℝ - ε * c p q = G q)

/-- Definitional unfolding of `IsPenalizedCSolution`. -/
lemma isPenalizedCSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (c : Q →L[ℝ] Q →L[ℝ] ℝ)
    (ε : ℝ) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) :
    IsPenalizedCSolution a D c ε F G u p =
      ((∀ v : V, a u v + ⟪D v, p⟫_ℝ = F v) ∧ (∀ q : Q, ⟪D u, q⟫_ℝ - ε * c p q = G q)) := by rfl

/-- Adjusted continuity constant `M_{D, c} = M_D / √κ_X` for a generalized `(2,2)` block `c`. -/
def mDC (M_D κ_X : ℝ) : ℝ := M_D / Real.sqrt κ_X

/-- Definitional unfolding of `mDC`. -/
lemma mDC_def (M_D κ_X : ℝ) : mDC M_D κ_X = M_D / Real.sqrt κ_X := by rfl

/-- Positivity of `mDC M_D κ_X` for `0 < M_D` and `0 < κ_X`. -/
lemma mDC_pos {M_D κ_X : ℝ} (hMD : 0 < M_D) (hκ : 0 < κ_X) : 0 < mDC M_D κ_X :=
  div_pos hMD (Real.sqrt_pos.mpr hκ)

/-- Adjusted inf–sup constant `β_{X, c} = β / √M_c` for a generalized `(2,2)` block `c`. -/
def betaC (β M_c : ℝ) : ℝ := β / Real.sqrt M_c

/-- Definitional unfolding of `betaC`. -/
lemma betaC_def (β M_c : ℝ) : betaC β M_c = β / Real.sqrt M_c := by rfl

/-- Positivity of `betaC β M_c` for `0 < β` and `0 < M_c`. -/
lemma betaC_pos {β M_c : ℝ} (hβ : 0 < β) (hMc : 0 < M_c) : 0 < betaC β M_c :=
  div_pos hβ (Real.sqrt_pos.mpr hMc)

section FormInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} {κ : ℝ}

private structure FormInnerSpace (_hB : SatisfiesA3 B κ) where val : E
private instance formInnerAddCommGroup (hB : SatisfiesA3 B κ) :
    AddCommGroup (FormInnerSpace hB) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := congrArg _ (add_assoc _ _ _)
  zero_add _ := congrArg _ (zero_add _); add_zero _ := congrArg _ (add_zero _)
  nsmul_zero _ := congrArg _ (zero_nsmul _); nsmul_succ _ _ := congrArg _ (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg _ (sub_eq_add_neg _ _); zsmul_zero' _ := congrArg _ (zero_zsmul _)
  zsmul_succ' _ _ := congrArg _ (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg _ (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg _ (neg_add_cancel _); add_comm _ _ := congrArg _ (add_comm _ _)
private instance formInnerModule (hB : SatisfiesA3 B κ) : Module ℝ (FormInnerSpace hB) where
  smul r x := ⟨r • x.val⟩; one_smul x := congrArg _ (one_smul ℝ x.val)
  mul_smul _ _ _ := congrArg _ (mul_smul _ _ _); smul_zero _ := congrArg _ (smul_zero _)
  smul_add _ _ _ := congrArg _ (smul_add _ _ _); add_smul _ _ _ := congrArg _ (add_smul _ _ _)
  zero_smul x := congrArg _ (zero_smul ℝ x.val)
private instance formInnerCore (hB : SatisfiesA3 B κ) :
    InnerProductSpace.Core ℝ (FormInnerSpace hB) where
  inner x y := B x.val y.val
  conj_inner_symm x y := by simpa using (isSymmForm_def B ▸ hB.symm) y.val x.val
  re_inner_nonneg x :=
    (mul_nonneg hB.satisfiesA2.pos.le (sq_nonneg ‖x.val‖)).trans (hB.satisfiesA2.coercive x.val)
  definite := fun ⟨v⟩ hx ↦ congrArg FormInnerSpace.mk <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (nonpos_of_mul_nonpos_right ((hB.satisfiesA2.coercive v).trans_eq hx)
      hB.satisfiesA2.pos) (sq_nonneg _)
  add_left x y z := by change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val; simp
  smul_left x y r := by change B (r • x.val) y.val = r * B x.val y.val; simp
private instance formInnerNormedAddCommGroup (hB : SatisfiesA3 B κ) :
    NormedAddCommGroup (FormInnerSpace hB) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
private instance formInnerInnerProductSpace (hB : SatisfiesA3 B κ) :
    InnerProductSpace ℝ (FormInnerSpace hB) := InnerProductSpace.ofCore (formInnerCore hB).toCore
private lemma formInner_inner_eq (hB : SatisfiesA3 B κ) (x y : FormInnerSpace hB) :
    ⟪x, y⟫_ℝ = B x.val y.val := rfl
private lemma formInner_norm_eq_sqrt (hB : SatisfiesA3 B κ) (x : FormInnerSpace hB) :
    ‖x‖ = Real.sqrt (B x.val x.val) := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← real_inner_self_eq_norm_sq, formInner_inner_eq]
private lemma formInner_norm_bounds {M : ℝ} (hB : SatisfiesA3 B κ) (hM_pos : 0 < M) (hM : ‖B‖ ≤ M)
    (x : FormInnerSpace hB) : Real.sqrt κ * ‖x.val‖ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt M * ‖x.val‖ := by
  rw [formInner_norm_eq_sqrt]; refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg x.val), ← Real.sqrt_mul hB.satisfiesA2.pos.le]
    exact Real.sqrt_le_sqrt (hB.satisfiesA2.coercive x.val)
  · rw [← Real.sqrt_sq (norm_nonneg x.val), ← Real.sqrt_mul hM_pos.le]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans
      ((abs_apply_le_of_opNorm_le hM x.val x.val).trans_eq (by ring)))
private def formInnerEquiv (hB : SatisfiesA3 B κ) : E ≃L[ℝ] FormInnerSpace hB :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := FormInnerSpace.mk, invFun := FormInnerSpace.val, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (‖B‖ + 1)) (Real.sqrt κ)⁻¹
    (fun x ↦ (formInner_norm_bounds hB (by positivity) (by linarith) ⟨x⟩).2) fun x ↦ by
      change ‖x.val‖ ≤ (Real.sqrt κ)⁻¹ * ‖x‖
      have h := (formInner_norm_bounds hB (by positivity : 0 < ‖B‖ + 1) (by linarith) x).1
      rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hB.satisfiesA2.pos)]; linarith
@[simp] private lemma formInnerEquiv_symm_apply (hB : SatisfiesA3 B κ) (x : FormInnerSpace hB) :
    (formInnerEquiv hB).symm x = x.val := rfl
private instance formInnerComplete [CompleteSpace E] (hB : SatisfiesA3 B κ) :
    CompleteSpace (FormInnerSpace hB) :=
  ((formInnerEquiv hB).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (formInnerEquiv hB).surjective).mp inferInstance
end FormInner

section PerturbedHilbert
variable [CompleteSpace V] [CompleteSpace Q]

omit [CompleteSpace V] in
private lemma c_space_setup {D : V →L[ℝ] Q} {c : Q →L[ℝ] Q →L[ℝ] ℝ} {κ_X M_c M_D β : ℝ}
    (hc : SatisfiesA3 c κ_X) (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (hMD_pos : 0 < M_D)
    (hMD : ‖D‖ ≤ M_D) (hβ : (DStar D).SatisfiesInfSupWith β) :
    ∃ Dc : V →L[ℝ] FormInnerSpace hc,
      (∀ (v : V) (q : Q), ⟪Dc v, (⟨q⟩ : FormInnerSpace hc)⟫_ℝ = ⟪D v, q⟫_ℝ) ∧
      kerD Dc = kerD D ∧ ‖Dc‖ ≤ mDC M_D κ_X ∧ (DStar Dc).SatisfiesInfSupWith (betaC β M_c) := by
  let e : Q ≃L[ℝ] FormInnerSpace hc := formInnerEquiv hc
  let R : FormInnerSpace hc ≃ₗᵢ[ℝ] StrongDual ℝ (FormInnerSpace hc) :=
    InnerProductSpace.toDual ℝ (FormInnerSpace hc)
  let Dc : V →L[ℝ] FormInnerSpace hc := R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ (FormInnerSpace hc) Q ℝ).flip e.symm.toContinuousLinearMap).comp
      (constraintForm D))
  have hDc_inner (v : V) (q : Q) : ⟪Dc v, (⟨q⟩ : FormInnerSpace hc)⟫_ℝ = ⟪D v, q⟫_ℝ := by
    change ⟪R.symm (((constraintForm D) v).comp e.symm.toContinuousLinearMap), ⟨q⟩⟫_ℝ = ⟪D v, q⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply]; exact constraintForm_apply D v q
  have hker : kerD Dc = kerD D := by
    ext v; rw [mem_kerD_iff_inner, mem_kerD_iff_inner]
    exact ⟨fun h q ↦ by rw [← hDc_inner v q]; exact h ⟨q⟩,
      fun h ⟨q'⟩ ↦ by rw [hDc_inner v q']; exact h q'⟩
  have hκ_pos : 0 < κ_X := hc.satisfiesA2.pos
  have hnorm_Dc : ‖Dc‖ ≤ mDC M_D κ_X := Dc.opNorm_le_bound (mDC_pos hMD_pos hκ_pos).le fun v ↦ by
    have hnb := (formInner_norm_bounds hc hMc_pos hMc (Dc v)).1
    have hsq : ‖Dc v‖ ^ 2 ≤ M_D * ‖v‖ * ‖(Dc v).val‖ := by
      calc ‖Dc v‖ ^ 2 = ⟪D v, (Dc v).val⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm.trans (hDc_inner v (Dc v).val)
        _ ≤ ‖D v‖ * ‖(Dc v).val‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (M_D * ‖v‖) * ‖(Dc v).val‖ := mul_le_mul_of_nonneg_right
            ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hMD (norm_nonneg v))) (norm_nonneg _)
        _ = M_D * ‖v‖ * ‖(Dc v).val‖ := by ring
    have hsqrt_pos : 0 < Real.sqrt κ_X := Real.sqrt_pos.mpr hκ_pos
    by_cases h0 : ‖Dc v‖ = 0
    · rw [h0]; exact mul_nonneg (mDC_pos hMD_pos hκ_pos).le (norm_nonneg v)
    · have hpos : 0 < ‖Dc v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : Real.sqrt κ_X * ‖Dc v‖ ^ 2 ≤ M_D * ‖v‖ * ‖Dc v‖ := by
        calc Real.sqrt κ_X * ‖Dc v‖ ^ 2 ≤ Real.sqrt κ_X * (M_D * ‖v‖ * ‖(Dc v).val‖) :=
              mul_le_mul_of_nonneg_left hsq hsqrt_pos.le
          _ = M_D * ‖v‖ * (Real.sqrt κ_X * ‖(Dc v).val‖) := by ring
          _ ≤ M_D * ‖v‖ * ‖Dc v‖ :=
              mul_le_mul_of_nonneg_left hnb (mul_nonneg hMD_pos.le (norm_nonneg v))
      rw [mDC_def, div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]; nlinarith
  have hβc : (DStar Dc).SatisfiesInfSupWith (betaC β M_c) := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨betaC_pos hβ.pos hMc_pos, fun q ↦ ?_⟩
    have hDStar_eq : DStar Dc q = DStar D q.val := by ext v; simp [DStar_apply, hDc_inner]
    have hsqrt_pos : 0 < Real.sqrt M_c := Real.sqrt_pos.mpr hMc_pos; rw [hDStar_eq]
    calc betaC β M_c * ‖q‖ ≤ betaC β M_c * (Real.sqrt M_c * ‖q.val‖) :=
          mul_le_mul_of_nonneg_left (formInner_norm_bounds hc hMc_pos hMc q).2
            (betaC_pos hβ.pos hMc_pos).le
      _ = β * ‖q.val‖ := by rw [betaC_def]; field_simp [hsqrt_pos.ne']
      _ ≤ ‖DStar D q.val‖ := beta_mul_norm_le_norm_DStar hβ q.val
  exact ⟨Dc, hDc_inner, hker, hnorm_Dc, hβc⟩
omit [CompleteSpace V] [CompleteSpace Q] in
private lemma dualNorm_c_le {c : Q →L[ℝ] Q →L[ℝ] ℝ} {κ_X M_c : ℝ}
    (hc : SatisfiesA3 c κ_X) (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (G : StrongDual ℝ Q) :
    ‖G.comp (formInnerEquiv hc).symm.toContinuousLinearMap‖ ≤ ‖G‖ / Real.sqrt κ_X := by
  have hsqrt_pos : 0 < Real.sqrt κ_X := Real.sqrt_pos.mpr hc.satisfiesA2.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg G) hsqrt_pos.le) fun q ↦ ?_
  have hnb := (formInner_norm_bounds hc hMc_pos hMc q).1
  calc ‖G q.val‖ ≤ ‖G‖ * (‖q‖ / Real.sqrt κ_X) := (G.le_opNorm q.val).trans <|
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hsqrt_pos).mpr (by linarith)) (norm_nonneg G)
    _ = ‖G‖ / Real.sqrt κ_X * ‖q‖ := by ring
omit [CompleteSpace V] [CompleteSpace Q] in
private lemma isPenalizedCSolution_iff_formInner {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {κ_X ε : ℝ} (hc : SatisfiesA3 c κ_X) (Dc : V →L[ℝ] FormInnerSpace hc)
    (hDc_inner : ∀ (v : V) (q : Q), ⟪Dc v, (⟨q⟩ : FormInnerSpace hc)⟫_ℝ = ⟪D v, q⟫_ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (u : V) (p : Q) :
    IsPenalizedCSolution a D c ε F G u p ↔ IsPenalizedSolution a Dc ε F
      (G.comp (formInnerEquiv hc).symm.toContinuousLinearMap) u ⟨p⟩ := by
  rw [isPenalizedCSolution_def, isPenalizedSolution_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ by rw [hDc_inner v p]; exact h1 v,
      fun ⟨q'⟩ ↦ by rw [hDc_inner u q', formInner_inner_eq]; exact h2 q'⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ by rw [← hDc_inner v p]; exact h1 v,
      fun q ↦ by simpa [hDc_inner u q, formInner_inner_eq] using h2 ⟨q⟩⟩⟩
omit [CompleteSpace V] [CompleteSpace Q] in
private lemma formInner_aOnKer_infSup {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {κ_X α : ℝ} (hc : SatisfiesA3 c κ_X)
    (Dc : V →L[ℝ] FormInnerSpace hc) (hker : kerD Dc = kerD D)
    (hα : (aOnKer a D).SatisfiesInfSupWith α) (hα' : (aOnKer a D).flip.SatisfiesInfSupWith α) :
    (aOnKer a Dc).SatisfiesInfSupWith α ∧ (aOnKer a Dc).flip.SatisfiesInfSupWith α := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff, ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨⟨hα.pos, fun z ↦ (hα.mul_norm_le ⟨z.1, hker ▸ z.2⟩).trans <|
      (aOnKer a D ⟨z.1, hker ▸ z.2⟩).opNorm_le_bound (norm_nonneg _) fun w ↦ by
        simpa [aOnKer_apply] using (aOnKer a Dc z).le_opNorm ⟨w.1, hker.symm ▸ w.2⟩⟩,
    ⟨hα'.pos, fun z ↦ (hα'.mul_norm_le ⟨z.1, hker ▸ z.2⟩).trans <|
      ((aOnKer a D).flip ⟨z.1, hker ▸ z.2⟩).opNorm_le_bound (norm_nonneg _) fun w ↦ by
        simpa [aOnKer_apply] using ((aOnKer a Dc).flip z).le_opNorm ⟨w.1, hker.symm ▸ w.2⟩⟩⟩
omit [CompleteSpace V] [CompleteSpace Q] in
private lemma penalizedC_bounds_of_formInner {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {κ_X M_c C1 C2 C3 C4 ε : ℝ} (hc : SatisfiesA3 c κ_X)
    (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (Dc : V →L[ℝ] FormInnerSpace hc)
    (hDc_inner : ∀ (v : V) (q : Q), ⟪Dc v, (⟨q⟩ : FormInnerSpace hc)⟫_ℝ = ⟪D v, q⟫_ℝ)
    (hker : kerD Dc = kerD D) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedCSolution a D c ε F G u p) (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D)
    (hu : u = z + zt)
    (hb : IsPenalizedSolution a Dc ε F (G.comp (formInnerEquiv hc).symm.toContinuousLinearMap)
        u ⟨p⟩ → z ∈ kerD Dc → zt ∈ leftAOrth a Dc → u = z + zt →
      ‖z‖ ≤ C1 * dualNormOn (kerD Dc) F ∧
        ‖zt‖ ≤ ε * C2 * dualNormOn (rightAOrth a Dc) F +
          C3 * ‖G.comp (formInnerEquiv hc).symm.toContinuousLinearMap‖ ∧
        ‖(⟨p⟩ : FormInnerSpace hc)‖ ≤ C3 * dualNormOn (rightAOrth a Dc) F +
          C4 * ‖G.comp (formInnerEquiv hc).symm.toContinuousLinearMap‖) :
    ‖z‖ ≤ C1 * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * C2 * dualNormOn (rightAOrth a D) F + (C3 / Real.sqrt κ_X) * ‖G‖ ∧
      ‖p‖ ≤ (C3 / Real.sqrt κ_X) * dualNormOn (rightAOrth a D) F + (C4 / κ_X) * ‖G‖ := by
  have hl_eq : leftAOrth a Dc = leftAOrth a D := by ext v; simp only [mem_leftAOrth_iff, hker]
  have hr_eq : rightAOrth a Dc = rightAOrth a D := by ext v; simp only [mem_rightAOrth_iff, hker]
  obtain ⟨hb1, hb2, hb3⟩ := hb ((isPenalizedCSolution_iff_formInner hc Dc hDc_inner F G u p).mp
    hsol) (hker.symm ▸ hz) (hl_eq.symm ▸ hzt) hu
  rw [hker] at hb1; rw [hr_eq] at hb2 hb3
  have hGc := dualNorm_c_le hc hMc_pos hMc G; have hκ_pos : 0 < κ_X := hc.satisfiesA2.pos
  have h1 : ‖p‖ * Real.sqrt κ_X ≤
      C3 * dualNormOn (rightAOrth a D) F + C4 * (‖G‖ / Real.sqrt κ_X) :=
    (mul_comm ‖p‖ _).trans_le <| (formInner_norm_bounds hc hMc_pos hMc ⟨p⟩).1.trans <| hb3.trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left hGc hC4) _
  exact ⟨hb1, (hb2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hGc hC3) _)).trans_eq
    (by ring), ((le_div_iff₀ (Real.sqrt_pos.mpr hκ_pos)).mpr h1).trans_eq
      (by rw [add_div, mul_div_assoc C4, div_div, Real.mul_self_sqrt hκ_pos.le]; ring)⟩
omit [CompleteSpace V] [CompleteSpace Q] in
private lemma existsUnique_penalizedCSolution_of_formInner {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {κ_X ε : ℝ} (hc : SatisfiesA3 c κ_X) (Dc : V →L[ℝ] FormInnerSpace hc)
    (hDc_inner : ∀ (v : V) (q : Q), ⟪Dc v, (⟨q⟩ : FormInnerSpace hc)⟫_ℝ = ⟪D v, q⟫_ℝ)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    (hex : ∃! up : V × FormInnerSpace hc, IsPenalizedSolution a Dc ε F
      (G.comp (formInnerEquiv hc).symm.toContinuousLinearMap) up.1 up.2) :
    ∃! up : V × Q, IsPenalizedCSolution a D c ε F G up.1 up.2 := by
  obtain ⟨⟨u, ⟨pv⟩⟩, hsol, huniq⟩ := hex
  refine ⟨(u, pv), (isPenalizedCSolution_iff_formInner hc Dc hDc_inner F G u pv).mpr hsol,
    fun ⟨u', p'⟩ h' ↦ ?_⟩
  cases huniq (u', ⟨p'⟩) ((isPenalizedCSolution_iff_formInner hc Dc hDc_inner F G u' p').mp h'); rfl

/-- Unique solvability of the `c`-penalized problem in the general well-posed case. -/
theorem existsUnique_penalizedCSolution_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a α β κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hwp : IsSaddleWellPosed a D α β) (hc : SatisfiesA3 c κ_X) (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < eps0Gen M_a α (betaC β M_c))
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) :
    ∃! up : V × Q, IsPenalizedCSolution a D c ε F G up.1 up.2 := by
  obtain ⟨Dc, hDc_inner, hker, -, hβc⟩ :=
    c_space_setup hc hMc_pos hMc (by positivity : 0 < ‖D‖ + 1) (by linarith) hwp.DStar_infSup
  obtain ⟨h1, h2⟩ := formInner_aOnKer_infSup hc Dc hker hwp.aOnKer_infSup hwp.aOnKer_flip_infSup
  exact existsUnique_penalizedCSolution_of_formInner hc Dc hDc_inner
    (existsUnique_penalizedSolution_gen hMa_pos hMa
      (isSaddleWellPosed_def a Dc α (betaC β M_c) ▸ ⟨h1, h2, hβc⟩) hε_nn hε_lt F _)

/-- Stability estimates for the `c`-penalized problem in the general well-posed case. -/
theorem penalizedCSolution_bounds_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a α β κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hwp : IsSaddleWellPosed a D α β) (hc : SatisfiesA3 c κ_X) (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < eps0Gen M_a α (betaC β M_c))
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedCSolution a D c ε F G u p) (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D)
    (hu : u = z + zt) :
    ‖z‖ ≤ c1Gen α * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2Gen M_a α (betaC β M_c) ε * dualNormOn (rightAOrth a D) F +
        (c3Gen M_a α (betaC β M_c) ε / Real.sqrt κ_X) * ‖G‖ ∧
      ‖p‖ ≤ (c3Gen M_a α (betaC β M_c) ε / Real.sqrt κ_X) * dualNormOn (rightAOrth a D) F +
        (c4Gen M_a α (betaC β M_c) ε / κ_X) * ‖G‖ := by
  obtain ⟨Dc, hDc_inner, hker, -, hβc⟩ :=
    c_space_setup hc hMc_pos hMc (by positivity : 0 < ‖D‖ + 1) (by linarith) hwp.DStar_infSup
  obtain ⟨h1, h2⟩ := formInner_aOnKer_infSup hc Dc hker hwp.aOnKer_infSup hwp.aOnKer_flip_infSup
  exact penalizedC_bounds_of_formInner hc hMc_pos hMc Dc hDc_inner hker
    (c3Gen_pos hMa_pos hwp.alpha_pos (betaC_pos hwp.beta_pos hMc_pos) hε_lt).le
    (c4Gen_pos hMa_pos hwp.alpha_pos (betaC_pos hwp.beta_pos hMc_pos) hε_lt).le hsol hz hzt hu
    (penalizedSolution_bounds_gen hMa_pos hMa
      (isSaddleWellPosed_def a Dc α (betaC β M_c) ▸ ⟨h1, h2, hβc⟩) hε_nn hε_lt)

/-- Unique solvability of the `c`-penalized problem under `(A1)` for all `ε ≥ 0`. -/
theorem existsUnique_penalizedCSolution_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a αt β κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hc : SatisfiesA3 c κ_X)
    (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (hε_nn : 0 ≤ ε) (F : StrongDual ℝ V)
    (G : StrongDual ℝ Q) : ∃! up : V × Q, IsPenalizedCSolution a D c ε F G up.1 up.2 := by
  obtain ⟨Dc, hDc_inner, hker, -, hβc⟩ :=
    c_space_setup hc hMc_pos hMc (by positivity : 0 < ‖D‖ + 1) (by linarith) hβ
  have hA1c : SatisfiesA1 a Dc αt := satisfiesA1_def a Dc αt ▸
    ⟨hA1.symm, hA1.pos, hA1.nonneg, fun _ hz ↦ hA1.coercive_on_ker (hker ▸ hz)⟩
  exact existsUnique_penalizedCSolution_of_formInner hc Dc hDc_inner
    (existsUnique_penalizedSolution_A1 hMa_pos hMa hA1c hβc hε_nn F _)

/-- Stability estimates for the `c`-penalized problem under `(A1)` for all `ε ≥ 0`. -/
theorem penalizedCSolution_bounds_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a αt β κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hc : SatisfiesA3 c κ_X)
    (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (hε_nn : 0 ≤ ε)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {u z zt : V} {p : Q}
    (hsol : IsPenalizedCSolution a D c ε F G u p) (hz : z ∈ kerD D) (hzt : zt ∈ leftAOrth a D)
    (hu : u = z + zt) :
    ‖z‖ ≤ c1A1 αt * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2A1 M_a αt (betaC β M_c) * dualNormOn (rightAOrth a D) F +
        (c3A1 M_a αt (betaC β M_c) / Real.sqrt κ_X) * ‖G‖ ∧
      ‖p‖ ≤ (c3A1 M_a αt (betaC β M_c) / Real.sqrt κ_X) * dualNormOn (rightAOrth a D) F +
        (c4A1 M_a (betaC β M_c) ε / κ_X) * ‖G‖ := by
  obtain ⟨Dc, hDc_inner, hker, -, hβc⟩ :=
    c_space_setup hc hMc_pos hMc (by positivity : 0 < ‖D‖ + 1) (by linarith) hβ
  have hA1c : SatisfiesA1 a Dc αt := satisfiesA1_def a Dc αt ▸
    ⟨hA1.symm, hA1.pos, hA1.nonneg, fun _ hz ↦ hA1.coercive_on_ker (hker ▸ hz)⟩
  exact penalizedC_bounds_of_formInner hc hMc_pos hMc Dc hDc_inner hker
    (c3A1_pos M_a αt (betaC_pos hβ.pos hMc_pos)).le
    (c4A1_pos hMa_pos (betaC_pos hβ.pos hMc_pos) hε_nn).le hsol hz hzt hu
    (penalizedSolution_bounds_A1 hMa_pos hMa hA1c hβc hε_nn)

/-- Unique solvability of the `c`-penalized problem under `(A2)` for all `ε ≥ 0`. -/
theorem existsUnique_penalizedCSolution_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a αt β κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hc : SatisfiesA3 c κ_X)
    (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (hε_nn : 0 ≤ ε) (F : StrongDual ℝ V)
    (G : StrongDual ℝ Q) : ∃! up : V × Q, IsPenalizedCSolution a D c ε F G up.1 up.2 := by
  obtain ⟨Dc, hDc_inner, -, -, hβc⟩ :=
    c_space_setup hc hMc_pos hMc (by positivity : 0 < ‖D‖ + 1) (by linarith) hβ
  exact existsUnique_penalizedCSolution_of_formInner hc Dc hDc_inner
    (existsUnique_penalizedSolution_A2 hMa_pos hMa hA2 hβc hε_nn F _)

/-- Stability estimates for the `c`-penalized problem under `(A2)` for all `ε ≥ 0`. -/
theorem penalizedCSolution_bounds_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a αt β M_D κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D) (hA2 : SatisfiesA2 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hc : SatisfiesA3 c κ_X) (hMc_pos : 0 < M_c)
    (hMc : ‖c‖ ≤ M_c) (hε_nn : 0 ≤ ε) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {u z zt : V} {p : Q} (hsol : IsPenalizedCSolution a D c ε F G u p) (hz : z ∈ kerD D)
    (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1A1 αt * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2A2 M_a αt (betaC β M_c) ε * dualNormOn (rightAOrth a D) F +
        (c3A2 M_a αt (betaC β M_c) (mDC M_D κ_X) ε / Real.sqrt κ_X) * ‖G‖ ∧
      ‖p‖ ≤ (c3A2 M_a αt (betaC β M_c) (mDC M_D κ_X) ε / Real.sqrt κ_X) *
          dualNormOn (rightAOrth a D) F + (c4A2 M_a αt (betaC β M_c) ε / κ_X) * ‖G‖ := by
  obtain ⟨Dc, hDc_inner, hker, hnorm_Dc, hβc⟩ := c_space_setup hc hMc_pos hMc hMD_pos hMD hβ
  exact penalizedC_bounds_of_formInner hc hMc_pos hMc Dc hDc_inner hker
    (c3A2_pos hMa_pos hA2.pos (betaC_pos hβ.pos hMc_pos) (mDC_pos hMD_pos hc.satisfiesA2.pos)
      hε_nn).le (c4A2_pos hMa_pos hA2.pos (betaC_pos hβ.pos hMc_pos) hε_nn).le hsol hz hzt hu
    (penalizedSolution_bounds_A2 hMa_pos hMa (mDC_pos hMD_pos hc.satisfiesA2.pos) hnorm_Dc
      hA2 hβc hε_nn)

/-- Unique solvability of the `c`-penalized problem under `(A3)` for all `ε ≥ 0`. -/
theorem existsUnique_penalizedCSolution_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a αt β κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hc : SatisfiesA3 c κ_X)
    (hMc_pos : 0 < M_c) (hMc : ‖c‖ ≤ M_c) (hε_nn : 0 ≤ ε) (F : StrongDual ℝ V)
    (G : StrongDual ℝ Q) : ∃! up : V × Q, IsPenalizedCSolution a D c ε F G up.1 up.2 :=
  existsUnique_penalizedCSolution_A1 hMa_pos hMa (hA3.satisfiesA1 (D := D)) hβ hc hMc_pos hMc
    hε_nn F G

/-- Stability estimates for the `c`-penalized problem under `(A3)` for all `ε ≥ 0`. -/
theorem penalizedCSolution_bounds_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {c : Q →L[ℝ] Q →L[ℝ] ℝ} {M_a αt β M_D κ_X M_c ε : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a)
    (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D) (hA3 : SatisfiesA3 a αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hc : SatisfiesA3 c κ_X) (hMc_pos : 0 < M_c)
    (hMc : ‖c‖ ≤ M_c) (hε_nn : 0 ≤ ε) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {u z zt : V} {p : Q} (hsol : IsPenalizedCSolution a D c ε F G u p) (hz : z ∈ kerD D)
    (hzt : zt ∈ leftAOrth a D) (hu : u = z + zt) :
    ‖z‖ ≤ c1A1 αt * dualNormOn (kerD D) F ∧
      ‖zt‖ ≤ ε * c2A3 M_a αt (betaC β M_c) ε * dualNormOn (rightAOrth a D) F +
        (c3A3 M_a αt (betaC β M_c) (mDC M_D κ_X) ε / Real.sqrt κ_X) * ‖G‖ ∧
      ‖p‖ ≤ (c3A3 M_a αt (betaC β M_c) (mDC M_D κ_X) ε / Real.sqrt κ_X) *
          dualNormOn (rightAOrth a D) F + (c4A1 M_a (betaC β M_c) ε / κ_X) * ‖G‖ := by
  obtain ⟨Dc, hDc_inner, hker, hnorm_Dc, hβc⟩ := c_space_setup hc hMc_pos hMc hMD_pos hMD hβ
  exact penalizedC_bounds_of_formInner hc hMc_pos hMc Dc hDc_inner hker
    (c3A3_pos hMa_pos hA3.satisfiesA2.pos (betaC_pos hβ.pos hMc_pos)
      (mDC_pos hMD_pos hc.satisfiesA2.pos) hε_nn).le
    (c4A1_pos hMa_pos (betaC_pos hβ.pos hMc_pos) hε_nn).le hsol hz hzt hu
    (penalizedSolution_bounds_A3 hMa_pos hMa (mDC_pos hMD_pos hc.satisfiesA2.pos) hnorm_Dc
      hA3 hβc hε_nn)
end PerturbedHilbert

/-! ### 3. Penalty Method Error Estimates -/

section PenaltyError
variable [CompleteSpace V] [CompleteSpace Q]

omit [CompleteSpace V] in
private lemma penalized_error_abstract {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a M_D α β ε C1 C2 C3 C4 : ℝ} (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D)
    (hwp : IsSaddleWellPosed a D α β) (hε_pos : 0 < ε) (hC2_nn : 0 ≤ C2)
    (hbounds : ∀ (F' : StrongDual ℝ V) (G' : StrongDual ℝ Q) (u' z' zt' : V) (p' : Q),
      IsPenalizedSolution a D ε F' G' u' p' → z' ∈ kerD D → zt' ∈ leftAOrth a D → u' = z' + zt' →
      ‖z'‖ ≤ C1 * dualNormOn (kerD D) F' ∧
        ‖zt'‖ ≤ ε * C2 * dualNormOn (rightAOrth a D) F' + C3 * ‖G'‖ ∧
        ‖p'‖ ≤ C3 * dualNormOn (rightAOrth a D) F' + C4 * ‖G'‖)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (huX : uX = zX + ztX)
    (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    zX = zE ∧
      ‖ztX - ztE‖ ≤ ε * min (C2 * (dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖))
        (c23 M_D C2 C3 * ‖pX‖) ∧
      ‖pX - pE‖ ≤ min (ε * C4 * ‖pX‖) ((M_a / β) * ‖ztX - ztE‖) := by
  rw [isSaddleSolution_def] at hsX; rw [isPenalizedSolution_def] at hsE
  let e : V := uX - uE; let r : Q := pX - pE
  let G_err : StrongDual ℝ Q := -(ε • (InnerProductSpace.toDual ℝ Q) pX)
  have hG_err_norm : ‖G_err‖ = ε * ‖pX‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, LinearIsometryEquiv.norm_map]
  have hsol_err : IsPenalizedSolution a D ε 0 G_err e r :=
    (isPenalizedSolution_def a D ε 0 G_err e r).mpr
      ⟨fun v ↦ by
        simp only [e, r, map_sub, sub_apply, inner_sub_right, zero_apply]
        linarith [hsX.1 v, hsE.1 v],
       fun q ↦ by
        simp only [e, r, G_err, map_sub, inner_sub_left, neg_apply, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply]; linarith [hsX.2 q, hsE.2 q]⟩
  have he_decomp : e = (zX - zE) + (ztX - ztE) := by
    change uX - uE = (zX - zE) + (ztX - ztE); rw [huX, huE]; abel
  have hzt_diff : ztX - ztE ∈ leftAOrth a D := Submodule.sub_mem _ hztX hztE
  obtain ⟨hbz, hbzt1, hbr1⟩ := hbounds 0 G_err e (zX - zE) (ztX - ztE) r hsol_err
    (Submodule.sub_mem _ hzX hzE) hzt_diff he_decomp
  simp only [dualNormOn_zero, mul_zero, zero_add, hG_err_norm] at hbz hbzt1 hbr1
  have hz_eq : zX = zE := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbz (norm_nonneg _)))
  have he_eq : e = ztX - ztE := by rw [he_decomp, hz_eq, sub_self, zero_add]
  have hbr2 : ‖r‖ ≤ (M_a / β) * ‖ztX - ztE‖ := by
    simpa [he_eq] using norm_multiplier_le_of_F_zero hMa hwp.DStar_infSup hsol_err
  let L : StrongDual ℝ V := -DStar D pX
  have hL_orth (zh : V) (hzh : zh ∈ rightAOrth a D) : L zh = a ztX zh - F zh := by
    have hL_eq : L zh = a uX zh - F zh := by
      change -DStar D pX zh = a uX zh - F zh; rw [DStar_apply]; linarith [hsX.1 zh]
    rw [hL_eq, huX, map_add, add_apply, (mem_rightAOrth_iff.mp hzh) zX hzX, zero_add]
  have hL_norm1 : dualNormOn (rightAOrth a D) L ≤ dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖ :=
    dualNormOn_le (add_nonneg (dualNormOn_nonneg _ _)
      (mul_nonneg ((norm_nonneg a).trans hMa) (norm_nonneg _))) fun zh hzh ↦ by
      rw [hL_orth zh hzh]
      calc |a ztX zh - F zh| ≤ M_a * ‖ztX‖ * ‖zh‖ + dualNormOn (rightAOrth a D) F * ‖zh‖ :=
            (abs_sub _ _).trans (add_le_add (abs_apply_le_of_opNorm_le hMa ztX zh)
              (abs_apply_le_dualNormOn hzh))
        _ = (dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖) * ‖zh‖ := by ring
  have hL_norm2 : dualNormOn (rightAOrth a D) L ≤ M_D * ‖pX‖ :=
    (dualNormOn_le_norm _ L).trans (by simpa [L, norm_neg] using norm_DStar_apply_le hMD pX)
  have hdec_err := (isPenalizedSolution_iff_decoupled hε_pos.ne' 0 G_err e r).mp hsol_err
  have hsol_L : IsPenalizedSolution a D ε L 0 e (ε⁻¹ • D e) :=
    (isPenalizedSolution_iff_decoupled hε_pos.ne' L 0 e (ε⁻¹ • D e)).mpr ⟨fun v ↦ by
      have hv := hdec_err.1 v
      simp only [zero_apply, zero_add, G_err, neg_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply] at hv
      simp only [zero_apply, mul_zero, add_zero, L, neg_apply, DStar_apply]
      rw [hv, real_inner_comm pX (D v)]; field_simp [hε_pos.ne'], by simp⟩
  have hbzt2 := (hbounds L 0 e 0 (ztX - ztE) (ε⁻¹ • D e) hsol_L (Submodule.zero_mem _)
    hzt_diff (by rw [zero_add, he_eq])).2.1
  simp only [norm_zero, mul_zero, add_zero] at hbzt2
  refine ⟨hz_eq, ?_, le_min (by linarith) hbr2⟩
  rw [mul_min_of_nonneg _ _ hε_pos.le, c23_def, min_mul_of_nonneg _ _ (norm_nonneg pX),
    mul_min_of_nonneg _ _ hε_pos.le]
  exact le_min ((hbzt2.trans (mul_le_mul_of_nonneg_left hL_norm1
      (mul_nonneg hε_pos.le hC2_nn))).trans_eq (by ring))
    (le_min ((hbzt2.trans (mul_le_mul_of_nonneg_left hL_norm2
      (mul_nonneg hε_pos.le hC2_nn))).trans_eq (by ring)) (by linarith))

/-- Penalty method error estimate in the general well-posed case (`0 < ε < eps0Gen M_a α β`). -/
theorem penalized_error_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D α β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D) (hwp : IsSaddleWellPosed a D α β)
    (hε_pos : 0 < ε) (hε_lt : ε < eps0Gen M_a α β) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {uX zX ztX uE zE ztE : V} {pX pE : Q} (hsX : IsSaddleSolution a D F G uX pX)
    (hsE : IsPenalizedSolution a D ε F G uE pE) (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D)
    (huX : uX = zX + ztX) (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    zX = zE ∧
      ‖ztX - ztE‖ ≤ ε * min (c2Gen M_a α β ε * (dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖))
        (c23 M_D (c2Gen M_a α β ε) (c3Gen M_a α β ε) * ‖pX‖) ∧
      ‖pX - pE‖ ≤ min (ε * c4Gen M_a α β ε * ‖pX‖) ((M_a / β) * ‖ztX - ztE‖) :=
  penalized_error_abstract hMa hMD hwp hε_pos (c2Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos
    hε_lt).le (fun _ _ _ _ _ _ ↦ penalizedSolution_bounds_gen hMa_pos hMa hwp hε_pos.le hε_lt)
    hsX hsE hzX hztX huX hzE hztE huE

/-- Penalty method error estimate under assumption `(A1)` for every `ε > 0`. -/
theorem penalized_error_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D αt β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD : ‖D‖ ≤ M_D) (hA1 : SatisfiesA1 a D αt)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε) {F : StrongDual ℝ V}
    {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (huX : uX = zX + ztX)
    (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    zX = zE ∧
      ‖ztX - ztE‖ ≤ ε * min (c2A1 M_a αt β * (dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖))
        (c23 M_D (c2A1 M_a αt β) (c3A1 M_a αt β) * ‖pX‖) ∧
      ‖pX - pE‖ ≤ min (ε * c4A1 M_a β ε * ‖pX‖) ((M_a / β) * ‖ztX - ztE‖) :=
  penalized_error_abstract hMa hMD (hA1.isSaddleWellPosed hβ) hε_pos (c2A1_pos M_a αt hβ.pos).le
    (fun _ _ _ _ _ _ ↦ penalizedSolution_bounds_A1 hMa_pos hMa hA1 hβ hε_pos.le)
    hsX hsE hzX hztX huX hzE hztE huE

/-- Penalty method error estimate under assumption `(A2)` for every `ε > 0`. -/
theorem penalized_error_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D αt β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (huX : uX = zX + ztX)
    (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    zX = zE ∧
      ‖ztX - ztE‖ ≤ ε * min (c2A2 M_a αt β ε * (dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖))
        (c23 M_D (c2A2 M_a αt β ε) (c3A2 M_a αt β M_D ε) * ‖pX‖) ∧
      ‖pX - pE‖ ≤ min (ε * c4A2 M_a αt β ε * ‖pX‖) ((M_a / β) * ‖ztX - ztE‖) :=
  penalized_error_abstract hMa hMD (hA2.isSaddleWellPosed hβ) hε_pos
    (c2A2_pos hMa_pos hA2.pos hβ.pos hε_pos.le).le
    (fun _ _ _ _ _ _ ↦ penalizedSolution_bounds_A2 hMa_pos hMa hMD_pos hMD hA2 hβ hε_pos.le)
    hsX hsE hzX hztX huX hzE hztE huE

/-- Penalty method error estimate under assumption `(A3)` for every `ε > 0`. -/
theorem penalized_error_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D αt β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (huX : uX = zX + ztX)
    (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    zX = zE ∧
      ‖ztX - ztE‖ ≤ ε * min (c2A3 M_a αt β ε * (dualNormOn (rightAOrth a D) F + M_a * ‖ztX‖))
        (c23 M_D (c2A3 M_a αt β ε) (c3A3 M_a αt β M_D ε) * ‖pX‖) ∧
      ‖pX - pE‖ ≤ min (ε * c4A1 M_a β ε * ‖pX‖) ((M_a / β) * ‖ztX - ztE‖) :=
  penalized_error_abstract hMa hMD ((hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ) hε_pos
    (c2A3_pos hMa_pos hA3.satisfiesA2.pos hβ.pos hε_pos.le).le
    (fun _ _ _ _ _ _ ↦ penalizedSolution_bounds_A3 hMa_pos hMa hMD_pos hMD hA3 hβ hε_pos.le)
    hsX hsE hzX hztX huX hzE hztE huE

/-! ### 4. Energy-Norm Sharpenings and Nonsymmetric `(A2)` Counterexample -/

omit [CompleteSpace V] [CompleteSpace Q] in
private lemma norm_le_energyNorm_div_sqrt {a : V →L[ℝ] V →L[ℝ] ℝ} {αt : ℝ}
    (hA2 : SatisfiesA2 a αt) (v : V) : ‖v‖ ≤ energyNorm a v / Real.sqrt αt := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hA2.pos), mul_comm, energyNorm_def,
    ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hA2.pos.le]
  exact Real.sqrt_le_sqrt (hA2.coercive v)
omit [CompleteSpace V] in
private lemma energy_space_setup {a s : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D αt β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D) (hs_A3 : SatisfiesA3 s αt)
    (hs_norm : ‖s‖ ≤ M_a) (hs_diag : ∀ v : V, s v v = a v v) (hβ : (DStar D).SatisfiesInfSupWith β)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (hzE : zE ∈ kerD D)
    (hztE : ztE ∈ leftAOrth a D) :
    let eV : V ≃L[ℝ] FormInnerSpace hs_A3 := formInnerEquiv hs_A3
    let aa := a.bilinearComp eV.symm.toContinuousLinearMap eV.symm.toContinuousLinearMap
    let Da := D.comp eV.symm.toContinuousLinearMap; let Fa := F.comp eV.symm.toContinuousLinearMap
    (∀ v : V, ‖(⟨v⟩ : FormInnerSpace hs_A3)‖ = energyNorm a v) ∧
      ‖Da‖ ≤ M_D / Real.sqrt αt ∧ (DStar Da).SatisfiesInfSupWith (β / Real.sqrt M_a) ∧
      IsSaddleSolution aa Da Fa G ⟨uX⟩ pX ∧ IsPenalizedSolution aa Da ε Fa G ⟨uE⟩ pE ∧
      (⟨zX⟩ : FormInnerSpace hs_A3) ∈ kerD Da ∧ (⟨ztX⟩ : FormInnerSpace hs_A3) ∈ leftAOrth aa Da ∧
      (⟨zE⟩ : FormInnerSpace hs_A3) ∈ kerD Da ∧ (⟨ztE⟩ : FormInnerSpace hs_A3) ∈ leftAOrth aa Da ∧
      dualNormOn (rightAOrth aa Da) Fa ≤ dualNormOn (rightAOrth a D) F / Real.sqrt αt := by
  intro eV aa Da Fa
  have hsqrtα_pos : 0 < Real.sqrt αt := Real.sqrt_pos.mpr hs_A3.satisfiesA2.pos
  have hsqrtM_pos : 0 < Real.sqrt M_a := Real.sqrt_pos.mpr hMa_pos
  have hDa_norm : ‖Da‖ ≤ M_D / Real.sqrt αt :=
    ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hMD_pos.le hsqrtα_pos.le) fun x ↦ by
      have hnb := (formInner_norm_bounds hs_A3 hMa_pos hs_norm x).1
      calc ‖D x.val‖ ≤ M_D * (‖x‖ / Real.sqrt αt) :=
            ((D.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hMD (norm_nonneg _))).trans
              (mul_le_mul_of_nonneg_left ((le_div_iff₀ hsqrtα_pos).mpr (by linarith)) hMD_pos.le)
        _ = M_D / Real.sqrt αt * ‖x‖ := by ring
  have hβa : (DStar Da).SatisfiesInfSupWith (β / Real.sqrt M_a) := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨div_pos hβ.pos hsqrtM_pos, fun q ↦ ?_⟩
    have hle : ‖DStar D q‖ ≤ Real.sqrt M_a * ‖DStar Da q‖ :=
      (DStar D q).opNorm_le_bound (mul_nonneg hsqrtM_pos.le (norm_nonneg _)) fun v ↦ by
        calc ‖DStar D q v‖ = ‖DStar Da q ⟨v⟩‖ := by simp [DStar_apply, Da, eV]
          _ ≤ ‖DStar Da q‖ * (Real.sqrt M_a * ‖v‖) := ((DStar Da q).le_opNorm ⟨v⟩).trans
              (mul_le_mul_of_nonneg_left (formInner_norm_bounds hs_A3 hMa_pos hs_norm ⟨v⟩).2
                (norm_nonneg _))
          _ = Real.sqrt M_a * ‖DStar Da q‖ * ‖v‖ := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hsqrtM_pos]; linarith [beta_mul_norm_le_norm_DStar hβ q]
  rw [isSaddleSolution_def] at hsX; rw [isPenalizedSolution_def] at hsE
  have hker_iff (w : FormInnerSpace hs_A3) : w ∈ kerD Da ↔ w.val ∈ kerD D := by
    simp [mem_kerD_iff, Da, eV]
  have hFa_dual : dualNormOn (rightAOrth aa Da) Fa ≤ dualNormOn (rightAOrth a D) F / Real.sqrt αt :=
    dualNormOn_le (div_nonneg (dualNormOn_nonneg _ _) hsqrtα_pos.le) fun w hw ↦ by
      have hw' : w.val ∈ rightAOrth a D := mem_rightAOrth_iff.mpr fun z hz ↦
        (mem_rightAOrth_iff.mp hw) ⟨z⟩ ((hker_iff ⟨z⟩).mpr hz)
      have hnb := (formInner_norm_bounds hs_A3 hMa_pos hs_norm w).1
      calc |F w.val| ≤ dualNormOn (rightAOrth a D) F * (‖w‖ / Real.sqrt αt) :=
            (abs_apply_le_dualNormOn hw').trans <| mul_le_mul_of_nonneg_left
              ((le_div_iff₀ hsqrtα_pos).mpr (by linarith)) (dualNormOn_nonneg _ _)
        _ = dualNormOn (rightAOrth a D) F / Real.sqrt αt * ‖w‖ := by ring
  exact ⟨fun v ↦ by rw [formInner_norm_eq_sqrt, hs_diag, energyNorm_def], hDa_norm, hβa,
    (isSaddleSolution_def aa Da Fa G ⟨uX⟩ pX).mpr ⟨fun v ↦ hsX.1 v.val, fun q ↦ hsX.2 q⟩,
    (isPenalizedSolution_def aa Da ε Fa G ⟨uE⟩ pE).mpr ⟨fun v ↦ hsE.1 v.val, fun q ↦ hsE.2 q⟩,
    (hker_iff ⟨zX⟩).mpr hzX,
    mem_leftAOrth_iff.mpr fun w hw ↦ (mem_leftAOrth_iff.mp hztX) w.val ((hker_iff w).mp hw),
    (hker_iff ⟨zE⟩).mpr hzE,
    mem_leftAOrth_iff.mpr fun w hw ↦ (mem_leftAOrth_iff.mp hztE) w.val ((hker_iff w).mp hw),
    hFa_dual⟩

/-- Energy-norm sharpening of the penalty error estimate under `(A3)`: equipping `V` with `a(·, ·)`
sets coercivity and continuity constants of `a` to `1`, replacing `(M_a, αt, M_D, β)` by
`(1, 1, M_D / √αt, β / √M_a)`. -/
theorem penalized_error_energyNorm_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D αt β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (huX : uX = zX + ztX)
    (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    let β_a := β / Real.sqrt M_a; let M_Da := M_D / Real.sqrt αt
    zX = zE ∧
      energyNorm a (ztX - ztE) ≤ ε * min
        (c2A3 1 1 β_a ε * (dualNormOn (rightAOrth a D) F / Real.sqrt αt + energyNorm a ztX))
        (c23 M_Da (c2A3 1 1 β_a ε) (c3A3 1 1 β_a M_Da ε) * ‖pX‖) ∧
      ‖ztX - ztE‖ ≤ energyNorm a (ztX - ztE) / Real.sqrt αt ∧
      ‖pX - pE‖ ≤ min (ε * c4A1 1 β_a ε * ‖pX‖) ((1 / β_a) * energyNorm a (ztX - ztE)) := by
  obtain ⟨hnorm_eq, hDa_norm, hβa, hsXa, hsEa, hzXa, hztXa, hzEa, hztEa, hFa_dual⟩ :=
    energy_space_setup hMa_pos hMD_pos hMD hA3 hMa (fun _ ↦ rfl) hβ hsX hsE hzX hztX hzE hztE
  let eV : V ≃L[ℝ] FormInnerSpace hA3 := formInnerEquiv hA3
  let aa := a.bilinearComp eV.symm.toContinuousLinearMap eV.symm.toContinuousLinearMap
  have haa_apply (x y : FormInnerSpace hA3) : aa x y = ⟪x, y⟫_ℝ := rfl
  have haa_norm : ‖aa‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
    simpa [haa_apply, Real.norm_eq_abs] using abs_real_inner_le_norm x y
  have haa_A3 : SatisfiesA3 aa 1 := by
    rw [satisfiesA3_def, isSymmForm_def, satisfiesA2_def]; exact ⟨fun x y ↦ real_inner_comm y x,
      zero_lt_one, fun x ↦ by rw [one_mul, haa_apply, real_inner_self_eq_norm_sq]⟩
  obtain ⟨h1, h2, h3⟩ := penalized_error_A3 zero_lt_one haa_norm
    (div_pos hMD_pos (Real.sqrt_pos.mpr hA3.satisfiesA2.pos)) hDa_norm haa_A3 hβa hε_pos hsXa hsEa
    hzXa hztXa (congrArg FormInnerSpace.mk huX) hzEa hztEa (congrArg FormInnerSpace.mk huE)
  have hstep : ‖(⟨ztX⟩ : FormInnerSpace hA3) - ⟨ztE⟩‖ = _ := hnorm_eq (ztX - ztE)
  refine ⟨congrArg FormInnerSpace.val h1, ?_, norm_le_energyNorm_div_sqrt hA3.satisfiesA2 _, ?_⟩
  · rw [hstep, hnorm_eq ztX, one_mul] at h2
    exact h2.trans <| mul_le_mul_of_nonneg_left (min_le_min_right _
      (mul_le_mul_of_nonneg_left (add_le_add_left hFa_dual _) (c2A3_pos zero_lt_one zero_lt_one
        (div_pos hβ.pos (Real.sqrt_pos.mpr hMa_pos)) hε_pos.le).le)) hε_pos.le
  · rwa [hstep] at h3

/-- Valid energy-norm penalty error estimate under `(A2)` (possibly nonsymmetric `a`): equipping `V`
with `(u, v) ↦ (a u v + a v u) / 2` induces `energyNorm a`, replacing `(M_a, αt, M_D, β)` by
`(M_a / αt, 1, M_D / √αt, β / √M_a)`. -/
theorem penalized_error_energyNorm_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_a M_D αt β ε : ℝ}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hMD_pos : 0 < M_D) (hMD : ‖D‖ ≤ M_D)
    (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) (hε_pos : 0 < ε)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX zX ztX uE zE ztE : V} {pX pE : Q}
    (hsX : IsSaddleSolution a D F G uX pX) (hsE : IsPenalizedSolution a D ε F G uE pE)
    (hzX : zX ∈ kerD D) (hztX : ztX ∈ leftAOrth a D) (huX : uX = zX + ztX)
    (hzE : zE ∈ kerD D) (hztE : ztE ∈ leftAOrth a D) (huE : uE = zE + ztE) :
    let M_aa := M_a / αt; let β_a := β / Real.sqrt M_a; let M_Da := M_D / Real.sqrt αt
    zX = zE ∧
      energyNorm a (ztX - ztE) ≤ ε * min
        (c2A2 M_aa 1 β_a ε *
          (dualNormOn (rightAOrth a D) F / Real.sqrt αt + M_aa * energyNorm a ztX))
        (c23 M_Da (c2A2 M_aa 1 β_a ε) (c3A2 M_aa 1 β_a M_Da ε) * ‖pX‖) ∧
      ‖ztX - ztE‖ ≤ energyNorm a (ztX - ztE) / Real.sqrt αt ∧
      ‖pX - pE‖ ≤ min (ε * c4A2 M_aa 1 β_a ε * ‖pX‖) ((M_aa / β_a) * energyNorm a (ztX - ztE)) := by
  let s : V →L[ℝ] V →L[ℝ] ℝ := (2⁻¹ : ℝ) • (a + a.flip)
  have hs_apply (u v : V) : s u v = (a u v + a v u) / 2 := by
    simp only [s, smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]; ring
  have hs_diag (u : V) : s u u = a u u := by rw [hs_apply]; ring
  have hs_A3 : SatisfiesA3 s αt := by
    rw [satisfiesA3_def, isSymmForm_def, satisfiesA2_def]; exact ⟨fun u v ↦ by
      rw [hs_apply, hs_apply]; ring, hA2.pos, fun u ↦ by rw [hs_diag]; exact hA2.coercive u⟩
  have hs_norm : ‖s‖ ≤ M_a := ContinuousLinearMap.opNorm_le_bound _ hMa_pos.le fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMa_pos.le (norm_nonneg u)) fun v ↦ by
      rw [Real.norm_eq_abs, hs_apply, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith [abs_apply_le_of_opNorm_le hMa u v, abs_apply_le_of_opNorm_le hMa v u,
        abs_add_le (a u v) (a v u)]
  obtain ⟨hnorm_eq, hDa_norm, hβa, hsXa, hsEa, hzXa, hztXa, hzEa, hztEa, hFa_dual⟩ :=
    energy_space_setup hMa_pos hMD_pos hMD hs_A3 hs_norm hs_diag hβ hsX hsE hzX hztX hzE hztE
  let eV : V ≃L[ℝ] FormInnerSpace hs_A3 := formInnerEquiv hs_A3
  let aa := a.bilinearComp eV.symm.toContinuousLinearMap eV.symm.toContinuousLinearMap
  have hαt_pos : 0 < αt := hA2.pos; have hMaa_pos : 0 < M_a / αt := div_pos hMa_pos hαt_pos
  have hsqrtα_pos : 0 < Real.sqrt αt := Real.sqrt_pos.mpr hαt_pos
  have haa_norm : ‖aa‖ ≤ M_a / αt := ContinuousLinearMap.opNorm_le_bound _ hMaa_pos.le fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMaa_pos.le (norm_nonneg x)) fun y ↦ by
      have hx_le : ‖x.val‖ ≤ ‖x‖ / Real.sqrt αt := (le_div_iff₀ hsqrtα_pos).mpr
        (by linarith [(formInner_norm_bounds hs_A3 hMa_pos hs_norm x).1])
      have hy_le : ‖y.val‖ ≤ ‖y‖ / Real.sqrt αt := (le_div_iff₀ hsqrtα_pos).mpr
        (by linarith [(formInner_norm_bounds hs_A3 hMa_pos hs_norm y).1])
      calc ‖aa x y‖ = |a x.val y.val| := Real.norm_eq_abs _
        _ ≤ M_a * (‖x‖ / Real.sqrt αt) * (‖y‖ / Real.sqrt αt) :=
            (abs_apply_le_of_opNorm_le hMa x.val y.val).trans <|
              mul_le_mul (mul_le_mul_of_nonneg_left hx_le hMa_pos.le) hy_le (norm_nonneg _)
                (mul_nonneg hMa_pos.le (div_nonneg (norm_nonneg _) hsqrtα_pos.le))
        _ = (M_a / (Real.sqrt αt * Real.sqrt αt)) * ‖x‖ * ‖y‖ := by ring
        _ = M_a / αt * ‖x‖ * ‖y‖ := by rw [Real.mul_self_sqrt hαt_pos.le]
  have haa_A2 : SatisfiesA2 aa 1 := (satisfiesA2_def aa 1).mpr ⟨zero_lt_one, fun x ↦ by
    rw [one_mul, formInner_norm_eq_sqrt, hs_diag,
      Real.sq_sqrt ((mul_nonneg hαt_pos.le (sq_nonneg _)).trans (hA2.coercive x.val))]
    exact le_rfl⟩
  obtain ⟨h1, h2, h3⟩ := penalized_error_A2 hMaa_pos haa_norm (div_pos hMD_pos hsqrtα_pos)
    hDa_norm haa_A2 hβa hε_pos hsXa hsEa hzXa hztXa (congrArg FormInnerSpace.mk huX)
    hzEa hztEa (congrArg FormInnerSpace.mk huE)
  have hstep : ‖(⟨ztX⟩ : FormInnerSpace hs_A3) - ⟨ztE⟩‖ = _ := hnorm_eq (ztX - ztE)
  refine ⟨congrArg FormInnerSpace.val h1, ?_, norm_le_energyNorm_div_sqrt hA2 _, ?_⟩
  · rw [hstep, hnorm_eq ztX] at h2
    exact h2.trans <| mul_le_mul_of_nonneg_left (min_le_min_right _
      (mul_le_mul_of_nonneg_left (add_le_add_left hFa_dual _) (c2A2_pos hMaa_pos zero_lt_one
        (div_pos hβ.pos (Real.sqrt_pos.mpr hMa_pos)) hε_pos.le).le)) hε_pos.le
  · rwa [hstep] at h3
end PenaltyError
end PerturbedBlock

section NonsymmCounterexample

/-- Nonsymmetric coercive bilinear form
`(x, y) ↦ x 0 * y 0 + x 1 * y 1 + 2 * (x 0 * y 1 - x 1 * y 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def nonsymmCoerciveWitness : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) +
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) -
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0))

/-- Definitional unfolding of `nonsymmCoerciveWitness`. -/
lemma nonsymmCoerciveWitness_def :
    nonsymmCoerciveWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) +
        (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) -
          (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0)) := by rfl

@[simp, grind =]
lemma nonsymmCoerciveWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    nonsymmCoerciveWitness x y = x 0 * y 0 + x 1 * y 1 + 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [nonsymmCoerciveWitness_def]

/-- Complete saddle-point counterexample on `V = EuclideanSpace ℝ (Fin 2)` and `Q = ℝ` with
`D = EuclideanSpace.proj 1` and `a = nonsymmCoerciveWitness`: `(A2)` holds with constant `1` and
`energyNorm a v = ‖v‖`, `D` is surjective with `‖D‖ ≤ 1` and LBB constant `1`, yet `1 < ‖a‖` and at
`F = 0`, `G = id`, `ε = 1` both unadjusted `(M_a = 1, α̃ = 1)` error bounds fail strictly. -/
theorem nonsymmCoerciveWitness_energyNorm_counterexample :
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let uX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]; let pX : ℝ := -5
    let uE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 6]; let pE : ℝ := -5 / 6
    SatisfiesA2 nonsymmCoerciveWitness 1 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), energyNorm nonsymmCoerciveWitness v = ‖v‖) ∧
      1 < ‖nonsymmCoerciveWitness‖ ∧ Function.Surjective D ∧ ‖D‖ ≤ 1 ∧
      (DStar D).SatisfiesInfSupWith 1 ∧
      uX ∈ leftAOrth nonsymmCoerciveWitness D ∧ uE ∈ leftAOrth nonsymmCoerciveWitness D ∧
      IsSaddleSolution nonsymmCoerciveWitness D 0 (ContinuousLinearMap.id ℝ ℝ) uX pX ∧
      IsPenalizedSolution nonsymmCoerciveWitness D 1 0 (ContinuousLinearMap.id ℝ ℝ) uE pE ∧
      1 * min
        (c2A2 1 1 1 1 * (dualNormOn (rightAOrth nonsymmCoerciveWitness D) 0 +
          1 * energyNorm nonsymmCoerciveWitness uX))
        (c23 1 (c2A2 1 1 1 1) (c3A2 1 1 1 1 1) * ‖pX‖) <
        energyNorm nonsymmCoerciveWitness (uX - uE) ∧
      min (1 * c4A2 1 1 1 1 * ‖pX‖)
        ((1 / 1) * energyNorm nonsymmCoerciveWitness (uX - uE)) < ‖pX - pE‖ := by
  intro D uX pX uE pE
  have hdiag (v : EuclideanSpace ℝ (Fin 2)) : nonsymmCoerciveWitness v v = ‖v‖ ^ 2 := by
    rw [nonsymmCoerciveWitness_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change v 0 * v 0 + v 1 * v 1 + 2 * (v 0 * v 1 - v 1 * v 0) = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have henergy (v : EuclideanSpace ℝ (Fin 2)) : energyNorm nonsymmCoerciveWitness v = ‖v‖ := by
    rw [energyNorm_def, hdiag, Real.sqrt_sq (norm_nonneg v)]
  have hopNorm : 1 < ‖nonsymmCoerciveWitness‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hle := nonsymmCoerciveWitness.le_opNorm₂ e₀ e₁
    have hval : ‖nonsymmCoerciveWitness e₀ e₁‖ = 2 := by simp [e₀, e₁]
    have he : ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 := ⟨by simp [e₀], by simp [e₁]⟩
    rw [hval, he.1, he.2, mul_one, mul_one] at hle; linarith
  have hD_norm : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (D v)), ← Real.sqrt_sq (norm_nonneg v)]
    refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2; linarith [sq_nonneg ‖v 0‖]
  have hβ : (DStar D).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun q ↦ ?_⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    calc 1 * ‖q‖ = ‖DStar D q e₁‖ := by simp [DStar_apply, D, e₁]
      _ ≤ ‖DStar D q‖ := ((DStar D q).le_opNorm e₁).trans_eq (by simp [e₁])
  have huX_norm : ‖uX‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg uX), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [uX]; norm_num
  have hdiff_norm : ‖uX - uE‖ = (5 / 6 : ℝ) * Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg (uX - uE)), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hsq : ‖(uX - uE) 0‖ ^ 2 + ‖(uX - uE) 1‖ ^ 2 = ((5 / 6 : ℝ) * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; simp [uX, uE]; norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  refine ⟨satisfiesA2_def nonsymmCoerciveWitness 1 ▸ ⟨zero_lt_one, fun v ↦ by rw [one_mul, hdiag]⟩,
    henergy, hopNorm, fun q ↦ ⟨EuclideanSpace.single 1 q, by simp [D]⟩, hD_norm, hβ,
    mem_leftAOrth_iff.mpr fun z hz ↦ by
      have hz1 : z 1 = 0 := mem_kerD_iff.mp hz
      rw [nonsymmCoerciveWitness_apply, hz1]; simp [uX],
    mem_leftAOrth_iff.mpr fun z hz ↦ by
      have hz1 : z 1 = 0 := mem_kerD_iff.mp hz
      rw [nonsymmCoerciveWitness_apply, hz1]; simp [uE]; ring,
    (isSaddleSolution_def _ D 0 _ uX pX).mpr
      ⟨fun v ↦ by simp [uX, pX, D]; ring, fun q ↦ by simp [uX, D]⟩,
    (isPenalizedSolution_def _ D 1 0 _ uE pE).mpr
      ⟨fun v ↦ by simp [uE, pE, D]; ring, fun q ↦ by simp [uE, pE, D]; ring⟩,
    by
      rw [one_mul, dualNormOn_zero, zero_add, one_mul, henergy uX, henergy (uX - uE), huX_norm,
        hdiff_norm, show c2A2 1 1 1 1 = 1 / 2 by rw [c2A2_def, upsilonA2_def]; norm_num]
      exact (min_le_left _ _).trans_lt
        (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]),
    by
      have hp : ‖pX‖ = 5 ∧ ‖pX - pE‖ = 25 / 6 :=
        ⟨by simp [pX], by simp [pX, pE, Real.norm_eq_abs]; norm_num⟩
      rw [show c4A2 1 1 1 1 = 1 / 2 by rw [c4A2_def, upsilonA2_def]; norm_num, hp.1, hp.2]
      exact (min_le_left _ _).trans_lt (by norm_num)⟩
end NonsymmCounterexample

/-! ### 5. Rayleigh-Quotient Lower Bound on `leftAOrth` -/

section RayleighBound
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Lower bound on the Rayleigh quotient `a v v / ‖D v‖ ^ 2` over nonzero vectors
`v ∈ leftAOrth a D` under `0 < M_a`, `‖a‖ ≤ M_a`, and `IsSaddleWellPosed a D α β`. -/
theorem neg_one_div_eps0Gen_le_rayleigh_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    {v : V} (hv : v ∈ leftAOrth a D) (hv_ne : v ≠ 0) :
    D v ≠ 0 ∧ -(1 / eps0Gen M_a α β) ≤ a v v / ‖D v‖ ^ 2 := by
  have hDv_ne : D v ≠ 0 := fun h0 ↦ hv_ne ((Submodule.eq_bot_iff _).mp
    (kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup) v ⟨mem_kerD_iff.mpr h0, hv⟩)
  refine ⟨hDv_ne, (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hDv_ne))).mpr ?_⟩
  have hsq : ‖v‖ ^ 2 ≤ (upsilonGen M_a α / β) ^ 2 * ‖D v‖ ^ 2 := by
    simpa [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg v) (norm_leftAOrth_le_norm_D_gen hMa hwp hv) 2
  have hmul : M_a * ‖v‖ ^ 2 ≤ (1 / eps0Gen M_a α β) * ‖D v‖ ^ 2 := by
    rw [one_div, inv_eps0Gen]; simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsq hMa_pos.le
  have habs : |a v v| ≤ M_a * ‖v‖ ^ 2 := (abs_apply_le_of_opNorm_le hMa v v).trans_eq (by ring)
  linarith [(abs_le.mp habs).1]
end RayleighBound

end Papers.arxiv_2605_27069
end
