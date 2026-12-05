module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_06585.InterpolationRisk
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# `(DR-L2O)` Well-Posedness, Conic Differentiation Chain Rule, and Solution Method

This module formalizes Section 4.1 and Appendix C of Ranjan, Park, and Stellato (*Learning
Distributionally Robust First-Order Methods for Convex Optimization*, `arXiv:2605.06585v2`):
1. Well-posedness of `(DR-L2O)` (`\label{rem:well-posedness}`): a genuine `PepProgram 0 1`
   counterexample refuting unconditional continuity and attainment, paired with the sharp
   `HasPepPrimalSlater` continuity and attainment repair;
2. The Fréchet and Hilbert-gradient conic chain rule (Lemma 7 `\label{lem:chain_rule}`,
   `main.tex:2380–2397`) for parametric `(DRO-PEP-D)` differentiation and its bridge to `droRisk`
   under local dual optimality;
3. Algorithm 1 (`\label{alg:dr-l2o}`, `main.tex:2351–2368`): the mini-batch stochastic gradient
   update sequence `drL2OIter` driven by the conic chain-rule gradient `drL2OConicGrad`.

## Main declarations

* `ContinuousOnPepProgram`, `counterexample_rem_well_posedness`, `upperSemicontinuousOn_droRisk`,
  `lowerSemicontinuousOn_droRisk_of_hasPepPrimalSlater`,
  `continuousOn_droRisk_of_hasPepPrimalSlater`, `exists_isDrL2OOptimal_of_hasPepPrimalSlater`:
  well-posedness counterexample and `HasPepPrimalSlater` repair.
* `DroPepParamSpace`, `pepLinearParams`, `droPepInLinear`, `droPepInData`, `lem_chain_rule_fderiv`,
  `droPepAvgCLM`, `lem_chain_rule_fderiv_droPepDualObj`, `lem_chain_rule_hasGradientAt`:
  parametric conic differentiation chain rule.
* `IsDroPepDualOptimal`, `droRisk_eq_droPepDualObj_of_isDroPepDualOptimal`,
  `lem_chain_rule_droRisk_hasGradientAt`: dual optimality bridge from `droPepDualObj` to
  `droRisk` gradients.
* `drL2OConicGrad`, `drL2OIter`, `drL2OIter_step_hasGradientAt`,
  `exists_drL2O_chain_rule_and_alg_witness`: Algorithm 1 mini-batch stochastic gradient sequence,
  per-step gradient certification, and unconditional joint-hypothesis witness.

## Source correspondence

* Appendix C (`\label{appendix:solution}`, Remark 3 `\label{rem:well-posedness}`):
  `ContinuousOnPepProgram`, `counterexample_rem_well_posedness`, `upperSemicontinuousOn_droRisk`,
  `lowerSemicontinuousOn_droRisk_of_hasPepPrimalSlater`,
  `continuousOn_droRisk_of_hasPepPrimalSlater`, `exists_isDrL2OOptimal_of_hasPepPrimalSlater`.
* Section 4.1 and Appendix C (`\label{subsec:solution}`, Lemma 7 `\label{lem:chain_rule}`,
  `main.tex:2380–2397`): `DroPepParamSpace`, `pepLinearParams`, `droPepInLinear`,
  `droPepInData`, `lem_chain_rule_fderiv`, `droPepAvgCLM`,
  `lem_chain_rule_fderiv_droPepDualObj`, `lem_chain_rule_hasGradientAt`, `IsDroPepDualOptimal`,
  `droRisk_eq_droPepDualObj_of_isDroPepDualOptimal`, `lem_chain_rule_droRisk_hasGradientAt`.
* Appendix C Algorithm 1 (`\label{alg:dr-l2o}`, `main.tex:2351–2368`): `drL2OConicGrad`,
  `drL2OIter`, `drL2OIter_zero`, `drL2OIter_succ`, `drL2OIter_step_hasGradientAt`,
  `exists_drL2O_chain_rule_and_alg_witness`.

## Formalization notes

* Propositions 4–5 (`prop:well-posedness`, `prop:worst-case-continuous`, `arXiv:2605.06585v2`
  Appendix C; Remark 3 in v1) assert that
  continuity of `(A_m(θ), b_m(θ))` and `(Ĝ_i(θ), F̂_i(θ))` together with dual Slater feasibility
  of `(DRO-PEP-D)` for `ε > 0` over compact `Θ` suffices via Berge's maximum theorem for
  continuity of `θ ↦ R_ε(θ, P̂_N)` and existence of a minimizer on `Θ`. Without primal `(PEP)`
  Slater strict feasibility (`HasPepPrimalSlater`), the feasible set `Ξ^θ` can jump outward when
  an active interpolation constraint degenerates to zero: `counterexample_rem_well_posedness`
  exhibits a polynomial `PepProgram 0 1` family on `Θ = [0, 1]` with `N = 1`, `ε = 1`, and
  `ξHat θ 0 = 0 ∈ (P θ).xiSet` whose DRO risk satisfies `0 < R_1(θ) ≤ (1 - θ)^2` on `[0, 1)` and
  `R_1(1) = 1`, so `R_1` is discontinuous at `θ = 1` and `(DR-L2O)` has infimum `0` with no
  minimizer on `[0, 1]`. Adding `∀ θ ∈ Θ, HasPepPrimalSlater (P θ)` yields lower semicontinuity
  and repairs both continuity and attainment (`continuousOn_droRisk_of_hasPepPrimalSlater`,
  `exists_isDrL2OOptimal_of_hasPepPrimalSlater`).
* Lemma 7 (`\label{lem:chain_rule}`, `main.tex:2380–2397`) applies the chain rule to the
  conic-program solution map `T(S_θ, algo_θ(D_n))` of `(DRO-PEP-D)` together with the dual
  objective `L = droPepDualObj`. The formalization (`lem_chain_rule_fderiv`,
  `lem_chain_rule_fderiv_droPepDualObj`, `lem_chain_rule_droRisk_hasGradientAt`) takes the
  Fréchet differentiability of `T` and local dual optimality along `(P, algo)` as explicit
  hypotheses, reflecting the paper's invocation of external conic-differentiation solvers rather
  than proving a general conic-SDP implicit function theorem.
* Algorithm 1 (`\label{alg:dr-l2o}`, `main.tex:2351–2368`) computes the mini-batch gradient via
  Lemma 7 (`drL2OConicGrad`) and updates iterates via `AdamWUpdate`. `drL2OIter` formalizes the
  infinite sequence `k ↦ θ^k` for an abstract mini-batch schedule `batch : ℕ → Fin n → Ω` and
  step update `update : ℕ → E_Θ → E_Θ → E_Θ` (abstracting the stateful `AdamWUpdate` rule and
  the informal termination condition "until `θ^k` converges"), with `drL2OIter_step_hasGradientAt`
  certifying each gradient evaluation against the mini-batch DRO risk.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2605_06585

/-! ### 1. Well-posedness counterexample and `HasPepPrimalSlater` continuity repair -/

section WellPosedness

/-- Componentwise continuity of the data `(Aobj, bobj, A0, b0, c0, A, b)` of a parameterized
`(PEP)` conic program `P : α → PepProgram K M` over `Θ : Set α`. -/
def ContinuousOnPepProgram {α : Type*} [TopologicalSpace α] {K M : ℕ}
    (P : α → PepProgram K M) (Θ : Set α) : Prop :=
  ContinuousOn (fun θ ↦ (P θ).Aobj) Θ ∧ ContinuousOn (fun θ ↦ (P θ).bobj) Θ ∧
    ContinuousOn (fun θ ↦ (P θ).A0) Θ ∧ ContinuousOn (fun θ ↦ (P θ).b0) Θ ∧
    ContinuousOn (fun θ ↦ (P θ).c0) Θ ∧ (∀ m, ContinuousOn (fun θ ↦ (P θ).A m) Θ) ∧
    (∀ m, ContinuousOn (fun θ ↦ (P θ).b m) Θ)
lemma continuousOnPepProgram_def {α : Type*} [TopologicalSpace α] {K M : ℕ}
    (P : α → PepProgram K M) (Θ : Set α) :
    ContinuousOnPepProgram P Θ =
      (ContinuousOn (fun θ ↦ (P θ).Aobj) Θ ∧ ContinuousOn (fun θ ↦ (P θ).bobj) Θ ∧
        ContinuousOn (fun θ ↦ (P θ).A0) Θ ∧ ContinuousOn (fun θ ↦ (P θ).b0) Θ ∧
        ContinuousOn (fun θ ↦ (P θ).c0) Θ ∧ (∀ m, ContinuousOn (fun θ ↦ (P θ).A m) Θ) ∧
        (∀ m, ContinuousOn (fun θ ↦ (P θ).b m) Θ)) := by rfl
@[simp, grind =] lemma continuousOnPepProgram_iff {α : Type*} [TopologicalSpace α] {K M : ℕ}
    {P : α → PepProgram K M} {Θ : Set α} :
    ContinuousOnPepProgram P Θ ↔
      ContinuousOn (fun θ ↦ (P θ).Aobj) Θ ∧ ContinuousOn (fun θ ↦ (P θ).bobj) Θ ∧
        ContinuousOn (fun θ ↦ (P θ).A0) Θ ∧ ContinuousOn (fun θ ↦ (P θ).b0) Θ ∧
        ContinuousOn (fun θ ↦ (P θ).c0) Θ ∧ (∀ m, ContinuousOn (fun θ ↦ (P θ).A m) Θ) ∧
        (∀ m, ContinuousOn (fun θ ↦ (P θ).b m) Θ) := by rfl

private lemma continuousOn_sum {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {Θ : Set α} (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, ContinuousOn (f i) Θ) : ContinuousOn (fun θ ↦ ∑ i ∈ s, f i θ) Θ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simpa using continuousOn_const) fun a t hat ih hf ↦ ?_
  simp only [Finset.sum_insert hat]
  exact (hf a (Finset.mem_insert_self a t)).add
    (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_toLp_prod {α A B : Type*} [TopologicalSpace α]
    [TopologicalSpace A] [TopologicalSpace B] {Θ : Set α} {f : α → A} {g : α → B}
    (hf : ContinuousOn f Θ) (hg : ContinuousOn g Θ) :
    ContinuousOn (fun θ ↦ WithLp.toLp 2 (f θ, g θ)) Θ :=
  (WithLp.prod_continuous_toLp (p := 2) (α := A) (β := B)).comp_continuousOn (hf.prodMk hg)

private lemma exists_isDroPepDualFeasible {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    ∃ v : DroPepDualVar K M N, IsDroPepDualFeasible P ξHat ε v := by
  obtain ⟨w, hw⟩ := exists_genDroDualFeasible P
    (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε
  rw [genDroDualFeasible_iff] at hw
  simp only [map_zero, zero_apply, sub_zero] at hw
  exact ⟨⟨w.s, w.τ, w.X, w.Y, w.y, w.lam⟩, (isDroPepDualFeasible_iff _ _ _ _).mpr
    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩⟩

private lemma droRisk_le_droPepDualObj_of_feasible {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) {v : DroPepDualVar K M N}
    (hv : IsDroPepDualFeasible P ξHat ε v) :
    droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj ≤ droPepDualObj v := by
  let h0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0) := 0
  have hset : genPepXiSet P h0 = P.xiSet := by ext ξ; simp [h0, ProperCone.mem_psdCone_iff]
  let w : GenDroDualTuple K M N 0 := ⟨v.s, v.τ, v.X, v.Y, v.y, fun _ ↦ 0, v.lam⟩
  have hw : genDroDualFeasible P h0 ξHat ε w := by
    rw [isDroPepDualFeasible_iff] at hv; rw [genDroDualFeasible_iff]
    have hH : ∀ i : Fin N, (0 : Matrix.SymmFrobenius (Fin 0)) ∈ ProperCone.psdCone (Fin 0) :=
      fun _ ↦ (ProperCone.psdCone (Fin 0)).zero_mem
    simpa [w, h0, hH] using hv
  have hle := genDro_droRisk_le_of_feasible P h0 hN hε (fun i ↦ hset.symm ▸ hξ i) hw
  simpa [hset, w, genDroDualObj_apply, droPepDualObj_apply] using hle

private lemma droPepPrimalVal_eq_of_isDroPepPrimalOptimal {K M N : ℕ} {P : PepProgram K M}
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} {ξ : Fin N → LiftedSpace K}
    (h : IsDroPepPrimalOptimal P ξHat ε ξ) :
    droPepPrimalVal P ξHat ε = droPepPrimalObj P ξ := by
  obtain ⟨hfeas, hmax⟩ := (isDroPepPrimalOptimal_iff P ξHat ε ξ).mp h
  rw [droPepPrimalVal_def]
  exact le_antisymm (csSup_le ⟨_, ξ, hfeas, rfl⟩ fun _ ⟨ξ', hξ', hEq⟩ ↦ hEq ▸ hmax ξ' hξ')
    (le_csSup ⟨_, fun _ ⟨ξ', hξ', hEq⟩ ↦ hEq ▸ hmax ξ' hξ'⟩ ⟨ξ, hfeas, rfl⟩)

/-- Counterexample to unconditional continuity and minimum attainment of `(DR-L2O)` without primal
`(PEP)` Slater feasibility: there exist a continuously parameterized `P : ℝ → PepProgram 0 1` and
continuous feasible sample `ξHat : ℝ → Fin 1 → LiftedSpace 0` on compact `Θ = [0, 1]` at radius
`ε = 1 > 0` such that `θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) 1 (P θ).obj` is
discontinuous on `[0, 1]` and `(DR-L2O)` admits no minimizer on `[0, 1]`. -/
theorem counterexample_rem_well_posedness :
    ∃ (P : ℝ → PepProgram 0 1) (ξHat : ℝ → Fin 1 → LiftedSpace 0),
      IsCompact (Set.Icc (0 : ℝ) 1) ∧ (Set.Icc (0 : ℝ) 1).Nonempty ∧
        ContinuousOnPepProgram P (Set.Icc 0 1) ∧
        (∀ i, ContinuousOn (fun θ ↦ ξHat θ i) (Set.Icc 0 1)) ∧
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ i, ξHat θ i ∈ (P θ).xiSet) ∧
        ¬ ContinuousOn
          (fun θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) 1 (P θ).obj)
          (Set.Icc 0 1) ∧
        ¬ ∃ θ_star, IsDrL2OOptimal (Set.Icc 0 1) (fun θ ↦ (P θ).xiSet) ξHat 1
          (fun θ ↦ (P θ).obj) θ_star := by
  let e₀₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let P : ℝ → PepProgram 0 1 := fun θ ↦
    { Aobj := 0, bobj := u₀, A0 := e₀₀, b0 := 0, c0 := -1
      A := fun _ ↦ -((1 - θ) ^ 3) • e₀₀, b := fun _ ↦ (1 - θ) • u₀ }
  let ξHat : ℝ → Fin 1 → LiftedSpace 0 := fun _ _ ↦ 0
  let R : ℝ → ℝ := fun θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) 1 (P θ).obj
  have h_in_e₀₀ (X : Matrix.SymmFrobenius (Fin 2)) : inner ℝ e₀₀ X = X.toMatrix 0 0 :=
    Matrix.SymmFrobenius.inner_symmSingle_self_left 0 X
  have h_in_u₀ (F : EuclideanSpace ℝ (Fin 1)) : inner ℝ u₀ F = F.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [u₀, RCLike.inner_apply]
  have he₀₀_diag : e₀₀.toMatrix 0 0 = 1 := by simp [e₀₀]
  have hu₀_0 : u₀.ofLp 0 = 1 := rfl
  have h_norm_e₀₀ : ‖e₀₀‖ ^ 2 = 1 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two]
    simp [e₀₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have h_norm_u₀ : ‖u₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [u₀]
  have hξ_mem : ∀ θ : ℝ, ∀ i : Fin 1, ξHat θ i ∈ (P θ).xiSet := fun θ _ ↦
    (P θ).mem_xiSet_iff.mpr ⟨(ProperCone.psdCone (Fin 2)).zero_mem,
      (map_zero (P θ).lmi).symm ▸ (ProperCone.nonnegOrthant (Fin 1)).zero_mem, by simp [P, ξHat]⟩
  have hcont_P : ContinuousOnPepProgram P (Set.Icc 0 1) :=
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const,
      fun _ ↦ (by fun_prop : Continuous fun θ : ℝ ↦ -((1 - θ) ^ 3) • e₀₀).continuousOn,
      fun _ ↦ (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) • u₀).continuousOn⟩
  have hR_primal : ∀ θ : ℝ, ∃ ξStar : Fin 1 → LiftedSpace 0,
      IsDroPepPrimalFeasible (P θ) (ξHat θ) 1 ξStar ∧ R θ = (ξStar 0).snd.ofLp 0 ∧
        ∀ ξ, IsDroPepPrimalFeasible (P θ) (ξHat θ) 1 ξ → (ξ 0).snd.ofLp 0 ≤ R θ := fun θ ↦ by
    have hobj_eq : ∀ ξ : Fin 1 → LiftedSpace 0, droPepPrimalObj (P θ) ξ = (ξ 0).snd.ofLp 0 := by
      intro ξ
      rw [droPepPrimalObj_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
        PepProgram.obj_apply, liftedSpace_inner_eq]
      simp [P, PepProgram.cObj_fst, PepProgram.cObj_snd, h_in_u₀]
    obtain ⟨hP_eq, -, ξStar, hopt⟩ :=
      prop_strong_duality (P θ) Nat.one_pos zero_lt_one (hξ_mem θ)
    have hval : R θ = droPepPrimalObj (P θ) ξStar :=
      hP_eq.symm.trans (droPepPrimalVal_eq_of_isDroPepPrimalOptimal hopt)
    obtain ⟨hfeas, hmax⟩ := (isDroPepPrimalOptimal_iff (P θ) (ξHat θ) 1 ξStar).mp hopt
    exact ⟨ξStar, hfeas, hval.trans (hobj_eq ξStar),
      fun ξ hξ ↦ (hobj_eq ξ).symm.trans_le ((hmax ξ hξ).trans_eq hval.symm)⟩
  have hR_lt_one : ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
      0 < (1 / 2 : ℝ) * (1 - θ) ^ 3 ∧ (1 / 2 : ℝ) * (1 - θ) ^ 3 ≤ R θ ∧ R θ ≤ (1 - θ) ^ 2 := by
    intro θ hθ0 hθ1
    have ht_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    have ht_le1 : 1 - θ ≤ 1 := by linarith
    obtain ⟨ξStar, hStar_feas, hR_eq, hStar_max⟩ := hR_primal θ
    have h_upper : R θ ≤ (1 - θ) ^ 2 := by
      rcases (P θ).mem_xiSet_iff.mp (((isDroPepPrimalFeasible_iff _ _ _ _).mp hStar_feas).1 0) with
        ⟨-, hlmi, hcinit⟩
      have hlmi0 := ProperCone.mem_nonnegOrthant_iff.mp hlmi 0
      rw [PepProgram.lmi_apply, liftedSpace_inner_eq] at hlmi0
      simp only [P, PepProgram.cLmi_fst, PepProgram.cLmi_snd, inner_smul_left,
        RCLike.conj_to_real, h_in_e₀₀, h_in_u₀] at hlmi0
      rw [liftedSpace_inner_eq] at hcinit
      simp only [P, PepProgram.cInit_fst, PepProgram.cInit_snd, h_in_e₀₀, inner_zero_left,
        add_zero] at hcinit
      have hc3 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_pos.le 3) hcinit
      have hmul_le : (1 - θ) * (ξStar 0).snd.ofLp 0 ≤ (1 - θ) * (1 - θ) ^ 2 := by
        linarith [show (1 - θ) ^ 3 * ((ξStar 0).fst.toMatrix 0 0 + -1) =
          (1 - θ) ^ 3 * (ξStar 0).fst.toMatrix 0 0 - (1 - θ) * (1 - θ) ^ 2 by ring]
      rw [hR_eq]; exact le_of_mul_le_mul_left hmul_le ht_pos
    let ξTest : Fin 1 → LiftedSpace 0 := fun _ ↦
      WithLp.toLp 2 (((1 / 2 : ℝ) * (1 - θ)) • e₀₀, ((1 / 2 : ℝ) * (1 - θ) ^ 3) • u₀)
    have hTest_feas : IsDroPepPrimalFeasible (P θ) (ξHat θ) 1 ξTest := by
      rw [isDroPepPrimalFeasible_iff]
      refine ⟨fun _ ↦ (P θ).mem_xiSet_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact (ProperCone.psdCone (Fin 2)).smul_mem
          (ProperCone.symmSingle_self_mem_psdCone 0) (by positivity)
      · rw [ProperCone.mem_nonnegOrthant_iff]; intro m; fin_cases m
        rw [PepProgram.lmi_apply, liftedSpace_inner_eq]
        simp only [P, ξTest, PepProgram.cLmi_fst, PepProgram.cLmi_snd, WithLp.toLp_fst,
          WithLp.toLp_snd, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h_in_e₀₀,
          h_in_u₀]
        rw [he₀₀_diag, hu₀_0]; exact le_of_eq (by ring)
      · rw [liftedSpace_inner_eq, PepProgram.cInit_fst, PepProgram.cInit_snd]
        dsimp only [P, ξTest, WithLp.toLp_fst, WithLp.toLp_snd]
        rw [inner_smul_right, h_in_e₀₀, he₀₀_diag, inner_zero_left]; linarith
      · rw [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]; simp only [ξHat, sub_zero]
        have hsq : ‖ξTest 0‖ ^ 2 ≤ 1 := by
          rw [liftedSpace_norm_sq_eq]
          simp only [ξTest, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow, h_norm_e₀₀,
            h_norm_u₀, mul_one, Real.norm_eq_abs, sq_abs]
          linarith [pow_le_one₀ ht_pos.le ht_le1 (n := 2), pow_le_one₀ ht_pos.le ht_le1 (n := 6),
            show (1 / 2 * (1 - θ)) ^ 2 + (1 / 2 * (1 - θ) ^ 3) ^ 2 =
              (1 / 4) * (1 - θ) ^ 2 + (1 / 4) * (1 - θ) ^ 6 by ring]
        nlinarith [norm_nonneg (ξTest 0)]
    have hTest_val : (ξTest 0).snd.ofLp 0 = (1 / 2 : ℝ) * (1 - θ) ^ 3 := by simp [ξTest, u₀]
    exact ⟨by positivity, hTest_val ▸ hStar_max ξTest hTest_feas, h_upper⟩
  have hR_one : R 1 = 1 := by
    obtain ⟨ξStar, hStar_feas, hR_eq, hStar_max⟩ := hR_primal 1
    have h_le1 : R 1 ≤ 1 := by
      have hdist := ((isDroPepPrimalFeasible_iff _ _ _ _).mp hStar_feas).2
      rw [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul] at hdist
      simp only [ξHat, sub_zero] at hdist
      have h1 : ‖(ξStar 0).snd‖ ^ 2 = ((ξStar 0).snd.ofLp 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      have h2 : ‖ξStar 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ξStar 0)]
      rw [liftedSpace_norm_sq_eq, h1] at h2; rw [hR_eq]; nlinarith [sq_nonneg ‖(ξStar 0).fst‖]
    let ξOne : Fin 1 → LiftedSpace 0 := fun _ ↦ WithLp.toLp 2 (0, u₀)
    have hOne_feas : IsDroPepPrimalFeasible (P 1) (ξHat 1) 1 ξOne := by
      rw [isDroPepPrimalFeasible_iff]
      refine ⟨fun _ ↦ (P 1).mem_xiSet_iff.mpr ⟨(ProperCone.psdCone (Fin 2)).zero_mem, ?_, ?_⟩, ?_⟩
      · rw [ProperCone.mem_nonnegOrthant_iff]; intro m; rw [PepProgram.lmi_apply]; simp [P]
      · rw [liftedSpace_inner_eq]; simp [P, ξOne, PepProgram.cInit_fst, PepProgram.cInit_snd]
      · rw [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]; simp only [ξHat, sub_zero]
        have hsq : ‖ξOne 0‖ ^ 2 = 1 := by rw [liftedSpace_norm_sq_eq]; simp [ξOne, h_norm_u₀]
        nlinarith [norm_nonneg (ξOne 0)]
    have hOne_val : (ξOne 0).snd.ofLp 0 = 1 := by simp [ξOne, u₀]
    linarith [hStar_max ξOne hOne_feas]
  have hnot_cont : ¬ ContinuousOn R (Set.Icc 0 1) := fun hcont ↦ by
    let seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hseq_mem : ∀ n, seq n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
        (inv_anti₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq (by ring)
      exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith [inv_pos.mpr hpos]⟩
    have hseq_lt1 (n : ℕ) : seq n < 1 := by
      dsimp only [seq]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hseq_tend : Tendsto seq atTop (𝓝[Set.Icc 0 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
        (by simpa [seq] using tendsto_const_nhds.sub hinv) (Filter.Eventually.of_forall hseq_mem)
    have hR_tend := (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hseq_tend
    have hR_zero : Tendsto (R ∘ seq) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hinv.pow 2)
        (fun n ↦ (hR_lt_one (hseq_mem n).1 (hseq_lt1 n)).1.le.trans
          (hR_lt_one (hseq_mem n).1 (hseq_lt1 n)).2.1)
        (fun n ↦ by simpa [seq] using (hR_lt_one (hseq_mem n).1 (hseq_lt1 n)).2.2)
    linarith [tendsto_nhds_unique hR_tend hR_zero, hR_one]
  have hnot_opt : ¬ ∃ θ_star, IsDrL2OOptimal (Set.Icc 0 1) (fun θ ↦ (P θ).xiSet) ξHat 1
      (fun θ ↦ (P θ).obj) θ_star := by
    rintro ⟨θ_star, hopt⟩
    obtain ⟨hθ_mem, hθ_min⟩ := isDrL2OOptimal_iff.mp hopt
    have hpos_star : 0 < R θ_star := by
      rcases eq_or_lt_of_le hθ_mem.2 with rfl | hlt
      · linarith [hR_one]
      · exact (hR_lt_one hθ_mem.1 hlt).1.trans_le (hR_lt_one hθ_mem.1 hlt).2.1
    let δ : ℝ := min (1 / 2) (R θ_star / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_R : δ ≤ R θ_star / 2 := min_le_right _ _
    have hθ'_mem : 1 - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hle_star : R θ_star ≤ R (1 - δ) := hθ_min (1 - δ) hθ'_mem
    have hR_le : R (1 - δ) ≤ δ ^ 2 := by simpa using (hR_lt_one hθ'_mem.1 (by linarith)).2.2
    nlinarith
  exact ⟨P, ξHat, isCompact_Icc, Set.nonempty_Icc.mpr zero_le_one, hcont_P,
    fun _ ↦ continuousOn_const, fun θ _ ↦ hξ_mem θ, hnot_cont, hnot_opt⟩

/-- Unconditional upper semicontinuity of the empirical `(DRO-PEP)` risk over `Θ` when the `(PEP)`
program data and feasible empirical samples vary continuously on `Θ` (`0 < N`, `0 ≤ ε`). -/
theorem upperSemicontinuousOn_droRisk {α : Type*} [TopologicalSpace α] {K M N : ℕ}
    {Θ : Set α} {P : α → PepProgram K M} {ξHat : α → Fin N → LiftedSpace K} {ε : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hP : ContinuousOnPepProgram P Θ)
    (hξ_cont : ∀ i, ContinuousOn (fun θ ↦ ξHat θ i) Θ)
    (hξ_mem : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ (P θ).xiSet) :
    UpperSemicontinuousOn
      (fun θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) ε (P θ).obj) Θ := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hcObj : ContinuousOn (fun θ ↦ (P θ).cObj) Θ := continuousOn_toLp_prod hP.1 hP.2.1
  have hcInit : ContinuousOn (fun θ ↦ (P θ).cInit) Θ := continuousOn_toLp_prod hP.2.2.1 hP.2.2.2.1
  have hcLmi : ∀ m, ContinuousOn (fun θ ↦ (P θ).cLmi m) Θ := fun m ↦
    continuousOn_toLp_prod (hP.2.2.2.2.2.1 m) (hP.2.2.2.2.2.2 m)
  have hadj : ∀ y : EuclideanSpace ℝ (Fin M),
      ContinuousOn (fun θ ↦ (P θ).lmi.adjoint y) Θ := fun y ↦ by
    have heq : (fun θ ↦ (P θ).lmi.adjoint y) =
        fun θ ↦ -∑ m : Fin M, y.ofLp m • (P θ).cLmi m := funext fun θ ↦ (P θ).lmi_adjoint_apply y
    rw [heq]; exact (continuousOn_sum _ fun m _ ↦ (hcLmi m).const_smul (y.ofLp m)).neg
  intro θ₀ hθ₀ b hb
  dsimp only at hb
  rw [droRisk_eq_droPepDualVal (P θ₀) hN hε (hξ_mem θ₀ hθ₀), droPepDualVal_def] at hb
  have hD_bdd : BddBelow (droPepDualObj ''
      {v : DroPepDualVar K M N | IsDroPepDualFeasible (P θ₀) (ξHat θ₀) ε v}) :=
    ⟨droRisk ((P θ₀).xiSet) (liftedEmpMeasure (ξHat θ₀)) ε (P θ₀).obj,
      fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ droRisk_le_droPepDualObj_of_feasible (P θ₀) hN hε
        (hξ_mem θ₀ hθ₀) hv⟩
  obtain ⟨v_ex, hv_ex⟩ := exists_isDroPepDualFeasible (P θ₀) (ξHat θ₀) ε
  obtain ⟨_, ⟨v₀, hv₀, rfl⟩, hv₀_lt⟩ :=
    (csInf_lt_iff hD_bdd ⟨droPepDualObj v_ex, v_ex, hv_ex, rfl⟩).mp hb
  rw [Set.mem_ofPred_eq, isDroPepDualFeasible_iff] at hv₀
  let Z₀ : Fin N → Matrix.SymmFrobenius (Fin (K + 2)) := fun i ↦
    (-(P θ₀).lmi.adjoint (v₀.y i) - WithLp.toLp 2 (v₀.X i, v₀.Y i) +
      v₀.τ i • (P θ₀).cInit - (P θ₀).cObj).fst
  let W : α → Fin N → LiftedSpace K := fun θ i ↦
    -(P θ).lmi.adjoint (v₀.y i) + v₀.τ i • (P θ).cInit - (P θ).cObj - WithLp.toLp 2 (Z₀ i, 0)
  let lam : α → ℝ := fun θ ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ max v₀.lam ‖W θ i‖
  let v : α → DroPepDualVar K M N := fun θ ↦
    { s := fun i ↦ -(P θ).c0 * v₀.τ i - inner ℝ (W θ i) (ξHat θ i) + lam θ * ε
      τ := v₀.τ, X := fun i ↦ (W θ i).fst, Y := fun i ↦ (W θ i).snd, y := v₀.y, lam := lam θ }
  have hW₀ : ∀ i, W θ₀ i = WithLp.toLp 2 (v₀.X i, v₀.Y i) := fun i ↦ by
    refine liftedSpace_ext (by simp [W, Z₀]) ?_
    have hsnd := (hv₀.2.2.2.2.1 i).2
    have hab : -(P θ₀).lmi.adjoint (v₀.y i) + v₀.τ i • (P θ₀).cInit - (P θ₀).cObj -
        WithLp.toLp 2 (v₀.X i, v₀.Y i) = -(P θ₀).lmi.adjoint (v₀.y i) -
        WithLp.toLp 2 (v₀.X i, v₀.Y i) + v₀.τ i • (P θ₀).cInit - (P θ₀).cObj := by abel
    have hsnd' := congrArg (fun z : LiftedSpace K ↦ z.snd) hab
    dsimp only [W]
    simp only [WithLp.sub_snd, WithLp.add_snd, WithLp.neg_snd, WithLp.smul_snd,
      WithLp.toLp_snd, sub_zero] at hsnd hsnd' ⊢
    exact sub_eq_zero.mp (hsnd'.trans hsnd)
  have hlam₀ : lam θ₀ = v₀.lam := by
    dsimp only [lam]
    have hmax : (fun i : Fin N ↦ max v₀.lam ‖W θ₀ i‖) = fun _ ↦ v₀.lam := funext fun i ↦ by
      rw [hW₀ i, max_eq_left (hv₀.2.2.2.2.2 i)]
    simp [hmax]
  have hv_feas : ∀ θ, IsDroPepDualFeasible (P θ) (ξHat θ) ε (v θ) := fun θ ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
    have hpair : ∀ i, WithLp.toLp 2 ((W θ i).fst, (W θ i).snd) = W θ i :=
      fun _ ↦ liftedSpace_ext rfl rfl
    rw [isDroPepDualFeasible_iff]
    refine ⟨hv₀.1.trans ((le_max_left _ _).trans
        (Finset.le_sup' (fun i : Fin N ↦ max v₀.lam ‖W θ i‖) (Finset.mem_univ i₀))),
      hv₀.2.1, hv₀.2.2.1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [v]; rw [hpair i]
    · have hslack : -(P θ).lmi.adjoint (v₀.y i) - W θ i + v₀.τ i • (P θ).cInit - (P θ).cObj =
          WithLp.toLp 2 (Z₀ i, 0) := by dsimp only [W]; abel
      dsimp only [v]; rw [hpair i, hslack]; exact ⟨(hv₀.2.2.2.2.1 i).1, rfl⟩
    · dsimp only [v]; rw [hpair i]
      exact (le_max_right _ _).trans
        (Finset.le_sup' (fun j : Fin N ↦ max v₀.lam ‖W θ j‖) (Finset.mem_univ i))
  have hv₀_le : droPepDualObj (v θ₀) ≤ droPepDualObj v₀ := by
    rw [droPepDualObj_apply, droPepDualObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    dsimp only [v]; rw [hW₀ i, hlam₀]; exact hv₀.2.2.2.1 i
  have hW_cont : ∀ i, ContinuousOn (fun θ ↦ W θ i) Θ := fun i ↦
    ((((hadj (v₀.y i)).neg.add (hcInit.const_smul (v₀.τ i))).sub hcObj).sub continuousOn_const)
  have hlam_cont : ContinuousOn lam Θ :=
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_max.comp_continuousOn
        ((continuousOn_const (c := v₀.lam)).prodMk (hW_cont i).norm)
  have hobj_cont : ContinuousOn (fun θ ↦ droPepDualObj (v θ)) Θ := by
    have heq : (fun θ ↦ droPepDualObj (v θ)) = fun θ ↦ (N : ℝ)⁻¹ * ∑ i, (v θ).s i :=
      funext fun _ ↦ droPepDualObj_apply _
    rw [heq]
    refine continuousOn_const.mul (continuousOn_sum _ fun i _ ↦ ?_)
    exact (((hP.2.2.2.2.1.neg.mul continuousOn_const).sub
      ((hW_cont i).inner (hξ_cont i))).add (hlam_cont.mul continuousOn_const))
  have hev_lt : ∀ᶠ θ in 𝓝[Θ] θ₀, droPepDualObj (v θ) < b :=
    (hobj_cont θ₀ hθ₀).eventually (gt_mem_nhds (hv₀_le.trans_lt hv₀_lt))
  filter_upwards [self_mem_nhdsWithin, hev_lt] with θ hθ hlt
  exact (droRisk_le_droPepDualObj_of_feasible (P θ) hN hε (hξ_mem θ hθ) (hv_feas θ)).trans_lt hlt

/-- Lower semicontinuity of the empirical `(DRO-PEP)` risk over `Θ` under primal `(PEP)` Slater
strict feasibility (`HasPepPrimalSlater`) for `0 < N` and `0 < ε`. -/
theorem lowerSemicontinuousOn_droRisk_of_hasPepPrimalSlater {α : Type*} [TopologicalSpace α]
    {K M N : ℕ} {Θ : Set α} {P : α → PepProgram K M} {ξHat : α → Fin N → LiftedSpace K} {ε : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hP : ContinuousOnPepProgram P Θ)
    (hξ_cont : ∀ i, ContinuousOn (fun θ ↦ ξHat θ i) Θ)
    (hξ_mem : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ (P θ).xiSet)
    (hSlater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ)) :
    LowerSemicontinuousOn
      (fun θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) ε (P θ).obj) Θ := by
  have hcObj : ContinuousOn (fun θ ↦ (P θ).cObj) Θ := continuousOn_toLp_prod hP.1 hP.2.1
  have hcInit : ContinuousOn (fun θ ↦ (P θ).cInit) Θ := continuousOn_toLp_prod hP.2.2.1 hP.2.2.2.1
  have hcLmi : ∀ m, ContinuousOn (fun θ ↦ (P θ).cLmi m) Θ := fun m ↦
    continuousOn_toLp_prod (hP.2.2.2.2.2.1 m) (hP.2.2.2.2.2.2 m)
  intro θ₀ hθ₀ a ha
  dsimp only at ha
  obtain ⟨hP_eq, -, ξ₀, hξ₀_opt⟩ := prop_strong_duality (P θ₀) hN hε (hξ_mem θ₀ hθ₀)
  obtain ⟨hξ₀_feas, -⟩ := (isDroPepPrimalOptimal_iff (P θ₀) (ξHat θ₀) ε ξ₀).mp hξ₀_opt
  have ha_lt₀ : a < droPepPrimalObj (P θ₀) ξ₀ := by
    rwa [← hP_eq, droPepPrimalVal_eq_of_isDroPepPrimalOptimal hξ₀_opt] at ha
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hβ_cont : Continuous fun β : ℝ ↦
      droPepPrimalObj (P θ₀) (fun i ↦ (1 - β) • ξ₀ i + β • ξHat θ₀ i) := by
    simp only [droPepPrimalObj_def, PepProgram.obj_apply]; fun_prop
  have hβ_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Set.Ioo (0 : ℝ) 1 ∧
      a < droPepPrimalObj (P θ₀) (fun i ↦ (1 - β) • ξ₀ i + β • ξHat θ₀ i) := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds zero_lt_one),
      (tendsto_nhdsWithin_of_tendsto_nhds hβ_cont.continuousAt).eventually
        (lt_mem_nhds (by simpa using ha_lt₀))] with β h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨β, ⟨hβ0, hβ1⟩, ha_β⟩ := hβ_ev.exists
  obtain ⟨ξ_sl, hG_sl, hlmi_sl, hcinit_sl⟩ :=
    (hasPepPrimalSlater_iff (P θ₀)).mp (hSlater θ₀ hθ₀)
  let w : ℝ → Fin N → LiftedSpace K := fun t i ↦ (1 - t) • ξ₀ i + t • ξ_sl
  let ζ₀ : ℝ → Fin N → LiftedSpace K := fun t i ↦ (1 - β) • w t i + β • ξHat θ₀ i
  have hζ₀_zero_dist : (N : ℝ)⁻¹ * ∑ i, ‖ζ₀ 0 i - ξHat θ₀ i‖ < ε := by
    have h1mb_pos : 0 < 1 - β := sub_pos.mpr hβ1
    have hrew : ∀ i, ζ₀ 0 i - ξHat θ₀ i = (1 - β) • (ξ₀ i - ξHat θ₀ i) := fun i ↦ by
      simp only [ζ₀, w, sub_zero, one_smul, zero_smul, add_zero, sub_smul, smul_sub]; abel
    have hsum_eq : (N : ℝ)⁻¹ * ∑ i, ‖ζ₀ 0 i - ξHat θ₀ i‖ =
        (1 - β) * ((N : ℝ)⁻¹ * ∑ i, ‖ξ₀ i - ξHat θ₀ i‖) := by
      simp only [hrew, norm_smul, Real.norm_of_nonneg h1mb_pos.le, ← Finset.mul_sum]; ring
    have hle := mul_le_mul_of_nonneg_left
      ((isDroPepPrimalFeasible_iff _ _ _ _).mp hξ₀_feas).2 h1mb_pos.le
    rw [hsum_eq]; nlinarith
  have ht_obj_cont : Continuous fun t : ℝ ↦ droPepPrimalObj (P θ₀) (ζ₀ t) := by
    simp only [droPepPrimalObj_def, PepProgram.obj_apply, ζ₀, w]; fun_prop
  have ht_dist_cont : Continuous fun t : ℝ ↦ (N : ℝ)⁻¹ * ∑ i, ‖ζ₀ t i - ξHat θ₀ i‖ := by
    simp only [ζ₀, w]; fun_prop
  have ht_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧
      a < droPepPrimalObj (P θ₀) (ζ₀ t) ∧
      (N : ℝ)⁻¹ * ∑ i, ‖ζ₀ t i - ξHat θ₀ i‖ < ε := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds zero_lt_one),
      (tendsto_nhdsWithin_of_tendsto_nhds ht_obj_cont.continuousAt).eventually
        (lt_mem_nhds (by simpa [ζ₀, w] using ha_β)),
      (tendsto_nhdsWithin_of_tendsto_nhds ht_dist_cont.continuousAt).eventually
        (gt_mem_nhds hζ₀_zero_dist)] with t ht1 ht2 ht3 ht4 using ⟨⟨ht1, ht2⟩, ht3, ht4⟩
  obtain ⟨t, ⟨ht0, ht1⟩, ha_t, hdist_t⟩ := ht_ev.exists
  let ζ : α → Fin N → LiftedSpace K := fun θ i ↦ (1 - β) • w t i + β • ξHat θ i
  have hξ₀_xi := ((isDroPepPrimalFeasible_iff _ _ _ _).mp hξ₀_feas).1
  have hw_psd : ∀ i, (w t i).fst ∈ ProperCone.psdCone (Fin (K + 2)) := fun i ↦
    (ProperCone.psdCone (Fin (K + 2))).convex ((P θ₀).mem_xiSet_iff.mp (hξ₀_xi i)).1
      (ProperCone.mem_psdCone_iff.mpr hG_sl.posSemidef) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
  have hw_xiSet_ev : ∀ᶠ θ in 𝓝[Θ] θ₀, ∀ i, w t i ∈ (P θ).xiSet := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases (P θ₀).mem_xiSet_iff.mp (hξ₀_xi i) with ⟨-, hlmi_i, hcinit_i⟩
    have hlmi_ev : ∀ᶠ θ in 𝓝[Θ] θ₀, (P θ).lmi (w t i) ∈ ProperCone.nonnegOrthant (Fin M) := by
      have hall : ∀ᶠ θ in 𝓝[Θ] θ₀, ∀ m, 0 ≤ ((P θ).lmi (w t i)).ofLp m := by
        refine eventually_all.mpr fun m ↦ ?_
        have hpos_m : 0 < ((P θ₀).lmi (w t i)).ofLp m := by
          have hm0 := ProperCone.mem_nonnegOrthant_iff.mp hlmi_i m
          have hlin : (P θ₀).lmi (w t i) = (1 - t) • (P θ₀).lmi (ξ₀ i) + t • (P θ₀).lmi ξ_sl := by
            simp only [w, map_add, map_smul]
          rw [hlin]
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hlmi_sl m]
        have hcont_m : ContinuousOn (fun θ ↦ ((P θ).lmi (w t i)).ofLp m) Θ := by
          have heq : (fun θ ↦ ((P θ).lmi (w t i)).ofLp m) =
              fun θ ↦ -inner ℝ ((P θ).cLmi m) (w t i) := funext fun θ ↦ (P θ).lmi_apply (w t i) m
          rw [heq]; exact ((hcLmi m).inner continuousOn_const).neg
        exact ((hcont_m θ₀ hθ₀).eventually (lt_mem_nhds hpos_m)).mono fun _ h ↦ h.le
      exact hall.mono fun _ h ↦ ProperCone.mem_nonnegOrthant_iff.mpr h
    have hcinit_ev : ∀ᶠ θ in 𝓝[Θ] θ₀, inner ℝ (P θ).cInit (w t i) + (P θ).c0 ≤ 0 := by
      have hneg : inner ℝ (P θ₀).cInit (w t i) + (P θ₀).c0 < 0 := by
        dsimp only [w]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
      have hcont_init : ContinuousOn (fun θ ↦ inner ℝ (P θ).cInit (w t i) + (P θ).c0) Θ :=
        (hcInit.inner continuousOn_const).add hP.2.2.2.2.1
      exact ((hcont_init θ₀ hθ₀).eventually (gt_mem_nhds hneg)).mono fun _ h ↦ h.le
    filter_upwards [hlmi_ev, hcinit_ev] with θ h1 h2 using
      (P θ).mem_xiSet_iff.mpr ⟨hw_psd i, h1, h2⟩
  have hdist_ev : ∀ᶠ θ in 𝓝[Θ] θ₀, (N : ℝ)⁻¹ * ∑ i, ‖ζ θ i - ξHat θ i‖ ≤ ε := by
    have hcont_d : ContinuousOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ i, ‖ζ θ i - ξHat θ i‖) Θ :=
      continuousOn_const.mul (continuousOn_sum _ fun i _ ↦
        (((continuousOn_const.add ((hξ_cont i).const_smul β)).sub (hξ_cont i)).norm))
    exact ((hcont_d θ₀ hθ₀).eventually (gt_mem_nhds hdist_t)).mono fun _ h ↦ h.le
  have hobj_ev : ∀ᶠ θ in 𝓝[Θ] θ₀, a < droPepPrimalObj (P θ) (ζ θ) := by
    have hcont_o : ContinuousOn (fun θ ↦ droPepPrimalObj (P θ) (ζ θ)) Θ := by
      have heq : (fun θ ↦ droPepPrimalObj (P θ) (ζ θ)) =
          fun θ ↦ (N : ℝ)⁻¹ * ∑ i, inner ℝ (P θ).cObj (ζ θ i) := funext fun θ ↦ by
        simp only [droPepPrimalObj_apply, PepProgram.obj_apply]
      rw [heq]
      exact continuousOn_const.mul (continuousOn_sum _ fun i _ ↦
        hcObj.inner (continuousOn_const.add ((hξ_cont i).const_smul β)))
    exact (hcont_o θ₀ hθ₀).eventually (lt_mem_nhds ha_t)
  filter_upwards [self_mem_nhdsWithin, hw_xiSet_ev, hdist_ev, hobj_ev] with θ hθ hw_mem hdist hobj
  have hζ_feas : IsDroPepPrimalFeasible (P θ) (ξHat θ) ε (ζ θ) :=
    (isDroPepPrimalFeasible_iff _ _ _ _).mpr
      ⟨fun i ↦ (P θ).convex_xiSet (hw_mem i) (hξ_mem θ hθ i) (sub_nonneg.mpr hβ1.le) hβ0.le
        (sub_add_cancel 1 β), hdist⟩
  obtain ⟨-, ξStar_θ, hopt_θ⟩ := droPepDualVal_eq_droPepPrimalVal (P θ) hN hε.le (hξ_mem θ hθ)
  have hle_val : droPepPrimalObj (P θ) (ζ θ) ≤ droPepPrimalVal (P θ) (ξHat θ) ε :=
    (droPepPrimalVal_eq_of_isDroPepPrimalOptimal hopt_θ).symm ▸
      ((isDroPepPrimalOptimal_iff (P θ) (ξHat θ) ε ξStar_θ).mp hopt_θ).2 (ζ θ) hζ_feas
  exact hobj.trans_le (hle_val.trans (droPepPrimalVal_le_droRisk (P θ) hN hε.le (hξ_mem θ hθ)))

/-- Continuity of `θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) ε (P θ).obj` on `Θ` under
primal `(PEP)` Slater strict feasibility (`HasPepPrimalSlater`), `0 < N`, and `0 < ε`. -/
theorem continuousOn_droRisk_of_hasPepPrimalSlater {α : Type*} [TopologicalSpace α]
    {K M N : ℕ} {Θ : Set α} {P : α → PepProgram K M} {ξHat : α → Fin N → LiftedSpace K} {ε : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hP : ContinuousOnPepProgram P Θ)
    (hξ_cont : ∀ i, ContinuousOn (fun θ ↦ ξHat θ i) Θ)
    (hξ_mem : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ (P θ).xiSet)
    (hSlater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ)) :
    ContinuousOn
      (fun θ ↦ droRisk ((P θ).xiSet) (liftedEmpMeasure (ξHat θ)) ε (P θ).obj) Θ :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨lowerSemicontinuousOn_droRisk_of_hasPepPrimalSlater hN hε hP hξ_cont hξ_mem hSlater,
      upperSemicontinuousOn_droRisk hN hε.le hP hξ_cont hξ_mem⟩

/-- Attainment of an optimal solution for `(DR-L2O)` on nonempty compact `Θ` under primal `(PEP)`
Slater strict feasibility (`HasPepPrimalSlater`), `0 < N`, and `0 < ε`. -/
theorem exists_isDrL2OOptimal_of_hasPepPrimalSlater {α : Type*} [TopologicalSpace α]
    {K M N : ℕ} {Θ : Set α} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {P : α → PepProgram K M} {ξHat : α → Fin N → LiftedSpace K} {ε : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hP : ContinuousOnPepProgram P Θ)
    (hξ_cont : ∀ i, ContinuousOn (fun θ ↦ ξHat θ i) Θ)
    (hξ_mem : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ (P θ).xiSet)
    (hSlater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ)) :
    ∃ θ_star, IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet) ξHat ε (fun θ ↦ (P θ).obj) θ_star := by
  obtain ⟨θ_star, hθ_mem, hmin⟩ := hΘ_compact.exists_isMinOn hΘ_ne
    (continuousOn_droRisk_of_hasPepPrimalSlater hN hε hP hξ_cont hξ_mem hSlater)
  exact ⟨θ_star, isDrL2OOptimal_iff.mpr ⟨hθ_mem, fun θ hθ ↦ hmin hθ⟩⟩

end WellPosedness

/-! ### 2. Parametric conic differentiation chain rule -/

section ChainRule

/-- Joint `L²` parameter space `(S, D)` of `(DRO-PEP-D)` combining the `M + 1` linear constraint
pairs `(A_0, b_0), (A_1, b_1), ..., (A_M, b_M)` and `n` lifted sample pairs `(Ĝ_i, F̂_i)`. -/
abbrev DroPepParamSpace (K M n : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K) ×
    PiLp 2 (fun _ : Fin n ↦ LiftedSpace K))

/-- Packs the initial-condition pair `P.cInit = (A_0, b_0)` (`m = 0`) and the `M` interpolation
LMI pairs `P.cLmi m = (A_m, b_m)` (`m.succ`) of a `PepProgram K M` into
`PiLp 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K)`. -/
noncomputable def pepLinearParams {K M : ℕ} (P : PepProgram K M) :
    PiLp 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K) :=
  WithLp.toLp 2 (Fin.cases P.cInit P.cLmi)
lemma pepLinearParams_def {K M : ℕ} (P : PepProgram K M) :
    pepLinearParams P = WithLp.toLp 2 (Fin.cases P.cInit P.cLmi) := by rfl
@[simp, grind =] lemma pepLinearParams_zero {K M : ℕ} (P : PepProgram K M) :
    pepLinearParams P 0 = P.cInit := by rfl
@[simp, grind =] lemma pepLinearParams_succ {K M : ℕ} (P : PepProgram K M) (m : Fin M) :
    pepLinearParams P m.succ = P.cLmi m := by rfl

/-- Coordinate continuous linear injection of the `m`-th `(A_m, b_m)` slot (`m : Fin (M + 1)`)
into `DroPepParamSpace K M n`. -/
noncomputable def droPepInLinear (K M n : ℕ) (m : Fin (M + 1)) :
    LiftedSpace K →L[ℝ] DroPepParamSpace K M n where
  toFun ξ := WithLp.toLp 2 (PiLp.single 2 m ξ, 0)
  map_add' ξ₁ ξ₂ := by
    classical
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ (by simp))
    ext j : 1; exact congrFun (Pi.single_add (f := fun _ : Fin (M + 1) ↦ LiftedSpace K) m ξ₁ ξ₂) j
  map_smul' r ξ := by
    classical
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ (by simp))
    ext j : 1; exact congrFun (Pi.single_smul (f := fun _ : Fin (M + 1) ↦ LiftedSpace K) m r ξ) j
  cont := by
    classical
    refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ continuous_const)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    simp only [Pi.single_apply]; split_ifs <;> fun_prop

@[simp, grind =] lemma droPepInLinear_fst {K M n : ℕ} (m : Fin (M + 1)) (ξ : LiftedSpace K) :
    (droPepInLinear K M n m ξ).fst = PiLp.single 2 m ξ := by rfl
@[simp, grind =] lemma droPepInLinear_snd {K M n : ℕ} (m : Fin (M + 1)) (ξ : LiftedSpace K) :
    (droPepInLinear K M n m ξ).snd = 0 := by rfl

/-- Coordinate continuous linear injection of the `i`-th `(Ĝ_i, F̂_i)` sample slot (`i : Fin n`)
into `DroPepParamSpace K M n`. -/
noncomputable def droPepInData (K M n : ℕ) (i : Fin n) :
    LiftedSpace K →L[ℝ] DroPepParamSpace K M n where
  toFun ξ := WithLp.toLp 2 (0, PiLp.single 2 i ξ)
  map_add' ξ₁ ξ₂ := by
    classical
    refine (WithLp.equiv 2 _).injective (Prod.ext (by simp) ?_)
    ext j : 1; exact congrFun (Pi.single_add (f := fun _ : Fin n ↦ LiftedSpace K) i ξ₁ ξ₂) j
  map_smul' r ξ := by
    classical
    refine (WithLp.equiv 2 _).injective (Prod.ext (by simp) ?_)
    ext j : 1; exact congrFun (Pi.single_smul (f := fun _ : Fin n ↦ LiftedSpace K) i r ξ) j
  cont := by
    classical
    refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk continuous_const ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    simp only [Pi.single_apply]; split_ifs <;> fun_prop

@[simp, grind =] lemma droPepInData_fst {K M n : ℕ} (i : Fin n) (ξ : LiftedSpace K) :
    (droPepInData K M n i ξ).fst = 0 := by rfl
@[simp, grind =] lemma droPepInData_snd {K M n : ℕ} (i : Fin n) (ξ : LiftedSpace K) :
    (droPepInData K M n i ξ).snd = PiLp.single 2 i ξ := by rfl

/-- Fréchet derivative chain rule for `θ ↦ L (T (WithLp.toLp 2 (S θ, D θ)))`, decomposing the
total derivative into the sum of partial derivatives with respect to `(A_m(θ), b_m(θ))`
(`m = 0, ..., M`) and `(Ĝ_i(θ), F̂_i(θ))` (`i = 1, ..., n`). -/
theorem lem_chain_rule_fderiv {E_Θ E_sol : Type*} [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ]
    [NormedAddCommGroup E_sol] [NormedSpace ℝ E_sol] {K M n : ℕ}
    {S : E_Θ → PiLp 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K)}
    {dS : Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K}
    {D : E_Θ → PiLp 2 (fun _ : Fin n ↦ LiftedSpace K)}
    {dD : Fin n → E_Θ →L[ℝ] LiftedSpace K} {θ₀ : E_Θ}
    (hS : ∀ m, HasFDerivAt (fun θ ↦ S θ m) (dS m) θ₀)
    (hD : ∀ i, HasFDerivAt (fun θ ↦ D θ i) (dD i) θ₀)
    {T : DroPepParamSpace K M n → E_sol} {dT : DroPepParamSpace K M n →L[ℝ] E_sol}
    (hT : HasFDerivAt T dT (WithLp.toLp 2 (S θ₀, D θ₀)))
    {L : E_sol → ℝ} {dL : E_sol →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (T (WithLp.toLp 2 (S θ₀, D θ₀)))) :
    HasFDerivAt (fun θ ↦ L (T (WithLp.toLp 2 (S θ, D θ))))
      (dL.comp (∑ m : Fin (M + 1), (dT.comp (droPepInLinear K M n m)).comp (dS m) +
        ∑ i : Fin n, (dT.comp (droPepInData K M n i)).comp (dD i))) θ₀ := by
  classical
  have hparam_eq : (fun θ ↦ (WithLp.toLp 2 (S θ, D θ) : DroPepParamSpace K M n)) =
      (∑ m : Fin (M + 1), fun θ ↦ droPepInLinear K M n m (S θ m)) +
        ∑ i : Fin n, fun θ ↦ droPepInData K M n i (D θ i) := by
    ext θ : 1
    let rhs : DroPepParamSpace K M n :=
      ((∑ m : Fin (M + 1), fun θ ↦ droPepInLinear K M n m (S θ m)) +
        ∑ i : Fin n, fun θ ↦ droPepInData K M n i (D θ i)) θ
    have hpL (m : Fin (M + 1)) : (S θ).ofLp m = rhs.fst.ofLp m := by
      let pL : DroPepParamSpace K M n →L[ℝ] LiftedSpace K :=
        (PiLp.proj 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K) m).comp (WithLp.fstL 2 ℝ _ _)
      have h1 : pL (WithLp.toLp 2 (S θ, D θ)) = (S θ).ofLp m := rfl
      have h2 : pL rhs = rhs.fst.ofLp m := rfl
      rw [← h1, ← h2]
      simp only [rhs, Pi.add_apply, Finset.sum_apply, map_add, map_sum, pL,
        ContinuousLinearMap.comp_apply, WithLp.fstL_apply, PiLp.proj_apply, WithLp.toLp_fst,
        droPepInLinear_fst, droPepInData_fst, PiLp.zero_apply, Finset.sum_const_zero, add_zero,
        PiLp.single_apply]
      rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [hjm.symm])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)]; simp
    have hpR (i : Fin n) : (D θ).ofLp i = rhs.snd.ofLp i := by
      let pR : DroPepParamSpace K M n →L[ℝ] LiftedSpace K :=
        (PiLp.proj 2 (fun _ : Fin n ↦ LiftedSpace K) i).comp (WithLp.sndL 2 ℝ _ _)
      have h1 : pR (WithLp.toLp 2 (S θ, D θ)) = (D θ).ofLp i := rfl
      have h2 : pR rhs = rhs.snd.ofLp i := rfl
      rw [← h1, ← h2]
      simp only [rhs, Pi.add_apply, Finset.sum_apply, map_add, map_sum, pR,
        ContinuousLinearMap.comp_apply, WithLp.sndL_apply, PiLp.proj_apply, WithLp.toLp_snd,
        droPepInLinear_snd, droPepInData_snd, PiLp.zero_apply, Finset.sum_const_zero, zero_add,
        PiLp.single_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
    have hfst : S θ = rhs.fst := by ext m : 1; exact hpL m
    have hsnd : D θ = rhs.snd := by ext i : 1; exact hpR i
    exact (WithLp.equiv 2 _).injective (Prod.ext hfst hsnd)
  have hS_sum : HasFDerivAt (∑ m : Fin (M + 1), fun θ ↦ droPepInLinear K M n m (S θ m))
      (∑ m : Fin (M + 1), (droPepInLinear K M n m).comp (dS m)) θ₀ :=
    HasFDerivAt.sum fun m _ ↦ (droPepInLinear K M n m).hasFDerivAt.comp θ₀ (hS m)
  have hD_sum : HasFDerivAt (∑ i : Fin n, fun θ ↦ droPepInData K M n i (D θ i))
      (∑ i : Fin n, (droPepInData K M n i).comp (dD i)) θ₀ :=
    HasFDerivAt.sum fun i _ ↦ (droPepInData K M n i).hasFDerivAt.comp θ₀ (hD i)
  have hP : HasFDerivAt (fun θ ↦ (WithLp.toLp 2 (S θ, D θ) : DroPepParamSpace K M n))
      (∑ m : Fin (M + 1), (droPepInLinear K M n m).comp (dS m) +
        ∑ i : Fin n, (droPepInData K M n i).comp (dD i)) θ₀ := by
    rw [hparam_eq]; exact hS_sum.add hD_sum
  have hTP := (hL.comp _ hT).comp θ₀ hP
  have hclm_eq : (dL.comp dT).comp
      (∑ m : Fin (M + 1), (droPepInLinear K M n m).comp (dS m) +
        ∑ i : Fin n, (droPepInData K M n i).comp (dD i)) =
      dL.comp (∑ m : Fin (M + 1), (dT.comp (droPepInLinear K M n m)).comp (dS m) +
        ∑ i : Fin n, (dT.comp (droPepInData K M n i)).comp (dD i)) := by
    ext v; simp [map_sum]
  exact hclm_eq ▸ hTP

/-- Continuous linear averaging functional `s ↦ (n : ℝ)⁻¹ * ∑ i, s_i` representing the linear
objective `droPepDualObj` of `(DRO-PEP-D)` on the epigraph coordinates `s ∈ ℝⁿ`. -/
noncomputable def droPepAvgCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ where
  toFun s := (n : ℝ)⁻¹ * ∑ i, s.ofLp i
  map_add' s₁ s₂ := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' r s := by simp [← Finset.mul_sum]; ring
  cont := by fun_prop

@[simp, grind =] lemma droPepAvgCLM_apply {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    droPepAvgCLM n s = (n : ℝ)⁻¹ * ∑ i, s.ofLp i := by rfl

/-- Specialization of `lem_chain_rule_fderiv` to the linear `(DRO-PEP-D)` objective
`droPepDualObj` via a continuous linear epigraph projection `sProj : E_sol →L[ℝ] ℝⁿ`. -/
theorem lem_chain_rule_fderiv_droPepDualObj {E_Θ E_sol : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [NormedAddCommGroup E_sol] [NormedSpace ℝ E_sol] {K M n : ℕ}
    {S : E_Θ → PiLp 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K)}
    {dS : Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K}
    {D : E_Θ → PiLp 2 (fun _ : Fin n ↦ LiftedSpace K)}
    {dD : Fin n → E_Θ →L[ℝ] LiftedSpace K} {θ₀ : E_Θ}
    (hS : ∀ m, HasFDerivAt (fun θ ↦ S θ m) (dS m) θ₀)
    (hD : ∀ i, HasFDerivAt (fun θ ↦ D θ i) (dD i) θ₀)
    {T : DroPepParamSpace K M n → E_sol} {dT : DroPepParamSpace K M n →L[ℝ] E_sol}
    (hT : HasFDerivAt T dT (WithLp.toLp 2 (S θ₀, D θ₀)))
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    {vOf : E_sol → DroPepDualVar K M n} (hv : ∀ t i, (vOf t).s i = (sProj t).ofLp i) :
    HasFDerivAt (fun θ ↦ droPepDualObj (vOf (T (WithLp.toLp 2 (S θ, D θ)))))
      (((droPepAvgCLM n).comp sProj).comp
        (∑ m : Fin (M + 1), (dT.comp (droPepInLinear K M n m)).comp (dS m) +
          ∑ i : Fin n, (dT.comp (droPepInData K M n i)).comp (dD i))) θ₀ := by
  have hobj_eq : (fun θ ↦ droPepDualObj (vOf (T (WithLp.toLp 2 (S θ, D θ))))) =
      fun θ ↦ ((droPepAvgCLM n).comp sProj) (T (WithLp.toLp 2 (S θ, D θ))) := by
    ext θ; simp [droPepDualObj_apply, hv]
  rw [hobj_eq]
  exact lem_chain_rule_fderiv hS hD hT ((droPepAvgCLM n).comp sProj).hasFDerivAt

/-- Hilbert-space gradient version (`HasGradientAt`) of `lem_chain_rule_fderiv` when the
hyperparameter space `E_Θ` is a real Hilbert space. -/
theorem lem_chain_rule_hasGradientAt {E_Θ E_sol : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] {K M n : ℕ}
    {S : E_Θ → PiLp 2 (fun _ : Fin (M + 1) ↦ LiftedSpace K)}
    {dS : Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K}
    {D : E_Θ → PiLp 2 (fun _ : Fin n ↦ LiftedSpace K)}
    {dD : Fin n → E_Θ →L[ℝ] LiftedSpace K} {θ₀ : E_Θ}
    (hS : ∀ m, HasFDerivAt (fun θ ↦ S θ m) (dS m) θ₀)
    (hD : ∀ i, HasFDerivAt (fun θ ↦ D θ i) (dD i) θ₀)
    {T : DroPepParamSpace K M n → E_sol} {dT : DroPepParamSpace K M n →L[ℝ] E_sol}
    (hT : HasFDerivAt T dT (WithLp.toLp 2 (S θ₀, D θ₀)))
    {L : E_sol → ℝ} {dL : E_sol →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (T (WithLp.toLp 2 (S θ₀, D θ₀)))) :
    HasGradientAt (fun θ ↦ L (T (WithLp.toLp 2 (S θ, D θ))))
      ((InnerProductSpace.toDual ℝ E_Θ).symm
        (dL.comp (∑ m : Fin (M + 1), (dT.comp (droPepInLinear K M n m)).comp (dS m) +
          ∑ i : Fin n, (dT.comp (droPepInData K M n i)).comp (dD i)))) θ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact lem_chain_rule_fderiv hS hD hT hL

/-- Dual optimality predicate for `(DRO-PEP-D)`: `v` is dual feasible and minimizes
`droPepDualObj` among all dual-feasible variables. -/
def IsDroPepDualOptimal {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) : Prop :=
  IsDroPepDualFeasible P ξHat ε v ∧
    ∀ v', IsDroPepDualFeasible P ξHat ε v' → droPepDualObj v ≤ droPepDualObj v'

lemma isDroPepDualOptimal_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) :
    IsDroPepDualOptimal P ξHat ε v =
      (IsDroPepDualFeasible P ξHat ε v ∧
        ∀ v', IsDroPepDualFeasible P ξHat ε v' → droPepDualObj v ≤ droPepDualObj v') := by
  rfl

@[simp, grind =]
lemma isDroPepDualOptimal_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) :
    IsDroPepDualOptimal P ξHat ε v ↔
      IsDroPepDualFeasible P ξHat ε v ∧
        ∀ v', IsDroPepDualFeasible P ξHat ε v' → droPepDualObj v ≤ droPepDualObj v' := by
  rfl

/-- Any optimal dual variable `v` of `(DRO-PEP-D)` attains `droRisk P.xiSet (liftedEmpMeasure
ξHat) ε P.obj = droPepDualObj v` (`0 < N`, `0 ≤ ε`, `∀ i, ξHat i ∈ P.xiSet`). -/
theorem droRisk_eq_droPepDualObj_of_isDroPepDualOptimal {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) {v : DroPepDualVar K M N}
    (hv : IsDroPepDualOptimal P ξHat ε v) :
    droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj = droPepDualObj v := by
  rw [droRisk_eq_droPepDualVal P hN hε hξ, droPepDualVal_def]
  obtain ⟨hfeas, hmin⟩ := (isDroPepDualOptimal_iff P ξHat ε v).mp hv
  exact le_antisymm
    (csInf_le ⟨droPepDualObj v, fun _ ⟨v', hv', hEq⟩ ↦ hEq ▸ hmin v' hv'⟩ ⟨v, hfeas, rfl⟩)
    (le_csInf ⟨_, v, hfeas, rfl⟩ fun _ ⟨v', hv', hEq⟩ ↦ hEq ▸ hmin v' hv')

/-- Direct conic chain-rule gradient of the empirical `(DRO-PEP)` risk `θ ↦ droRisk (P θ).xiSet
(liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε (P θ).obj` (`\label{lem:chain_rule}`,
`main.tex:2380–2397`) under Fréchet differentiability of `(P, algo, T)` at `θ₀` and local dual
optimality in a neighborhood of `θ₀`. -/
theorem lem_chain_rule_droRisk_hasGradientAt {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] {K M n : ℕ} (hn : 0 < n) {P : E_Θ → PepProgram K M}
    {algo : E_Θ → Ω → LiftedSpace K} {zHat : Fin n → Ω} {ε : ℝ} (hε : 0 ≤ ε)
    {dS : Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K} {dD : Fin n → E_Θ →L[ℝ] LiftedSpace K}
    {θ₀ : E_Θ}
    (hInit : HasFDerivAt (fun θ ↦ (P θ).cInit) (dS 0) θ₀)
    (hLmi : ∀ m : Fin M, HasFDerivAt (fun θ ↦ (P θ).cLmi m) (dS m.succ) θ₀)
    (hD : ∀ i : Fin n, HasFDerivAt (fun θ ↦ algo θ (zHat i)) (dD i) θ₀)
    {T : DroPepParamSpace K M n → E_sol} {dT : DroPepParamSpace K M n →L[ℝ] E_sol}
    (hT : HasFDerivAt T dT
      (WithLp.toLp 2 (pepLinearParams (P θ₀), WithLp.toLp 2 fun i ↦ algo θ₀ (zHat i))))
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    {vOf : E_sol → DroPepDualVar K M n} (hv : ∀ t i, (vOf t).s i = (sProj t).ofLp i)
    (hopt : ∀ᶠ θ in 𝓝 θ₀, (∀ i, algo θ (zHat i) ∈ (P θ).xiSet) ∧
      IsDroPepDualOptimal (P θ) (fun i ↦ algo θ (zHat i)) ε
        (vOf (T (WithLp.toLp 2 (pepLinearParams (P θ), WithLp.toLp 2 fun i ↦ algo θ (zHat i)))))) :
    HasGradientAt
      (fun θ ↦ droRisk (P θ).xiSet (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε (P θ).obj)
      ((InnerProductSpace.toDual ℝ E_Θ).symm (((droPepAvgCLM n).comp sProj).comp
        (∑ m : Fin (M + 1), (dT.comp (droPepInLinear K M n m)).comp (dS m) +
          ∑ i : Fin n, (dT.comp (droPepInData K M n i)).comp (dD i)))) θ₀ := by
  have hS : ∀ m : Fin (M + 1), HasFDerivAt (fun θ ↦ pepLinearParams (P θ) m) (dS m) θ₀ :=
    Fin.cases hInit hLmi
  have hDualFDeriv := lem_chain_rule_fderiv_droPepDualObj
    (S := fun θ ↦ pepLinearParams (P θ))
    (D := fun θ ↦ WithLp.toLp 2 fun i ↦ algo θ (zHat i)) hS hD hT sProj hv
  have hev : (fun θ ↦ droRisk (P θ).xiSet (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε (P θ).obj)
      =ᶠ[𝓝 θ₀]
      fun θ ↦ droPepDualObj (vOf (T (WithLp.toLp 2
        (pepLinearParams (P θ), WithLp.toLp 2 fun i ↦ algo θ (zHat i))))) :=
    hopt.mono fun θ ⟨hξ_mem, hopt_θ⟩ ↦
      droRisk_eq_droPepDualObj_of_isDroPepDualOptimal (P θ) hn hε hξ_mem hopt_θ
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hDualFDeriv.congr_of_eventuallyEq hev

end ChainRule

/-! ### 3. Algorithm 1 (`\label{alg:dr-l2o}`): Stochastic Gradient Method for `(DR-L2O)` -/

section Algorithm

/-- Conic chain-rule gradient vector in `E_Θ` at parameter `θ` and mini-batch `batch : Fin n → Ω`
given sensitivity operators `dS`, `dD`, `dT`, and epigraph projection `sProj`. -/
noncomputable def drL2OConicGrad {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] (K M n : ℕ)
    (dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K)
    (dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K)
    (dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol)
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    (batch : Fin n → Ω) (θ : E_Θ) : E_Θ :=
  (InnerProductSpace.toDual ℝ E_Θ).symm (((droPepAvgCLM n).comp sProj).comp
    (∑ m : Fin (M + 1), ((dT θ batch).comp (droPepInLinear K M n m)).comp (dS θ m) +
      ∑ i : Fin n, ((dT θ batch).comp (droPepInData K M n i)).comp (dD θ (batch i))))

lemma drL2OConicGrad_def {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] (K M n : ℕ)
    (dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K)
    (dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K)
    (dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol)
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    (batch : Fin n → Ω) (θ : E_Θ) :
    drL2OConicGrad K M n dS dD dT sProj batch θ =
      (InnerProductSpace.toDual ℝ E_Θ).symm (((droPepAvgCLM n).comp sProj).comp
        (∑ m : Fin (M + 1), ((dT θ batch).comp (droPepInLinear K M n m)).comp (dS θ m) +
          ∑ i : Fin n, ((dT θ batch).comp (droPepInData K M n i)).comp (dD θ (batch i)))) := by
  rfl

/-- Algorithm 1 (`\label{alg:dr-l2o}`, `main.tex:2351–2368`): stochastic mini-batch gradient iterate
sequence starting at `θ₀` with mini-batches `batch : ℕ → Fin n → Ω` and update rule
`θ^{k+1} = update k (θ^k) (drL2OConicGrad K M n dS dD dT sProj (batch k) (θ^k))`. -/
noncomputable def drL2OIter {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] (K M n : ℕ)
    (dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K)
    (dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K)
    (dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol)
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Fin n → Ω) (update : ℕ → E_Θ → E_Θ → E_Θ) (θ₀ : E_Θ) (k : ℕ) : E_Θ :=
  Nat.rec θ₀ (fun j θj ↦ update j θj (drL2OConicGrad K M n dS dD dT sProj (batch j) θj)) k

lemma drL2OIter_def {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] (K M n : ℕ)
    (dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K)
    (dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K)
    (dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol)
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Fin n → Ω) (update : ℕ → E_Θ → E_Θ → E_Θ) (θ₀ : E_Θ) (k : ℕ) :
    drL2OIter K M n dS dD dT sProj batch update θ₀ k =
      Nat.rec θ₀
        (fun j θj ↦ update j θj (drL2OConicGrad K M n dS dD dT sProj (batch j) θj)) k := by
  rfl

@[simp, grind =]
lemma drL2OIter_zero {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] (K M n : ℕ)
    (dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K)
    (dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K)
    (dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol)
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Fin n → Ω) (update : ℕ → E_Θ → E_Θ → E_Θ) (θ₀ : E_Θ) :
    drL2OIter K M n dS dD dT sProj batch update θ₀ 0 = θ₀ := by
  rfl

@[simp, grind =]
lemma drL2OIter_succ {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] (K M n : ℕ)
    (dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K)
    (dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K)
    (dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol)
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Fin n → Ω) (update : ℕ → E_Θ → E_Θ → E_Θ) (θ₀ : E_Θ) (k : ℕ) :
    drL2OIter K M n dS dD dT sProj batch update θ₀ (k + 1) =
      let θk := drL2OIter K M n dS dD dT sProj batch update θ₀ k
      update k θk (drL2OConicGrad K M n dS dD dT sProj (batch k) θk) := by
  rfl

/-- Per-step gradient certification for Algorithm 1 (`\label{alg:dr-l2o}`): at every step `k`
where `(P, algo, T)` is Fréchet differentiable and locally dual-optimal on mini-batch `batch k`,
the gradient direction `drL2OConicGrad ... (batch k) θk` passed to `update k θk` is a genuine
`HasGradientAt` gradient of the mini-batch DRO risk
`θ ↦ droRisk (P θ).xiSet (liftedEmpMeasure fun i ↦ algo θ (batch k i)) ε (P θ).obj`. -/
theorem drL2OIter_step_hasGradientAt {E_Θ E_sol Ω : Type*} [NormedAddCommGroup E_Θ]
    [InnerProductSpace ℝ E_Θ] [CompleteSpace E_Θ] [NormedAddCommGroup E_sol]
    [NormedSpace ℝ E_sol] {K M n : ℕ} (hn : 0 < n)
    {P : E_Θ → PepProgram K M} {algo : E_Θ → Ω → LiftedSpace K} {ε : ℝ} (hε : 0 ≤ ε)
    {dS : E_Θ → Fin (M + 1) → E_Θ →L[ℝ] LiftedSpace K}
    {dD : E_Θ → Ω → E_Θ →L[ℝ] LiftedSpace K}
    {T : DroPepParamSpace K M n → E_sol}
    {dT : E_Θ → (Fin n → Ω) → DroPepParamSpace K M n →L[ℝ] E_sol}
    (sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin n))
    {vOf : E_sol → DroPepDualVar K M n} (hv : ∀ t i, (vOf t).s i = (sProj t).ofLp i)
    {batch : ℕ → Fin n → Ω} {update : ℕ → E_Θ → E_Θ → E_Θ} {θ₀ : E_Θ} (k : ℕ)
    (hInit : HasFDerivAt (fun θ ↦ (P θ).cInit)
      (dS (drL2OIter K M n dS dD dT sProj batch update θ₀ k) 0)
      (drL2OIter K M n dS dD dT sProj batch update θ₀ k))
    (hLmi : ∀ m : Fin M, HasFDerivAt (fun θ ↦ (P θ).cLmi m)
      (dS (drL2OIter K M n dS dD dT sProj batch update θ₀ k) m.succ)
      (drL2OIter K M n dS dD dT sProj batch update θ₀ k))
    (hD : ∀ i : Fin n, HasFDerivAt (fun θ ↦ algo θ (batch k i))
      (dD (drL2OIter K M n dS dD dT sProj batch update θ₀ k) (batch k i))
      (drL2OIter K M n dS dD dT sProj batch update θ₀ k))
    (hT : HasFDerivAt T (dT (drL2OIter K M n dS dD dT sProj batch update θ₀ k) (batch k))
      (WithLp.toLp 2 (pepLinearParams (P (drL2OIter K M n dS dD dT sProj batch update θ₀ k)),
        WithLp.toLp 2 fun i ↦ algo (drL2OIter K M n dS dD dT sProj batch update θ₀ k) (batch k i))))
    (hopt : ∀ᶠ θ in 𝓝 (drL2OIter K M n dS dD dT sProj batch update θ₀ k),
      (∀ i, algo θ (batch k i) ∈ (P θ).xiSet) ∧
      IsDroPepDualOptimal (P θ) (fun i ↦ algo θ (batch k i)) ε
        (vOf (T (WithLp.toLp 2 (pepLinearParams (P θ),
          WithLp.toLp 2 fun i ↦ algo θ (batch k i)))))) :
    let θk := drL2OIter K M n dS dD dT sProj batch update θ₀ k
    HasGradientAt
      (fun θ ↦ droRisk (P θ).xiSet (liftedEmpMeasure fun i ↦ algo θ (batch k i)) ε (P θ).obj)
      (drL2OConicGrad K M n dS dD dT sProj (batch k) θk) θk := by
  intro θk
  exact lem_chain_rule_droRisk_hasGradientAt hn hε hInit hLmi hD hT sProj hv hopt

end Algorithm

/-! ### 4. Joint-hypothesis witness for Lemma 7 and Algorithm 1 -/

section Witness

private lemma hasDerivAt_u_div_sqrt (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x / √(1 + x ^ 2)) (1 / ((1 + u ^ 2) * √(1 + u ^ 2))) u := by
  have h1 : 0 < 1 + u ^ 2 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  convert (hasDerivAt_id' u).div (hpoly.sqrt h1.ne') (Real.sqrt_pos.mpr h1).ne' using 1
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt h1.le
  field_simp; rw [hsq]; ring

private lemma hasDerivAt_witness_droRisk (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (5 / 2 : ℝ) * t ^ 2 + t ^ 2 / √(1 + t ^ 4))
      (5 * θ + 2 * θ / ((1 + θ ^ 4) * √(1 + θ ^ 4))) θ := by
  have h1 : 0 < 1 + θ ^ 4 := by positivity
  have hfirst : HasDerivAt (fun t : ℝ ↦ (5 / 2 : ℝ) * t ^ 2) (5 * θ) θ := by
    convert (hasDerivAt_pow 2 θ).const_mul (5 / 2 : ℝ) using 1; ring
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) (4 * θ ^ 3) θ := by
    simpa using (hasDerivAt_pow 4 θ).const_add 1
  have hsec : HasDerivAt (fun t : ℝ ↦ t ^ 2 / √(1 + t ^ 4))
      (2 * θ / ((1 + θ ^ 4) * √(1 + θ ^ 4))) θ := by
    convert (by simpa using hasDerivAt_pow 2 θ : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ).div
      (hpoly.sqrt h1.ne') (Real.sqrt_pos.mpr h1).ne' using 1
    have hsq : √(1 + θ ^ 4) ^ 2 = 1 + θ ^ 4 := Real.sq_sqrt h1.le
    field_simp; rw [hsq]; ring
  exact hfirst.add hsec

/-- Unconditional, non-degenerate joint-hypothesis witness simultaneously certifying all
hypotheses and conclusions of `IsDroPepDualOptimal`, `lem_chain_rule_droRisk_hasGradientAt`,
`drL2OConicGrad`, and `drL2OIter_step_hasGradientAt` on a concrete `K = 1, M = 1, n = 2, ε = 1`
model over `E_Θ = ℝ`, `Ω = ℝ`, and `θ₀ = 1 / 2`. -/
theorem exists_drL2O_chain_rule_and_alg_witness :
    let e₀₀ : Matrix.SymmFrobenius (Fin 3) := Matrix.SymmFrobenius.symmSingle 0 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let P : ℝ → PepProgram 1 1 := fun θ ↦
      { Aobj := 0, bobj := e₁, A0 := e₀₀, b0 := 0, c0 := -16
        A := fun _ ↦ -(θ ^ 2) • e₀₀, b := fun _ ↦ e₁ }
    let algo : ℝ → ℝ → LiftedSpace 1 := fun θ z ↦
      WithLp.toLp 2 ((z ^ 2) • e₀₀, (θ ^ 2 * z ^ 2) • e₁)
    let batch : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then (1 : ℝ) else 2
    let E_sol : Type := WithLp 2 (EuclideanSpace ℝ (Fin 2) × DroPepParamSpace 1 1 2)
    let sProj : E_sol →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (DroPepParamSpace 1 1 2)
    let update : ℕ → ℝ → ℝ → ℝ := fun _ θ g ↦ θ - (1 / 10 : ℝ) • g
    ∃ (T : DroPepParamSpace 1 1 2 → E_sol) (vOf : E_sol → DroPepDualVar 1 1 2)
      (dS : ℝ → Fin 2 → ℝ →L[ℝ] LiftedSpace 1)
      (dD : ℝ → ℝ → ℝ →L[ℝ] LiftedSpace 1)
      (dT : ℝ → (Fin 2 → ℝ) → DroPepParamSpace 1 1 2 →L[ℝ] E_sol) (g₀ : ℝ),
      batch 0 0 ≠ batch 0 1 ∧ algo (1 / 2) (batch 0 0) ≠ algo (1 / 2) (batch 0 1) ∧
        (P 0).cLmi 0 ≠ (P (1 / 2)).cLmi 0 ∧ algo 0 (batch 0 0) ≠ algo (1 / 2) (batch 0 0) ∧
        (∀ t i, (vOf t).s i = (sProj t).ofLp i) ∧
        (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          let ξHat : Fin 2 → LiftedSpace 1 := fun i ↦ algo θ (batch 0 i)
          let param : DroPepParamSpace 1 1 2 :=
            WithLp.toLp 2 (pepLinearParams (P θ), WithLp.toLp 2 ξHat)
          (∀ i, ξHat i ∈ (P θ).xiSet) ∧ IsDroPepDualFeasible (P θ) ξHat 1 (vOf (T param)) ∧
          (∃ ξStar : Fin 2 → LiftedSpace 1, IsDroPepPrimalFeasible (P θ) ξHat 1 ξStar ∧
            droPepPrimalObj (P θ) ξStar = droPepDualObj (vOf (T param))) ∧
          IsDroPepDualOptimal (P θ) ξHat 1 (vOf (T param)) ∧
          droRisk (P θ).xiSet (liftedEmpMeasure ξHat) 1 (P θ).obj =
            (5 / 2 : ℝ) * θ ^ 2 + θ ^ 2 / √(1 + θ ^ 4)) ∧
        HasFDerivAt (fun θ ↦ (P θ).cInit) (dS (1 / 2) 0) (1 / 2) ∧
        (∀ m : Fin 1, HasFDerivAt (fun θ ↦ (P θ).cLmi m) (dS (1 / 2) m.succ) (1 / 2)) ∧
        (∀ i : Fin 2, HasFDerivAt (fun θ ↦ algo θ (batch 0 i)) (dD (1 / 2) (batch 0 i)) (1 / 2)) ∧
        HasFDerivAt T (dT (1 / 2) (batch 0))
          (WithLp.toLp 2 (pepLinearParams (P (1 / 2)),
            WithLp.toLp 2 fun i ↦ algo (1 / 2) (batch 0 i))) ∧
        (∀ᶠ θ in 𝓝 (1 / 2 : ℝ), (∀ i, algo θ (batch 0 i) ∈ (P θ).xiSet) ∧
          IsDroPepDualOptimal (P θ) (fun i ↦ algo θ (batch 0 i)) 1
            (vOf (T (WithLp.toLp 2 (pepLinearParams (P θ),
              WithLp.toLp 2 fun i ↦ algo θ (batch 0 i)))))) ∧
        g₀ = drL2OConicGrad 1 1 2 dS dD dT sProj (batch 0) (1 / 2) ∧
        HasGradientAt
          (fun θ ↦ droRisk (P θ).xiSet (liftedEmpMeasure fun i ↦ algo θ (batch 0 i)) 1 (P θ).obj)
          g₀ (1 / 2) ∧ g₀ ≠ 0 ∧
        drL2OIter 1 1 2 dS dD dT sProj batch update (1 / 2) 1 ≠ 1 / 2 := by
  intro e₀₀ e₁ P algo batch E_sol sProj update
  have h_in_e₀₀ (X : Matrix.SymmFrobenius (Fin 3)) : inner ℝ e₀₀ X = X.toMatrix 0 0 :=
    Matrix.SymmFrobenius.inner_symmSingle_self_left 0 X
  have h_in_e₁ (F : EuclideanSpace ℝ (Fin 2)) : inner ℝ e₁ F = F.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁, RCLike.inner_apply]
  have he₀₀_diag : e₀₀.toMatrix 0 0 = 1 := by simp [e₀₀]
  have he₁_1 : e₁.ofLp 1 = 1 := rfl
  have h_norm_e₀₀ : ‖e₀₀‖ ^ 2 = 1 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_three]
    simp [e₀₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have h_norm_e₁ : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
  let uCLM : DroPepParamSpace 1 1 2 →L[ℝ] ℝ :=
    -((innerSL ℝ e₀₀).comp ((WithLp.fstL 2 ℝ _ _).comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ LiftedSpace 1) 1).comp (WithLp.fstL 2 ℝ _ _))))
  let wCLM : Fin 2 → DroPepParamSpace 1 1 2 →L[ℝ] ℝ := fun i ↦
    (innerSL ℝ e₀₀).comp ((WithLp.fstL 2 ℝ _ _).comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ LiftedSpace 1) i).comp (WithLp.sndL 2 ℝ _ _)))
  have hu_eq (θ : ℝ) (b : Fin 2 → ℝ) :
      uCLM (WithLp.toLp 2 (pepLinearParams (P θ), WithLp.toLp 2 fun i ↦ algo θ (b i))) =
        θ ^ 2 := by
    simp only [uCLM, neg_apply, ContinuousLinearMap.comp_apply,
      WithLp.fstL_apply, WithLp.toLp_fst, PiLp.proj_apply, innerSL_apply_apply]
    have h1 : (pepLinearParams (P θ)).ofLp 1 = (P θ).cLmi 0 := rfl
    rw [h1]; simp [P, h_in_e₀₀, he₀₀_diag]
  have hw_eq (θ : ℝ) (b : Fin 2 → ℝ) (i : Fin 2) :
      wCLM i (WithLp.toLp 2 (pepLinearParams (P θ), WithLp.toLp 2 fun j ↦ algo θ (b j))) =
        (b i) ^ 2 := by
    simp only [wCLM, ContinuousLinearMap.comp_apply, WithLp.sndL_apply,
      WithLp.toLp_snd, PiLp.proj_apply, WithLp.fstL_apply, innerSL_apply_apply]
    simp [algo, h_in_e₀₀, he₀₀_diag]
  let T : DroPepParamSpace 1 1 2 → E_sol := fun param ↦
    WithLp.toLp 2
      (WithLp.toLp 2 fun i ↦ uCLM param * wCLM i param + uCLM param / √(1 + uCLM param ^ 2),
        param)
  let vOf : E_sol → DroPepDualVar 1 1 2 := fun t ↦
    { s := fun i ↦ t.fst.ofLp i, τ := 0
      X := fun _ ↦ (1 / (1 + uCLM t.snd ^ 2)) • (t.snd.fst 1).fst
      Y := fun _ ↦ (1 / (1 + uCLM t.snd ^ 2) - 1) • e₁
      y := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1 / (1 + uCLM t.snd ^ 2))
      lam := uCLM t.snd / √(1 + uCLM t.snd ^ 2) }
  let cBasis0 : LiftedSpace 1 := WithLp.toLp 2 (e₀₀, 0)
  let cBasis1 : LiftedSpace 1 := WithLp.toLp 2 (0, e₁)
  let dS : ℝ → Fin 2 → ℝ →L[ℝ] LiftedSpace 1 := fun θ m ↦
    Fin.cases 0 (fun _ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (-(2 * θ))).smulRight cBasis0) m
  let dD : ℝ → ℝ → ℝ →L[ℝ] LiftedSpace 1 := fun θ z ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * θ * z ^ 2)).smulRight cBasis1
  let dT : ℝ → (Fin 2 → ℝ) → DroPepParamSpace 1 1 2 →L[ℝ] E_sol := fun θ b ↦
    let param₀ : DroPepParamSpace 1 1 2 :=
      WithLp.toLp 2 (pepLinearParams (P θ), WithLp.toLp 2 fun i ↦ algo θ (b i))
    let u₀ := uCLM param₀
    let dφ : DroPepParamSpace 1 1 2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / ((1 + u₀ ^ 2) * √(1 + u₀ ^ 2)))).comp uCLM
    let dfst : Fin 2 → DroPepParamSpace 1 1 2 →L[ℝ] ℝ := fun i ↦
      (u₀ • wCLM i + wCLM i param₀ • uCLM) + dφ
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (DroPepParamSpace 1 1 2)).symm.toContinuousLinearMap.comp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi dfst)).prod (ContinuousLinearMap.id ℝ (DroPepParamSpace 1 1 2)))
  have hbatch_ne : batch 0 0 ≠ batch 0 1 := by simp [batch]
  have halgo_ne_i : algo (1 / 2) (batch 0 0) ≠ algo (1 / 2) (batch 0 1) := fun h ↦ by
    have h0 := congrArg (fun ξ : LiftedSpace 1 ↦ ξ.fst.toMatrix 0 0) h
    simp [algo, batch, he₀₀_diag] at h0; norm_num at h0
  have hP_ne_θ : (P 0).cLmi 0 ≠ (P (1 / 2)).cLmi 0 := fun h ↦ by
    have h0 := congrArg (fun ξ : LiftedSpace 1 ↦ ξ.fst.toMatrix 0 0) h
    simp [P, he₀₀_diag] at h0
  have halgo_ne_θ : algo 0 (batch 0 0) ≠ algo (1 / 2) (batch 0 0) := fun h ↦ by
    have h0 := congrArg (fun ξ : LiftedSpace 1 ↦ ξ.snd.ofLp 1) h
    simp [algo, batch, he₁_1] at h0; norm_num at h0
  have hv_s : ∀ t i, (vOf t).s i = (sProj t).ofLp i := fun _ _ ↦ rfl
  have hIoo : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      let ξHat : Fin 2 → LiftedSpace 1 := fun i ↦ algo θ (batch 0 i)
      let param : DroPepParamSpace 1 1 2 :=
        WithLp.toLp 2 (pepLinearParams (P θ), WithLp.toLp 2 ξHat)
      (∀ i, ξHat i ∈ (P θ).xiSet) ∧ IsDroPepDualFeasible (P θ) ξHat 1 (vOf (T param)) ∧
      (∃ ξStar : Fin 2 → LiftedSpace 1, IsDroPepPrimalFeasible (P θ) ξHat 1 ξStar ∧
        droPepPrimalObj (P θ) ξStar = droPepDualObj (vOf (T param))) ∧
      IsDroPepDualOptimal (P θ) ξHat 1 (vOf (T param)) ∧
      droRisk (P θ).xiSet (liftedEmpMeasure ξHat) 1 (P θ).obj =
        (5 / 2 : ℝ) * θ ^ 2 + θ ^ 2 / √(1 + θ ^ 4) := by
    intro θ _ ξHat param
    have hbatch_sq : ∀ i : Fin 2, (batch 0 i) ^ 2 ≤ 4 := fun i ↦ by
      fin_cases i
      · simp [batch]
      · simp [batch]; norm_num
    have hmem_form : ∀ a : ℝ, 0 ≤ a → a ≤ 16 →
        WithLp.toLp 2 (a • e₀₀, (θ ^ 2 * a) • e₁) ∈ (P θ).xiSet := fun a ha0 ha16 ↦
      (P θ).mem_xiSet_iff.mpr ⟨
        (ProperCone.psdCone (Fin 3)).smul_mem (ProperCone.symmSingle_self_mem_psdCone 0) ha0,
        ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ by
          fin_cases m; rw [PepProgram.lmi_apply, liftedSpace_inner_eq]
          simp only [P, PepProgram.cLmi_fst, PepProgram.cLmi_snd, WithLp.toLp_fst, WithLp.toLp_snd]
          rw [inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real, h_in_e₀₀,
            he₀₀_diag, h_in_e₁, he₁_1]; linarith,
        by
          rw [liftedSpace_inner_eq, PepProgram.cInit_fst, PepProgram.cInit_snd]
          simp only [P, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, add_zero]
          rw [inner_smul_right, h_in_e₀₀, he₀₀_diag]; linarith⟩
    have hξ_mem : ∀ i, ξHat i ∈ (P θ).xiSet := fun i ↦
      hmem_form ((batch 0 i) ^ 2) (sq_nonneg _) (by linarith [hbatch_sq i])
    have h1_pos : 0 < 1 + θ ^ 4 := by positivity
    have hsq_sq : √(1 + θ ^ 4) ^ 2 = 1 + θ ^ 4 := Real.sq_sqrt h1_pos.le
    have hpow : (θ ^ 2) ^ 2 = θ ^ 4 := by ring
    have hu : uCLM param = θ ^ 2 := hu_eq θ (batch 0)
    have hw : ∀ i, wCLM i param = (batch 0 i) ^ 2 := hw_eq θ (batch 0)
    have hT_snd : (T param).snd = param := rfl
    have hparam_fst : (param.fst 1).fst = -(θ ^ 2) • e₀₀ := rfl
    have hs_eq : ∀ i, (vOf (T param)).s i = θ ^ 2 * (batch 0 i) ^ 2 + θ ^ 2 / √(1 + θ ^ 4) :=
      fun i ↦ by simp only [vOf, T, WithLp.toLp_fst, PiLp.toLp_apply, hu, hw, hpow]
    have hlam_eq : (vOf (T param)).lam = θ ^ 2 / √(1 + θ ^ 4) := by
      dsimp [vOf]; rw [hT_snd, hu, hpow]
    have hX_eq : ∀ i, (vOf (T param)).X i = -(θ ^ 2 / (1 + θ ^ 4)) • e₀₀ := fun _ ↦ by
      dsimp only [vOf]; rw [hT_snd, hu, hpow, hparam_fst, smul_smul]; congr 1; ring
    have hY_eq : ∀ i, (vOf (T param)).Y i = (1 / (1 + θ ^ 4) - 1) • e₁ := fun _ ↦ by
      dsimp only [vOf]; rw [hT_snd, hu, hpow]
    have hy_eq : ∀ i m, ((vOf (T param)).y i).ofLp m = 1 / (1 + θ ^ 4) := fun _ _ ↦ by
      dsimp only [vOf]; rw [hT_snd, hu, hpow]
    have hdual_feas : IsDroPepDualFeasible (P θ) ξHat 1 (vOf (T param)) := by
      rw [isDroPepDualFeasible_iff]
      refine ⟨by rw [hlam_eq]; positivity, fun _ ↦ le_rfl,
        fun i ↦ ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ by rw [hy_eq]; positivity,
        fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [hs_eq, hlam_eq, liftedSpace_inner_eq]
        change -(P θ).c0 * 0 - (inner ℝ ((vOf (T param)).X i) (ξHat i).fst +
          inner ℝ ((vOf (T param)).Y i) (ξHat i).snd) + (θ ^ 2 / √(1 + θ ^ 4)) * 1 ≤ _
        rw [hX_eq, hY_eq]; dsimp only [ξHat, algo]
        rw [WithLp.toLp_fst, WithLp.toLp_snd, inner_smul_left, inner_smul_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real, h_in_e₀₀, he₀₀_diag,
          h_in_e₁, he₁_1]
        exact le_of_eq (by field_simp [h1_pos.ne']; ring)
      · rw [(P θ).lmi_adjoint_apply, Fin.sum_univ_one, neg_neg, hy_eq]
        have hτ0 : (vOf (T param)).τ i = 0 := rfl
        rw [hτ0, zero_smul, add_zero]
        refine ⟨?_, ?_⟩
        · rw [show (((1 / (1 + θ ^ 4)) • (P θ).cLmi 0 -
              WithLp.toLp 2 ((vOf (T param)).X i, (vOf (T param)).Y i) - (P θ).cObj).fst) = 0 by
            simp only [WithLp.sub_fst, WithLp.smul_fst, PepProgram.cLmi_fst, PepProgram.cObj_fst,
              WithLp.toLp_fst, hX_eq, P]; module]
          exact (ProperCone.psdCone (Fin 3)).zero_mem
        · simp only [WithLp.sub_snd, WithLp.smul_snd, PepProgram.cLmi_snd, PepProgram.cObj_snd,
            WithLp.toLp_snd, hY_eq, P]; module
      · have hnorm_sq : ‖WithLp.toLp 2 ((vOf (T param)).X i, (vOf (T param)).Y i)‖ ^ 2 =
            (vOf (T param)).lam ^ 2 := by
          rw [liftedSpace_norm_sq_eq, hX_eq, hY_eq, hlam_eq]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow, h_norm_e₀₀, h_norm_e₁,
            mul_one, Real.norm_eq_abs, sq_abs, div_pow, hsq_sq]
          field_simp [h1_pos.ne']; ring
        have hlam_nn : 0 ≤ (vOf (T param)).lam := by rw [hlam_eq]; positivity
        nlinarith [norm_nonneg (WithLp.toLp 2 ((vOf (T param)).X i, (vOf (T param)).Y i))]
    let ξStar : Fin 2 → LiftedSpace 1 := fun i ↦
      WithLp.toLp 2 (((batch 0 i) ^ 2 + (√(1 + θ ^ 4))⁻¹) • e₀₀,
        (θ ^ 2 * ((batch 0 i) ^ 2 + (√(1 + θ ^ 4))⁻¹)) • e₁)
    have hprimal_feas : IsDroPepPrimalFeasible (P θ) ξHat 1 ξStar := by
      have hinv : (√(1 + θ ^ 4))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (θ ^ 2)]))
      refine (isDroPepPrimalFeasible_iff _ _ _ _).mpr ⟨fun i ↦
        hmem_form _ (by positivity) (by linarith [hbatch_sq i]), ?_⟩
      have hdist_i : ∀ i : Fin 2, ‖ξStar i - ξHat i‖ = 1 := fun i ↦ by
        have hdiff : ξStar i - ξHat i =
            (√(1 + θ ^ 4))⁻¹ • WithLp.toLp 2 (e₀₀, (θ ^ 2) • e₁) := by
          refine liftedSpace_ext ?_ ?_ <;>
            simp only [ξStar, ξHat, algo, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst,
              WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd] <;> module
        have hsq1 : ‖ξStar i - ξHat i‖ ^ 2 = 1 := by
          rw [hdiff, norm_smul, mul_pow, liftedSpace_norm_sq_eq]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow, h_norm_e₀₀, h_norm_e₁,
            mul_one, Real.norm_eq_abs, sq_abs, inv_pow, hsq_sq]
          field_simp [h1_pos.ne']
        nlinarith [norm_nonneg (ξStar i - ξHat i)]
      rw [Fin.sum_univ_two, hdist_i 0, hdist_i 1]; norm_num
    have hdual_val : droPepDualObj (vOf (T param)) =
        (5 / 2 : ℝ) * θ ^ 2 + θ ^ 2 / √(1 + θ ^ 4) := by
      rw [droPepDualObj_apply, Fin.sum_univ_two, hs_eq 0, hs_eq 1]
      change (2 : ℝ)⁻¹ * ((θ ^ 2 * 1 ^ 2 + θ ^ 2 / √(1 + θ ^ 4)) +
        (θ ^ 2 * 2 ^ 2 + θ ^ 2 / √(1 + θ ^ 4))) = _; ring
    have hprimal_val : droPepPrimalObj (P θ) ξStar = droPepDualObj (vOf (T param)) := by
      rw [droPepPrimalObj_apply, Fin.sum_univ_two, hdual_val]
      have hobj : ∀ i, (P θ).obj (ξStar i) = θ ^ 2 * ((batch 0 i) ^ 2 + (√(1 + θ ^ 4))⁻¹) :=
        fun i ↦ by
          rw [PepProgram.obj_apply, liftedSpace_inner_eq]
          simp only [P, ξStar, PepProgram.cObj_fst, PepProgram.cObj_snd, WithLp.toLp_fst,
            WithLp.toLp_snd, inner_zero_left, zero_add]
          rw [inner_smul_right, h_in_e₁, he₁_1, mul_one]
      rw [hobj 0, hobj 1]
      change (2 : ℝ)⁻¹ * (θ ^ 2 * (1 ^ 2 + (√(1 + θ ^ 4))⁻¹) +
        θ ^ 2 * (2 ^ 2 + (√(1 + θ ^ 4))⁻¹)) = _
      rw [div_eq_mul_inv]; ring
    obtain ⟨hP_eq, -, ξOpt, hOpt⟩ :=
      prop_strong_duality (P θ) (by decide : 0 < 2) zero_lt_one hξ_mem
    have hdual_opt : IsDroPepDualOptimal (P θ) ξHat 1 (vOf (T param)) :=
      (isDroPepDualOptimal_iff _ _ _ _).mpr ⟨hdual_feas, fun v' hv' ↦ calc
        droPepDualObj (vOf (T param))
            = droPepPrimalObj (P θ) ξStar := hprimal_val.symm
        _ ≤ droPepPrimalObj (P θ) ξOpt :=
            ((isDroPepPrimalOptimal_iff _ _ _ _).mp hOpt).2 ξStar hprimal_feas
        _ = droPepPrimalVal (P θ) ξHat 1 :=
            (droPepPrimalVal_eq_of_isDroPepPrimalOptimal hOpt).symm
        _ = droRisk (P θ).xiSet (liftedEmpMeasure ξHat) 1 (P θ).obj := hP_eq
        _ ≤ droPepDualObj v' :=
            droRisk_le_droPepDualObj_of_feasible (P θ) (by decide : 0 < 2) zero_le_one
              hξ_mem hv'⟩
    refine ⟨hξ_mem, hdual_feas, ⟨ξStar, hprimal_feas, hprimal_val⟩, hdual_opt, ?_⟩
    rw [droRisk_eq_droPepDualObj_of_isDroPepDualOptimal (P θ) (by decide : 0 < 2) zero_le_one
      hξ_mem hdual_opt, hdual_val]
  have hInit : HasFDerivAt (fun t ↦ (P t).cInit) (dS (1 / 2) 0) (1 / 2) :=
    hasFDerivAt_const cBasis0 (1 / 2)
  have hLmi : ∀ m : Fin 1, HasFDerivAt (fun t ↦ (P t).cLmi m) (dS (1 / 2) m.succ) (1 / 2) :=
    fun m ↦ by
      fin_cases m
      have heq : (fun t : ℝ ↦ (P t).cLmi 0) = fun t ↦ cBasis1 + (-(t ^ 2)) • cBasis0 :=
        funext fun t ↦ liftedSpace_ext (by simp [P, cBasis0, cBasis1]) (by simp [P, cBasis0,
          cBasis1])
      change HasFDerivAt (fun t ↦ (P t).cLmi 0) (dS (1 / 2) (0 : Fin 1).succ) (1 / 2)
      rw [heq]
      have hderiv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * (1 / 2 : ℝ))) (1 / 2) := by
        convert (hasDerivAt_pow 2 (1 / 2 : ℝ)).neg using 1; ring
      convert (hasFDerivAt_const cBasis1 (1 / 2 : ℝ)).add
        (hderiv.hasFDerivAt.smul_const cBasis0) using 1
      dsimp only [dS]; rw [Fin.cases_succ, zero_add]
  have hD : ∀ i : Fin 2,
      HasFDerivAt (fun t ↦ algo t (batch 0 i)) (dD (1 / 2) (batch 0 i)) (1 / 2) := fun i ↦ by
    let c0i : LiftedSpace 1 := WithLp.toLp 2 (((batch 0 i) ^ 2) • e₀₀, 0)
    have heq : (fun t : ℝ ↦ algo t (batch 0 i)) =
        fun t ↦ c0i + (t ^ 2 * (batch 0 i) ^ 2) • cBasis1 :=
      funext fun t ↦ liftedSpace_ext (by simp [algo, c0i, cBasis1]) (by simp [algo, c0i, cBasis1])
    rw [heq]
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (batch 0 i) ^ 2)
        (2 * (1 / 2 : ℝ) * (batch 0 i) ^ 2) (1 / 2) := by
      convert (hasDerivAt_pow 2 (1 / 2 : ℝ)).mul_const ((batch 0 i) ^ 2) using 1; ring
    convert (hasFDerivAt_const c0i (1 / 2 : ℝ)).add
      (hderiv.hasFDerivAt.smul_const cBasis1) using 1
    dsimp only [dD]; rw [zero_add]
  have hT : HasFDerivAt T (dT (1 / 2) (batch 0)) (WithLp.toLp 2
      (pepLinearParams (P (1 / 2)), WithLp.toLp 2 fun i ↦ algo (1 / 2) (batch 0 i))) := by
    let param₀ : DroPepParamSpace 1 1 2 :=
      WithLp.toLp 2 (pepLinearParams (P (1 / 2)), WithLp.toLp 2 fun i ↦ algo (1 / 2) (batch 0 i))
    let dφ₀ := (ContinuousLinearMap.toSpanSingleton ℝ
      (1 / ((1 + uCLM param₀ ^ 2) * √(1 + uCLM param₀ ^ 2)))).comp uCLM
    have hφ : HasFDerivAt (fun p ↦ uCLM p / √(1 + uCLM p ^ 2)) dφ₀ param₀ :=
      (hasDerivAt_u_div_sqrt (uCLM param₀)).hasFDerivAt.comp param₀ uCLM.hasFDerivAt
    have hcoord : ∀ i : Fin 2, HasFDerivAt (fun p ↦ uCLM p * wCLM i p +
        uCLM p / √(1 + uCLM p ^ 2)) ((uCLM param₀ • wCLM i + wCLM i param₀ • uCLM) + dφ₀)
        param₀ := fun i ↦ (uCLM.hasFDerivAt.mul (wCLM i).hasFDerivAt).add hφ
    have hprod := ((PiLp.hasFDerivAt_toLp 2 _ (E := fun _ : Fin 2 ↦ ℝ)).comp param₀
      (hasFDerivAt_pi.mpr hcoord)).prodMk (hasFDerivAt_id param₀)
    let eW := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (DroPepParamSpace 1 1 2)).symm.toContinuousLinearMap
    exact eW.hasFDerivAt.comp param₀ hprod
  have hopt_nhds : ∀ᶠ θ in 𝓝 (1 / 2 : ℝ), (∀ i, algo θ (batch 0 i) ∈ (P θ).xiSet) ∧
      IsDroPepDualOptimal (P θ) (fun i ↦ algo θ (batch 0 i)) 1 (vOf (T (WithLp.toLp 2
        (pepLinearParams (P θ), WithLp.toLp 2 fun i ↦ algo θ (batch 0 i))))) :=
    Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
      fun θ hθ ↦ ⟨(hIoo θ hθ).1, (hIoo θ hθ).2.2.2.1⟩
  let g₀ : ℝ := drL2OConicGrad 1 1 2 dS dD dT sProj (batch 0) (1 / 2)
  have hg₀ : HasGradientAt (fun θ ↦ droRisk (P θ).xiSet
      (liftedEmpMeasure fun i ↦ algo θ (batch 0 i)) 1 (P θ).obj) g₀ (1 / 2) :=
    drL2OIter_step_hasGradientAt (hn := by decide) (hε := zero_le_one) (sProj := sProj)
      (hv := hv_s) (batch := batch) (update := update) (θ₀ := (1 / 2 : ℝ)) 0
      hInit hLmi hD hT hopt_nhds
  have hg₀_ne : g₀ ≠ 0 := by
    have hev := Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
      fun θ hθ ↦ (hIoo θ hθ).2.2.2.2
    have hd1 : HasDerivAt (fun θ ↦ droRisk (P θ).xiSet
        (liftedEmpMeasure fun i ↦ algo θ (batch 0 i)) 1 (P θ).obj) g₀ (1 / 2) := by
      simpa [RCLike.inner_apply] using (hasGradientAt_iff_hasFDerivAt.mp hg₀).hasDerivAt
    exact ne_of_gt (by
      rw [hd1.unique ((hasDerivAt_witness_droRisk (1 / 2)).congr_of_eventuallyEq hev)]
      positivity)
  have hiter_ne : drL2OIter 1 1 2 dS dD dT sProj batch update (1 / 2) 1 ≠ 1 / 2 := by
    rw [drL2OIter_succ, drL2OIter_zero]
    exact fun hEq ↦ hg₀_ne (by change (1 / 2 : ℝ) - (1 / 10 : ℝ) * g₀ = 1 / 2 at hEq; linarith)
  exact ⟨T, vOf, dS, dD, dT, g₀, hbatch_ne, halgo_ne_i, hP_ne_θ, halgo_ne_θ, hv_s, hIoo,
    hInit, hLmi, hD, hT, hopt_nhds, rfl, hg₀, hg₀_ne, hiter_ne⟩

end Witness

end Papers.arxiv_2605_06585

end
