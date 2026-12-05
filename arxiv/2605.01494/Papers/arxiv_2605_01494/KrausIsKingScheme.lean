module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01494.KrausIsKingCore
public import Papers.arxiv_2605_01494.TensorTrainMPO

/-!
# Kraus-is-King Local Order Conditions, Jump Compression, and `Algorithm 4.1`

This module formalizes the local truncation error analysis (`O(|h|^2)` first-order and `O(|h|^3)`
second-order local consistency), hierarchical jump-operator compression (`Sec. 4.4.3`), and the
general `s`-stage TT-compressed Kraus-is-King time-stepping operator (`Alg. 4.1`) with complete
positivity, trace normalization, and exact-subroutine equivalence of DelMastro, Appelö, and Cheng,
*Completely Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad
Equation* (`arXiv:2605.01494v1`), under standard Lean axioms. For multi-stage Grönwall error
propagation, the literal `Alg. 4.1` indexing erratum, and spin-chain witnesses, see
`Papers.arxiv_2605_01494.KrausIsKingAnalysis`.

## Main declarations

* Local truncation order conditions (`Sec. 3`, `Eqs. (3.1)–(3.6)`):
  `kikDensityStep_local_order_one`, `hasDerivAt_kikDensityStage_zero`,
  `kikDensityStep_local_order_two`, `kikDensityStep_explicitMidpoint_cp_and_order_two`.
* Hierarchical jump compression (`Sec. 4.4.3`) and 1-stage forward-Euler specialization:
  `ttJumpCompressColSubmatrix`, `ttJumpCompressAll`, `frobenius_norm_ttJumpCompressAll_le`,
  `sum_ttJumpCompressColSubmatrix_eq_jumpSuperop`, `ttKikStep`, `ttKikStep_def`,
  `ttKikStep_cp_and_error`.
* General `s`-stage TT-compressed Kraus-is-King (`Alg. 4.1`) core definitions & CP/exactness:
  `FactorMatrix`, `factorDensity`, `factorScale`, `concatFactorCols`,
  `frobenius_norm_mpoApprox_factor_le`, `alg41StageFactor`, `alg41FinalFactor`,
  `alg41FinalDensity`, `alg41FinalDensityNormalized`, `alg41StageDensity_posSemidef`,
  `alg41FinalDensity_posSemidef`, `alg41FinalDensityNormalized_isDensityMatrix`,
  `alg41_exact_eq_kikDensityStep`.

## Source correspondence

* Section 3 (`main.tex`, lines 243–326, Algorithm 3.1 `\label{alg:kraus-is-king}`,
  Eqs. (3.1)–(3.6)): `kikDensityStep_local_order_one`, `hasDerivAt_kikDensityStage_zero`,
  `kikDensityStep_local_order_two`, `kikDensityStep_explicitMidpoint_cp_and_order_two`.
* Section 4.1 & Section 4.4.3 (`main.tex`, lines 379–428, 566, Algorithm 4.1
  `\label{alg:tt-kraus-is-king}`): `ttJumpCompressColSubmatrix`, `ttJumpCompressAll`,
  `frobenius_norm_ttJumpCompressAll_le`, `sum_ttJumpCompressColSubmatrix_eq_jumpSuperop`,
  `ttKikStep`, `alg41StageFactor`, `alg41FinalFactor`,
  `alg41FinalDensityNormalized_isDensityMatrix`, `alg41_exact_eq_kikDensityStep`.

## Formalization Notes

See `README.md#formalization-notes` §5 and `Papers.arxiv_2605_01494.KrausIsKingAnalysis`
for Algorithm 4.1 (`main.tex`, line 408 vs. lines 410, 418, 420).
-/

@[expose] public section
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder

namespace Papers.arxiv_2605_01494

/-! ### 1. Local Order Conditions for Kraus-is-King Explicit RK Integrators -/

section LocalConsistency

open NumericalAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ}

private lemma continuous_finset_sum' {α M β : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset β) {f : β → α → M} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self _ _)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

omit [DecidableEq ι] in
private lemma continuous_mul_matrix {F G : ℝ → Matrix ι ι ℂ} (hF : Continuous F)
    (hG : Continuous G) : Continuous fun h ↦ F h * G h := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum' _ fun k _ ↦ (hF.matrix_elem a k).mul (hG.matrix_elem k b)

private lemma continuous_schrodingerConj_comp (Heff : Matrix ι ι ℂ) (c : ℝ)
    {F : ℝ → Matrix ι ι ℂ} (hF : Continuous F) :
    Continuous fun h : ℝ ↦ schrodingerConj (c * h) Heff (F h) := by
  have hU : Continuous fun h : ℝ ↦ schrodingerFlow (c * h) Heff :=
    (continuous_schrodingerFlow Heff).comp (continuous_const.mul continuous_id)
  have hUstar : Continuous fun h : ℝ ↦ (schrodingerFlow (c * h) Heff)ᴴ :=
    conjTransposeCLM.continuous.comp hU
  exact continuous_mul_matrix (continuous_mul_matrix hU hF) hUstar

private lemma continuous_kikDensityStage {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : Fin s) :
    Continuous fun h : ℝ ↦ kikDensityStage T Heff L h ρ k := by
  obtain ⟨m, hm⟩ := k
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have h1 : Continuous fun h : ℝ ↦ schrodingerConj (T.nodes ⟨0, hm⟩ * h) Heff ρ :=
        continuous_schrodingerConj_comp Heff (T.nodes ⟨0, hm⟩)
          (continuous_const : Continuous fun _ : ℝ ↦ ρ)
      refine h1.congr fun h ↦ ?_
      exact (kikDensityStage_zero_idx T Heff L h ρ hm).symm
    | succ m' =>
      have h1 : Continuous fun h : ℝ ↦ schrodingerConj (T.nodes ⟨m' + 1, hm⟩ * h) Heff ρ :=
        continuous_schrodingerConj_comp Heff (T.nodes ⟨m' + 1, hm⟩)
          (continuous_const : Continuous fun _ : ℝ ↦ ρ)
      have hsum : Continuous fun h : ℝ ↦
          ∑ j : Fin (m' + 1), (T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩ : ℂ) •
            schrodingerConj ((T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff
              (jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩)) :=
        continuous_finset_sum' _ fun j _ ↦ by
          have hFj : Continuous fun h : ℝ ↦
              jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩) :=
            (LinearMap.toContinuousLinearMap (jumpSuperop L)).continuous.comp
              (ih j.1 j.2 (by omega))
          exact (continuous_const : Continuous fun _ : ℝ ↦
              (T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩ : ℂ)).smul
            (continuous_schrodingerConj_comp Heff
              (T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) hFj)
      have hfull : Continuous fun h : ℝ ↦
          schrodingerConj (T.nodes ⟨m' + 1, hm⟩ * h) Heff ρ +
            h • ∑ j : Fin (m' + 1), (T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩ : ℂ) •
              schrodingerConj ((T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff
                (jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩)) :=
        h1.add (continuous_id.smul hsum)
      refine hfull.congr fun h ↦ ?_
      exact (kikDensityStage_succ_idx T Heff L h ρ hm).symm

private lemma kikDensityStage_zero {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : Fin s) :
    kikDensityStage T Heff L 0 ρ k = ρ := by
  obtain ⟨kval, hk⟩ := k
  induction kval using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [kikDensityStage_zero_idx, mul_zero, schrodingerConj_zero]
    | succ m' =>
      rw [kikDensityStage_succ_idx, mul_zero, schrodingerConj_zero, zero_smul, add_zero]

private lemma hasDerivAt_mul_id_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContinuousAt g 0) :
    HasDerivAt (fun h : ℝ ↦ h • g h) (g 0) 0 := by
  have hlim : Filter.Tendsto (slope (fun h : ℝ ↦ h • g h) 0)
      (nhdsWithin 0 {0}ᶜ) (nhds (g 0)) := by
    have hcongr : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
        g h = slope (fun s : ℝ ↦ s • g s) 0 h := by
      refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
      have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
      simp only [slope_def_module, zero_smul, sub_zero, inv_smul_smul₀ hne]
    exact Filter.Tendsto.congr' hcongr (hg.tendsto.mono_left nhdsWithin_le_nhds)
  exact hasDerivAt_iff_tendsto_slope.mpr hlim

private lemma hasDerivAt_schrodingerConj_comp_zero (Heff : Matrix ι ι ℂ) (c : ℝ)
    {F : ℝ → Matrix ι ι ℂ} {F' : Matrix ι ι ℂ} (hF : HasDerivAt F F' 0) :
    HasDerivAt (fun h : ℝ ↦ schrodingerConj (c * h) Heff (F h))
      ((c : ℂ) • ((-Complex.I) • Heff * F 0 + F 0 * ((-Complex.I) • Heff)ᴴ) + F') 0 := by
  have hlin : HasDerivAt (fun h : ℝ ↦ c * h) c 0 := by
    convert (hasDerivAt_const (0 : ℝ) c).mul (hasDerivAt_id 0) using 1
    · rfl
    · ring
  have hdU : HasDerivAt (fun h : ℝ ↦ schrodingerFlow (c * h) Heff)
      (c • ((-Complex.I) • Heff * (1 : Matrix ι ι ℂ))) 0 := by
    have h0 := (hasDerivAt_schrodingerFlow Heff (c * 0)).scomp (0 : ℝ) hlin
    have h0' := h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h0'.congr_deriv ?_
    rw [mul_zero, schrodingerFlow_zero]
  have hdUstar : HasDerivAt (fun h : ℝ ↦ (schrodingerFlow (c * h) Heff)ᴴ)
      (c • ((-Complex.I) • Heff * (1 : Matrix ι ι ℂ))ᴴ) 0 := by
    have hcomp := (conjTransposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt 0 hdU
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [map_smul]
    rfl
  have hd1 : HasDerivAt (fun h : ℝ ↦ schrodingerFlow (c * h) Heff * F h)
      ((c • ((-Complex.I) • Heff * (1 : Matrix ι ι ℂ))) * F 0 +
        schrodingerFlow (c * 0) Heff * F') 0 :=
    hdU.mul hF
  have hd2 := hd1.mul hdUstar
  refine hd2.congr_deriv ?_
  simp only [mul_zero, schrodingerFlow_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.conjTranspose_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, add_right_comm, ← smul_add]
  rw [show (c : ℝ) • ((-Complex.I) • Heff * F 0 + F 0 * ((-Complex.I) • Heff)ᴴ) =
      (c : ℂ) • ((-Complex.I) • Heff * F 0 + F 0 * ((-Complex.I) • Heff)ᴴ) from by
    ext a b
    simp [Complex.real_smul]
    ring]

/-- First-order local truncation consistency of `kikDensityStep` against the exact GKLS semigroup
`superopExp h (gklsGenerator H L)`: for any order-1 Butcher tableau (`∑_i b_i = 1`),
`HasDerivAt` of `kikDensityStep - superopExp` at `h = 0` vanishes. -/
theorem kikDensityStep_local_order_one {s : ℕ} (T : ButcherTableau s)
    (hT : T.IsOrderOne) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : Fin P → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    HasDerivAt (fun h : ℝ ↦ kikDensityStep T (effectiveHamiltonian H L) L h ρ -
        Matrix.superopExp h (Matrix.gklsGenerator H L) ρ) 0 0 := by
  let Heff := effectiveHamiltonian H L
  let ℒ := Matrix.gklsGenerator H L
  let g : ℝ → Matrix ι ι ℂ := fun h ↦
    ∑ i : Fin s, (T.weights i : ℂ) •
      schrodingerConj ((1 - T.nodes i) * h) Heff
        (jumpSuperop L (kikDensityStage T Heff L h ρ i))
  have hg_cont : Continuous g :=
    continuous_finset_sum' _ fun i _ ↦ by
      have hFi : Continuous fun h : ℝ ↦ jumpSuperop L (kikDensityStage T Heff L h ρ i) :=
        (LinearMap.toContinuousLinearMap (jumpSuperop L)).continuous.comp
          (continuous_kikDensityStage T Heff L ρ i)
      exact (continuous_const : Continuous fun _ : ℝ ↦ (T.weights i : ℂ)).smul
        (continuous_schrodingerConj_comp Heff (1 - T.nodes i) hFi)
  have hg0 : g 0 = jumpSuperop L ρ := by
    have hterm0 : ∀ i : Fin s,
        schrodingerConj ((1 - T.nodes i) * 0) Heff
          (jumpSuperop L (kikDensityStage T Heff L 0 ρ i)) = jumpSuperop L ρ := fun i ↦ by
      rw [mul_zero, kikDensityStage_zero, schrodingerConj_zero]
    simp only [g, hterm0, ← Finset.sum_smul]
    have hb : (∑ i : Fin s, (T.weights i : ℂ)) = 1 := by exact_mod_cast hT
    rw [hb, one_smul]
  have hd_prod : HasDerivAt (fun h : ℝ ↦ h • g h) (jumpSuperop L ρ) 0 :=
    hg0 ▸ hasDerivAt_mul_id_zero hg_cont.continuousAt
  have hd_conj : HasDerivAt (fun h : ℝ ↦ schrodingerConj h Heff ρ)
      ((-Complex.I) • Heff * ρ + ρ * ((-Complex.I) • Heff)ᴴ) 0 := by
    simpa only [schrodingerConj_zero] using hasDerivAt_schrodingerConj Heff ρ 0
  have hd_step : HasDerivAt (fun h : ℝ ↦ kikDensityStep T Heff L h ρ) (ℒ ρ) 0 :=
    (hd_conj.add hd_prod).congr_deriv (gklsGenerator_eq_effective_add_jump hH L ρ).symm
  exact (hd_step.sub (Matrix.hasDerivAt_superopExp_zero ℒ ρ)).congr_deriv (sub_self (ℒ ρ))

/-- Stage consistency of `kikDensityStage`: for any explicit (`T.IsExplicit`), node-consistent
(`T.IsNodeConsistent`) Butcher tableau and Hermitian `H`, the first derivative of stage `i` at
`h = 0` equals `c_i • ℒ(ρ)`. -/
theorem hasDerivAt_kikDensityStage_zero {s : ℕ} (T : ButcherTableau s)
    (hTexp : T.IsExplicit) (hTc : T.IsNodeConsistent)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (L : Fin P → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (i : Fin s) :
    HasDerivAt (fun h : ℝ ↦ kikDensityStage T (effectiveHamiltonian H L) L h ρ i)
      ((T.nodes i : ℂ) • Matrix.gklsGenerator H L ρ) 0 := by
  let Heff := effectiveHamiltonian H L
  let ℒ := Matrix.gklsGenerator H L
  obtain ⟨m, hm⟩ := i
  cases m with
  | zero =>
    have hc0 : T.nodes ⟨0, hm⟩ = 0 := by
      rw [hTc ⟨0, hm⟩]
      exact Finset.sum_eq_zero fun j _ ↦ hTexp ⟨0, hm⟩ j (Nat.zero_le j.1)
    have hconst : ∀ h : ℝ, kikDensityStage T Heff L h ρ ⟨0, hm⟩ = ρ := fun h ↦ by
      rw [kikDensityStage_zero_idx, hc0, zero_mul, schrodingerConj_zero]
    have hd0 := (hasDerivAt_const (0 : ℝ) ρ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hconst)
    refine hd0.congr_deriv ?_
    rw [hc0, Complex.ofReal_zero, zero_smul]
  | succ m' =>
    let gm : ℝ → Matrix ι ι ℂ := fun h ↦
      ∑ j : Fin (m' + 1), (T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩ : ℂ) •
        schrodingerConj ((T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff
          (jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩))
    have hgm_cont : Continuous gm :=
      continuous_finset_sum' _ fun j _ ↦ by
        have hFj : Continuous fun h : ℝ ↦
            jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩) :=
          (LinearMap.toContinuousLinearMap (jumpSuperop L)).continuous.comp
            (continuous_kikDensityStage T Heff L ρ ⟨j.1, by omega⟩)
        exact (continuous_const : Continuous fun _ : ℝ ↦
            (T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩ : ℂ)).smul
          (continuous_schrodingerConj_comp Heff
            (T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) hFj)
    have hrow : (∑ j : Fin (m' + 1), T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩) =
        T.nodes ⟨m' + 1, hm⟩ := by
      rw [hTc ⟨m' + 1, hm⟩]
      let emb : Fin (m' + 1) ↪ Fin s := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦
        Fin.ext (by simpa using congr_arg Fin.val h)⟩
      have hmap : (∑ j : Fin (m' + 1), T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩) =
          ∑ k ∈ Finset.univ.map emb, T.matrix ⟨m' + 1, hm⟩ k :=
        (Finset.sum_map Finset.univ emb (fun k ↦ T.matrix ⟨m' + 1, hm⟩ k)).symm
      rw [hmap]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hknot ↦ ?_
      have hge : ⟨m' + 1, hm⟩ ≤ k := by
        by_contra hlt
        have hklt : k.1 < m' + 1 := Nat.lt_of_not_le hlt
        exact hknot (Finset.mem_map.mpr ⟨⟨k.1, hklt⟩, Finset.mem_univ _, rfl⟩)
      exact hTexp ⟨m' + 1, hm⟩ k hge
    have hgm0 : gm 0 = (T.nodes ⟨m' + 1, hm⟩ : ℂ) • jumpSuperop L ρ := by
      have hterm0 : ∀ j : Fin (m' + 1),
          schrodingerConj ((T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * 0) Heff
            (jumpSuperop L (kikDensityStage T Heff L 0 ρ ⟨j.1, by omega⟩)) = jumpSuperop L ρ :=
        fun j ↦ by rw [mul_zero, kikDensityStage_zero, schrodingerConj_zero]
      simp only [gm, hterm0, ← Finset.sum_smul]
      congr 1
      exact_mod_cast hrow
    have hd_gm : HasDerivAt (fun h : ℝ ↦ h • gm h)
        ((T.nodes ⟨m' + 1, hm⟩ : ℂ) • jumpSuperop L ρ) 0 :=
      hgm0 ▸ hasDerivAt_mul_id_zero hgm_cont.continuousAt
    have hd_U : HasDerivAt (fun h : ℝ ↦ schrodingerConj (T.nodes ⟨m' + 1, hm⟩ * h) Heff ρ)
        ((T.nodes ⟨m' + 1, hm⟩ : ℂ) • ((-Complex.I) • Heff * ρ + ρ * ((-Complex.I) • Heff)ᴴ)) 0 :=
      by simpa only [add_zero] using
        hasDerivAt_schrodingerConj_comp_zero Heff (T.nodes ⟨m' + 1, hm⟩) (hasDerivAt_const 0 ρ)
    have hsum_eq : (T.nodes ⟨m' + 1, hm⟩ : ℂ) •
          ((-Complex.I) • Heff * ρ + ρ * ((-Complex.I) • Heff)ᴴ) +
          (T.nodes ⟨m' + 1, hm⟩ : ℂ) • jumpSuperop L ρ =
        (T.nodes ⟨m' + 1, hm⟩ : ℂ) • ℒ ρ := by
      rw [← smul_add, ← gklsGenerator_eq_effective_add_jump hH L ρ]
    have hfull := (hd_U.add hd_gm).congr_deriv hsum_eq
    refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    exact kikDensityStage_succ_idx T Heff L h ρ hm

private lemma isLittleO_mul_sub_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {g' : E} (hg : HasDerivAt g g' 0) :
    (fun h : ℝ ↦ h • g h - h • g 0 - (h ^ 2) • g') =o[nhds 0] fun h : ℝ ↦ h ^ 2 := by
  have ho : (fun h : ℝ ↦ g h - g 0 - h • g') =o[nhds 0] fun h : ℝ ↦ h := by
    simpa only [sub_zero] using hg.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro c hc
  refine (ho hc).mono fun h hh ↦ ?_
  have hrew : h • g h - h • g 0 - (h ^ 2) • g' = h • (g h - g 0 - h • g') := by
    rw [smul_sub, smul_sub, smul_smul, sq]
  rw [hrew, norm_smul, norm_pow]
  calc ‖h‖ * ‖g h - g 0 - h • g'‖
      ≤ ‖h‖ * (c * ‖h‖) := mul_le_mul_of_nonneg_left hh (norm_nonneg h)
    _ = c * ‖h‖ ^ 2 := by ring

private lemma isLittleO_taylor_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f₁ : ℝ → E} {f₂ : E}
    (hd : ∀ t : ℝ, HasDerivAt f (f₁ t) t) (hd₁ : HasDerivAt f₁ f₂ 0) :
    (fun h : ℝ ↦ f h - f 0 - h • f₁ 0 - (h ^ 2 / 2) • f₂) =o[nhds 0] fun h : ℝ ↦ h ^ 2 := by
  let R : ℝ → E := fun t ↦ f t - f 0 - t • f₁ 0 - (t ^ 2 / 2) • f₂
  let R' : ℝ → E := fun t ↦ f₁ t - f₁ 0 - t • f₂
  have hR0 : R 0 = 0 := by simp [R]
  have hdR : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦ by
    have h0 := (hd t).sub (hasDerivAt_const t (f 0))
    have h1 : HasDerivAt (fun s : ℝ ↦ s • f₁ 0) (f₁ 0) t :=
      (((hasDerivAt_id t).smul_const (f₁ 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ (f₁ 0))
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • f₂) (t • f₂) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact hp.smul_const f₂
    exact ((h0.sub h1).sub h2).congr_deriv (by simp [R'])
  have ho : R' =o[nhds 0] fun t : ℝ ↦ t := by
    simpa only [R', sub_zero] using hd₁.isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp ho hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh
  have hB : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ c / 2 * x ^ 2) (c * t) t := fun t ↦
    ((hasDerivAt_const t (c / 2)).mul (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hnorm_le : ‖R h‖ ≤ c / 2 * h ^ 2 := by
    rcases le_or_gt 0 h with hnonneg | hneg
    · exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (B := fun x ↦ c / 2 * x ^ 2) (B' := fun x ↦ c * x)
        (fun t _ ↦ (hdR t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hdR t).hasDerivWithinAt)
        (by simp [hR0])
        hB
        (fun t ht ↦ by
          have htdist : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (le_abs_self h)) hh_abs.le
          have hb := hbound htdist
          rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at hb
          exact hb)
        ⟨hnonneg, le_rfl⟩
    · have hdS : ∀ u : ℝ, HasDerivAt (fun s ↦ R (-s)) (-R' (-u)) u := fun u ↦ by
        have hcomp := (hdR (-u)).scomp u (hasDerivAt_id u).neg
        refine (hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        rw [neg_one_smul]
      have hS := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (B := fun x ↦ c / 2 * x ^ 2) (B' := fun x ↦ c * x)
        (fun u _ ↦ (hdS u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hdS u).hasDerivWithinAt)
        (by simp [hR0])
        hB
        (fun u hu ↦ by
          have hudist : dist (-u) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hu.1]
            rw [abs_of_neg hneg] at hh_abs
            exact lt_of_lt_of_le hu.2 (le_of_lt hh_abs)
          have hb := hbound hudist
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hu.1] at hb
          rw [norm_neg]
          exact hb)
        ⟨neg_nonneg.mpr hneg.le, le_rfl⟩
      simpa only [neg_neg, even_two.neg_pow] using hS
  have hsq : c / 2 * h ^ 2 ≤ c * ‖h ^ 2‖ := by
    rw [Real.norm_eq_abs, abs_pow, sq_abs]
    nlinarith [sq_nonneg h]
  exact hnorm_le.trans hsq

/-- Genuine second-order local truncation consistency of `kikDensityStep` against the exact GKLS
semigroup `superopExp h (gklsGenerator H L)`: for any explicit (`T.IsExplicit`), node-consistent
(`T.IsNodeConsistent`), second-order (`T.IsOrderTwo`) Butcher tableau and Hermitian `H`,
`kikDensityStep T (effectiveHamiltonian H L) L h ρ - superopExp h (gklsGenerator H L) ρ = o(h^2)`
as `h → 0`. -/
theorem kikDensityStep_local_order_two {s : ℕ} (T : ButcherTableau s)
    (hTexp : T.IsExplicit) (hTc : T.IsNodeConsistent) (hT2 : T.IsOrderTwo)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (L : Fin P → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    (fun h : ℝ ↦ kikDensityStep T (effectiveHamiltonian H L) L h ρ -
      Matrix.superopExp h (Matrix.gklsGenerator H L) ρ) =o[nhds 0] fun h : ℝ ↦ h ^ 2 := by
  let Heff := effectiveHamiltonian H L
  let ℒ := Matrix.gklsGenerator H L
  let UopL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ((ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) ((-Complex.I) • Heff) 1) +
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) 1 ((-Complex.I) • Heff)ᴴ))
  have hUop_apply : ∀ M : Matrix ι ι ℂ,
      UopL M = (-Complex.I) • Heff * M + M * ((-Complex.I) • Heff)ᴴ := fun M ↦ by
    simp [UopL]
  have hℒ_split : ∀ M : Matrix ι ι ℂ, ℒ M = UopL M + jumpSuperop L M := fun M ↦ by
    rw [hUop_apply]; exact gklsGenerator_eq_effective_add_jump hH L M
  have hd_conj_all : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ schrodingerConj s Heff ρ)
      (UopL (schrodingerConj t Heff ρ)) t := fun t ↦ by
    rw [hUop_apply]; exact hasDerivAt_schrodingerConj Heff ρ t
  have hd_conj2 : HasDerivAt (fun t : ℝ ↦ UopL (schrodingerConj t Heff ρ))
      (UopL (UopL ρ)) 0 := by
    have h0 := UopL.hasFDerivAt.comp_hasDerivAt 0 (hd_conj_all 0)
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [schrodingerConj_zero])
  have ho_conj : (fun h : ℝ ↦ schrodingerConj h Heff ρ - ρ - h • UopL ρ -
      (h ^ 2 / 2) • UopL (UopL ρ)) =o[nhds 0] fun h : ℝ ↦ h ^ 2 := by
    simpa only [schrodingerConj_zero] using isLittleO_taylor_two_of_hasDerivAt hd_conj_all hd_conj2
  let g : ℝ → Matrix ι ι ℂ := fun h ↦
    ∑ i : Fin s, (T.weights i : ℂ) •
      schrodingerConj ((1 - T.nodes i) * h) Heff
        (jumpSuperop L (kikDensityStage T Heff L h ρ i))
  let g' : Matrix ι ι ℂ :=
    ∑ i : Fin s, (T.weights i : ℂ) •
      (((1 - T.nodes i : ℝ) : ℂ) • UopL (jumpSuperop L ρ) +
        (T.nodes i : ℂ) • jumpSuperop L (ℒ ρ))
  have hdg : HasDerivAt g g' 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        HasDerivAt (fun h : ℝ ↦ (T.weights i : ℂ) •
          schrodingerConj ((1 - T.nodes i) * h) Heff
            (jumpSuperop L (kikDensityStage T Heff L h ρ i)))
          ((T.weights i : ℂ) • (((1 - T.nodes i : ℝ) : ℂ) • UopL (jumpSuperop L ρ) +
            (T.nodes i : ℂ) • jumpSuperop L (ℒ ρ))) 0 := fun i _ ↦ by
      have hd_st := hasDerivAt_kikDensityStage_zero T hTexp hTc hH L ρ i
      let JL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        (LinearMap.toContinuousLinearMap (jumpSuperop L)).restrictScalars ℝ
      have hd_J : HasDerivAt (fun h : ℝ ↦ jumpSuperop L (kikDensityStage T Heff L h ρ i))
          ((T.nodes i : ℂ) • jumpSuperop L (ℒ ρ)) 0 := by
        have h0 := JL.hasFDerivAt.comp_hasDerivAt 0 hd_st
        refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        change (jumpSuperop L) ((T.nodes i : ℂ) • ℒ ρ) = _
        rw [map_smul]
      have hd_sc := hasDerivAt_schrodingerConj_comp_zero Heff (1 - T.nodes i) hd_J
      rw [kikDensityStage_zero, ← hUop_apply] at hd_sc
      let wL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        ContinuousLinearMap.lsmul ℝ ℂ (T.weights i : ℂ)
      exact (wL.hasFDerivAt.comp_hasDerivAt 0 hd_sc).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsum := HasDerivAt.sum hterm
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ ?_)
    simp [g]
  have hg0 : g 0 = jumpSuperop L ρ := by
    have hterm0 : ∀ i : Fin s,
        schrodingerConj ((1 - T.nodes i) * 0) Heff
          (jumpSuperop L (kikDensityStage T Heff L 0 ρ i)) = jumpSuperop L ρ := fun i ↦ by
      rw [mul_zero, kikDensityStage_zero, schrodingerConj_zero]
    simp only [g, hterm0, ← Finset.sum_smul]
    have hb : (∑ i : Fin s, (T.weights i : ℂ)) = 1 := by exact_mod_cast hT2.1
    rw [hb, one_smul]
  have hg'_eq : g' = (1 / 2 : ℂ) • (UopL (jumpSuperop L ρ) + jumpSuperop L (ℒ ρ)) := by
    have hb1 : (∑ i : Fin s, (T.weights i : ℂ)) = 1 := by exact_mod_cast hT2.1
    have hbc : (∑ i : Fin s, (T.weights i : ℂ) * (T.nodes i : ℂ)) = 1 / 2 := by
      calc (∑ i : Fin s, (T.weights i : ℂ) * (T.nodes i : ℂ))
          = ((∑ i : Fin s, T.weights i * T.nodes i : ℝ) : ℂ) := by push_cast; rfl
        _ = ((1 / 2 : ℝ) : ℂ) := by rw [hT2.2]
        _ = 1 / 2 := by norm_num
    have h1c : (∑ i : Fin s, (T.weights i : ℂ) * ((1 - T.nodes i : ℝ) : ℂ)) = 1 / 2 := by
      calc ∑ i : Fin s, (T.weights i : ℂ) * ((1 - T.nodes i : ℝ) : ℂ)
          = (∑ i : Fin s, (T.weights i : ℂ)) -
              ∑ i : Fin s, (T.weights i : ℂ) * (T.nodes i : ℂ) := by
            push_cast; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        _ = 1 - 1 / 2 := by rw [hb1, hbc]
        _ = 1 / 2 := by norm_num
    dsimp only [g']
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, h1c, hbc]
  have ho_g : (fun h : ℝ ↦ h • g h - h • jumpSuperop L ρ -
      (h ^ 2 / 2) • (UopL (jumpSuperop L ρ) + jumpSuperop L (ℒ ρ))) =o[nhds 0]
      fun h : ℝ ↦ h ^ 2 := by
    have h0 := isLittleO_mul_sub_of_hasDerivAt_zero hdg
    refine h0.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    rw [hg0, hg'_eq]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hd_ex_all : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Matrix.superopExp s ℒ ρ)
      (Matrix.superopExp t ℒ (ℒ ρ)) t :=
    fun t ↦ Matrix.hasDerivAt_superopExp ℒ ρ t
  have hd_ex2 : HasDerivAt (fun t : ℝ ↦ Matrix.superopExp t ℒ (ℒ ρ)) (ℒ (ℒ ρ)) 0 :=
    Matrix.hasDerivAt_superopExp_zero ℒ (ℒ ρ)
  have ho_ex : (fun h : ℝ ↦ Matrix.superopExp h ℒ ρ - ρ - h • ℒ ρ -
      (h ^ 2 / 2) • ℒ (ℒ ρ)) =o[nhds 0] fun h : ℝ ↦ h ^ 2 := by
    simpa only [Matrix.superopExp_zero, LinearMap.id_apply] using
      isLittleO_taylor_two_of_hasDerivAt hd_ex_all hd_ex2
  have hℒ2 : UopL (UopL ρ) + (UopL (jumpSuperop L ρ) + jumpSuperop L (ℒ ρ)) = ℒ (ℒ ρ) := by
    rw [hℒ_split (ℒ ρ)]
    conv_rhs => lhs; rw [hℒ_split ρ, map_add]
    rw [add_assoc]
  refine ((ho_conj.add ho_g).sub ho_ex).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only
  rw [kikDensityStep_def]
  change (schrodingerConj h Heff ρ - ρ - h • UopL ρ - (h ^ 2 / 2) • UopL (UopL ρ)) +
      (h • g h - h • jumpSuperop L ρ -
        (h ^ 2 / 2) • (UopL (jumpSuperop L ρ) + jumpSuperop L (ℒ ρ))) -
      (Matrix.superopExp h ℒ ρ - ρ - h • ℒ ρ - (h ^ 2 / 2) • ℒ (ℒ ρ)) =
    (schrodingerConj h Heff ρ + h • g h) - Matrix.superopExp h ℒ ρ
  have hsub : h • ℒ ρ = h • UopL ρ + h • jumpSuperop L ρ := by rw [hℒ_split ρ, smul_add]
  rw [hsub, ← hℒ2]
  simp only [smul_add]
  abel

/-- Instantiation on `explicitMidpointTableau`: the 2-stage explicit midpoint Kraus-is-King
scheme (`Sections 6.1–6.3`) is completely positive for all `h ≥ 0` and achieves second-order local
consistency `o(h^2)` for every Hermitian Hamiltonian `H` and jump family `L`. -/
theorem kikDensityStep_explicitMidpoint_cp_and_order_two {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : Fin P → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (∀ h : ℝ, 0 ≤ h →
      Matrix.IsCompletelyPositive
        (kikDensityMap explicitMidpointTableau (effectiveHamiltonian H L) L h)) ∧
      ((fun h : ℝ ↦
        kikDensityStep explicitMidpointTableau (effectiveHamiltonian H L) L h ρ -
          Matrix.superopExp h (Matrix.gklsGenerator H L) ρ) =o[nhds 0] fun h : ℝ ↦ h ^ 2) :=
  ⟨fun _ hh ↦ (isCompletelyPositive_kikDensityMap explicitMidpointTableau _ L hh
      explicitMidpointTableau_nonneg.1 explicitMidpointTableau_nonneg.2).2,
    kikDensityStep_local_order_two explicitMidpointTableau explicitMidpointTableau_isExplicit
      explicitMidpointTableau_isNodeConsistent explicitMidpointTableau_isOrderTwo hH L ρ⟩

end LocalConsistency

/-! ### 2. TT-Compressed Kraus-is-King (`Alg. 4.1`) & Hierarchical Jump Compression -/

section TTKrausIsKing

open NumericalAnalysis

/-- Submatrix `W^{(j)} = [L_0 v_j, …, L_{P-1} v_j] ∈ ℂ^{N × P}` formed by applying `P` single-site
jump operators to column `j` of `V` (`Sec. 4.4.3`, `main.tex` line 566). -/
def ttJumpCompressColSubmatrix {d : ℕ} {n : Fin d → ℕ} {P r : ℕ}
    (site : Fin P → Fin d) (op : (p : Fin P) → Matrix (Fin (n (site p))) (Fin (n (site p))) ℂ)
    (V : Matrix (MultiIndex n) (Fin r) ℂ) (j : Fin r) :
    Matrix (MultiIndex n) (Fin P) ℂ :=
  Matrix.of fun i p ↦ (singleSiteMatrix n (site p) (op p) *ᵥ (fun m ↦ V m j)) i

/-- Perturbed hierarchical aggregation `W = [W_tilde_0, …, W_tilde_{r-1}] ∈ ℂ^{N × (P * r)}`,
where each column submatrix `W^{(j)}` is compressed to `W_tilde^{(j)}` prior to outer
aggregation (`Sec. 4.4.3`). -/
def ttJumpCompressAll {d : ℕ} {n : Fin d → ℕ} {P r : ℕ}
    (W_tilde : (j : Fin r) → Matrix (MultiIndex n) (Fin P) ℂ) :
    Matrix (MultiIndex n) (Fin (P * r)) ℂ :=
  Matrix.of fun i col ↦
    if hP : 0 < P then
      let j : Fin r := ⟨col.1 / P, Nat.div_lt_of_lt_mul col.2⟩
      let p : Fin P := ⟨col.1 % P, Nat.mod_lt _ hP⟩
      W_tilde j i p
    else 0

/-- Error bound for two-level hierarchical jump compression (`Sec. 4.4.3`): if the compressed
submatrices `W_tilde_j` satisfy `‖W_j W_j† - W_tilde_j W_tilde_j†‖ ≤ τ_j` and outer compression
`W_final` has error `τ_outer`, then the total Frobenius error against `∑_j W_j W_j†` is bounded by
`∑_j τ_j + τ_outer`. -/
theorem frobenius_norm_ttJumpCompressAll_le {ι : Type*} [Fintype ι] {P r r_out : ℕ}
    (W_exact W_tilde : Fin r → Matrix ι (Fin P) ℂ)
    (W_final : Matrix ι (Fin r_out) ℂ)
    {τ_sub : Fin r → ℝ} {τ_outer : ℝ}
    (hsub : ∀ j : Fin r, ‖W_exact j * (W_exact j)ᴴ - W_tilde j * (W_tilde j)ᴴ‖ ≤ τ_sub j)
    (hout : ‖(∑ j : Fin r, W_tilde j * (W_tilde j)ᴴ) - W_final * W_finalᴴ‖ ≤ τ_outer) :
    ‖(∑ j : Fin r, W_exact j * (W_exact j)ᴴ) - W_final * W_finalᴴ‖ ≤
      (∑ j : Fin r, τ_sub j) + τ_outer := by
  have hsplit : (∑ j : Fin r, W_exact j * (W_exact j)ᴴ) - W_final * W_finalᴴ =
      ((∑ j : Fin r, W_exact j * (W_exact j)ᴴ) - ∑ j : Fin r, W_tilde j * (W_tilde j)ᴴ) +
        ((∑ j : Fin r, W_tilde j * (W_tilde j)ᴴ) - W_final * W_finalᴴ) := by
    abel
  rw [hsplit]
  have h1 : ‖(∑ j : Fin r, W_exact j * (W_exact j)ᴴ) - ∑ j : Fin r, W_tilde j * (W_tilde j)ᴴ‖ ≤
      ∑ j : Fin r, τ_sub j := by
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hsub j)
  exact (norm_add_le _ _).trans (add_le_add h1 hout)

/-- Exact identity equating the sum of rank-`P` column submatrix outer products
`∑ j, W^{(j)} (W^{(j)})†` (`ttJumpCompressColSubmatrix`) to `jumpSuperop L (V V†)`
(`Sec. 4.4.3`, `main.tex` lines 524–527 & 566). -/
theorem sum_ttJumpCompressColSubmatrix_eq_jumpSuperop {d P r : ℕ} {n : Fin d → ℕ}
    (site : Fin P → Fin d)
    (op : (p : Fin P) → Matrix (Fin (n (site p))) (Fin (n (site p))) ℂ)
    (V : Matrix (MultiIndex n) (Fin r) ℂ) :
    (∑ j : Fin r, ttJumpCompressColSubmatrix site op V j *
        (ttJumpCompressColSubmatrix site op V j)ᴴ) =
      jumpSuperop (fun p ↦ singleSiteMatrix n (site p) (op p)) (V * Vᴴ) := by
  ext a b
  rw [jumpSuperop_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [ttJumpCompressColSubmatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum,
    star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- 1-stage forward-Euler specialization of TT Kraus-is-King (`Alg. 4.1`, `Eq. (3.2)` with
`c_0 = 0`, `b_0 = 1`) using an approximate MPO propagator `U_approx` and exact jump operators; see
`alg41StageFactor` / `alg41FinalFactor` below for the general `s`-stage `Algorithm 4.1`. -/
def ttKikStep {d : ℕ} {n : Fin d → ℕ} {P : ℕ}
    (U_approx : ℝ → Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (L : Fin P → Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (h : ℝ) (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  U_approx h * ρ * (U_approx h)ᴴ +
    h • (U_approx h * (∑ p : Fin P, (L p * ρ * (L p)ᴴ)) * (U_approx h)ᴴ)

/-- Definitional expansion of `ttKikStep`. -/
theorem ttKikStep_def {d : ℕ} {n : Fin d → ℕ} {P : ℕ}
    (U_approx : ℝ → Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (L : Fin P → Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (h : ℝ) (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) :
    ttKikStep U_approx L h ρ =
      U_approx h * ρ * (U_approx h)ᴴ +
        h • (U_approx h * (∑ p : Fin P, (L p * ρ * (L p)ᴴ)) * (U_approx h)ᴴ) :=
  rfl

/-- Complete positivity and explicit Frobenius error bound comparing `ttKikStep` (with approximate
MPO propagator `‖U_approx h - schrodingerFlow h Heff‖ ≤ ε_u`) against `kikDensityStep
forwardEulerTableau`. -/
theorem ttKikStep_cp_and_error {d : ℕ} {n : Fin d → ℕ} {P : ℕ}
    (U_approx : ℝ → Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (Heff : Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (L : Fin P → Matrix (MultiIndex n) (MultiIndex n) ℂ)
    {h ε_u : ℝ} (hh : 0 ≤ h) (hdiff : ‖U_approx h - schrodingerFlow h Heff‖ ≤ ε_u)
    {ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ} (hρ : ρ.PosSemidef) :
    (ttKikStep U_approx L h ρ).PosSemidef ∧
      ‖ttKikStep U_approx L h ρ -
        kikDensityStep forwardEulerTableau Heff L h ρ‖ ≤
        (ε_u ^ 2 + 2 * ε_u * ‖schrodingerFlow h Heff‖) * ‖ρ + h • jumpSuperop L ρ‖ := by
  have hpsd1 : (U_approx h * ρ * (U_approx h)ᴴ).PosSemidef :=
    (isCompletelyPositive_singleKrausMap (U_approx h)).posSemidef hρ
  have hpsd2 : (h • (U_approx h * (∑ p : Fin P, (L p * ρ * (L p)ᴴ)) * (U_approx h)ᴴ)).PosSemidef :=
    by
    have hL : (∑ p : Fin P, L p * ρ * (L p)ᴴ).PosSemidef :=
      (isCompletelyPositive_jumpSuperop L).posSemidef hρ
    have hU : (U_approx h * (∑ p : Fin P, L p * ρ * (L p)ᴴ) * (U_approx h)ᴴ).PosSemidef :=
      (isCompletelyPositive_singleKrausMap (U_approx h)).posSemidef hL
    exact hU.smul (a := (h : ℂ)) (Complex.nonneg_iff.mpr ⟨hh, rfl⟩)
  refine ⟨hpsd1.add hpsd2, ?_⟩
  let σ := ρ + h • jumpSuperop L ρ
  have htt_eq : ttKikStep U_approx L h ρ = U_approx h * σ * (U_approx h)ᴴ := by
    rw [ttKikStep_def]
    simp only [σ, jumpSuperop_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hkik_eq : kikDensityStep forwardEulerTableau Heff L h ρ =
      schrodingerFlow h Heff * σ * (schrodingerFlow h Heff)ᴴ := by
    rw [kikDensityStep_def, Fin.sum_univ_one,
      show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl, kikDensityStage_zero_idx]
    simp only [forwardEulerTableau_weights_apply, Complex.ofReal_one, one_smul,
      forwardEulerTableau_nodes_apply, sub_zero, one_mul, zero_mul, schrodingerConj_zero]
    rw [schrodingerConj_apply, schrodingerConj_apply]
    simp only [σ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [htt_eq, hkik_eq]
  let Δ := U_approx h - schrodingerFlow h Heff
  let U := schrodingerFlow h Heff
  have hΔ : ‖Δ‖ ≤ ε_u := hdiff
  have hsplit : U_approx h * σ * (U_approx h)ᴴ - U * σ * Uᴴ =
      Δ * σ * Δᴴ + U * σ * Δᴴ + Δ * σ * Uᴴ := by
    have hU : U_approx h = U + Δ := by dsimp [Δ, U]; abel
    rw [hU, Matrix.conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  rw [hsplit]
  have hstar_norm : ∀ M : Matrix (MultiIndex n) (MultiIndex n) ℂ, ‖Mᴴ‖ = ‖M‖ :=
    Matrix.frobenius_norm_conjTranspose
  have hmul_le : ∀ A B : Matrix (MultiIndex n) (MultiIndex n) ℂ, ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
    Matrix.frobenius_norm_mul
  have h1 : ‖Δ * σ * Δᴴ‖ ≤ ε_u ^ 2 * ‖σ‖ := by
    calc ‖Δ * σ * Δᴴ‖ ≤ ‖Δ * σ‖ * ‖Δᴴ‖ := hmul_le _ _
      _ ≤ (‖Δ‖ * ‖σ‖) * ‖Δ‖ := by
          rw [hstar_norm]; exact mul_le_mul_of_nonneg_right (hmul_le _ _) (norm_nonneg _)
      _ = ‖Δ‖ ^ 2 * ‖σ‖ := by ring
      _ ≤ ε_u ^ 2 * ‖σ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΔ 2) (norm_nonneg _)
  have h2 : ‖U * σ * Δᴴ‖ ≤ ε_u * ‖U‖ * ‖σ‖ := by
    calc ‖U * σ * Δᴴ‖ ≤ ‖U * σ‖ * ‖Δᴴ‖ := hmul_le _ _
      _ ≤ (‖U‖ * ‖σ‖) * ‖Δ‖ := by
          rw [hstar_norm]; exact mul_le_mul_of_nonneg_right (hmul_le _ _) (norm_nonneg _)
      _ = ‖Δ‖ * ‖U‖ * ‖σ‖ := by ring
      _ ≤ ε_u * ‖U‖ * ‖σ‖ := by gcongr
  have h3 : ‖Δ * σ * Uᴴ‖ ≤ ε_u * ‖U‖ * ‖σ‖ := by
    calc ‖Δ * σ * Uᴴ‖ ≤ ‖Δ * σ‖ * ‖Uᴴ‖ := hmul_le _ _
      _ ≤ (‖Δ‖ * ‖σ‖) * ‖U‖ := by
          rw [hstar_norm]; exact mul_le_mul_of_nonneg_right (hmul_le _ _) (norm_nonneg _)
      _ = ‖Δ‖ * ‖U‖ * ‖σ‖ := by ring
      _ ≤ ε_u * ‖U‖ * ‖σ‖ := by gcongr
  calc ‖Δ * σ * Δᴴ + U * σ * Δᴴ + Δ * σ * Uᴴ‖
      ≤ ‖Δ * σ * Δᴴ + U * σ * Δᴴ‖ + ‖Δ * σ * Uᴴ‖ := norm_add_le _ _
    _ ≤ ‖Δ * σ * Δᴴ‖ + ‖U * σ * Δᴴ‖ + ‖Δ * σ * Uᴴ‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε_u ^ 2 * ‖σ‖ + ε_u * ‖U‖ * ‖σ‖ + ε_u * ‖U‖ * ‖σ‖ :=
        add_le_add (add_le_add h1 h2) h3
    _ = (ε_u ^ 2 + 2 * ε_u * ‖U‖) * ‖σ‖ := by ring

/-- Variable-rank complex factor matrix `V ∈ ℂ^{ι × r}` representing `ρ = V V†` across rank-changing
stages of `Algorithm 4.1` (`main.tex`, lines 396–426). -/
abbrev FactorMatrix (ι : Type*) := (r : ℕ) × Matrix ι (Fin r) ℂ

/-- Density matrix `V V†` generated by a factor matrix `V : FactorMatrix ι`. -/
def factorDensity {ι : Type*} (X : FactorMatrix ι) : Matrix ι ι ℂ :=
  X.2 * X.2ᴴ

/-- Definitional expansion of `factorDensity`. -/
theorem factorDensity_def {ι : Type*} (X : FactorMatrix ι) :
    factorDensity X = X.2 * X.2ᴴ := rfl

/-- Every factor matrix outer product `V V†` is unconditionally positive semidefinite. -/
theorem factorDensity_posSemidef {ι : Type*} [Finite ι] (X : FactorMatrix ι) :
    (factorDensity X).PosSemidef :=
  let _ : Fintype ι := Fintype.ofFinite ι
  Matrix.posSemidef_self_mul_conjTranspose X.2

/-- View a two-level TT factor matrix `F : TTFactorMatrix d n r b` as a `FactorMatrix`. -/
def TTFactorMatrix.toFactor {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {b : Fin r → Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n r b) : FactorMatrix (MultiIndex n) :=
  ⟨r, F.toFactorMatrix⟩

/-- `factorDensity F.toFactor` agrees with `F.toDensityMatrix`. -/
theorem factorDensity_toFactor {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {b : Fin r → Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n r b) :
    factorDensity F.toFactor = F.toDensityMatrix := by
  rw [factorDensity, TTFactorMatrix.toFactor, F.toDensityMatrix_def]

/-- Real scalar rescaling `c • V` of a factor matrix (`Alg. 4.1`, lines 410 & 420). -/
def factorScale {ι : Type*} (c : ℝ) (X : FactorMatrix ι) : FactorMatrix ι :=
  ⟨X.1, (c : ℂ) • X.2⟩

/-- Outer product identity `(c • V) (c • V)† = c^2 • (V V†)`. -/
theorem factorDensity_scale {ι : Type*} (c : ℝ) (X : FactorMatrix ι) :
    factorDensity (factorScale c X) = (c ^ 2 : ℝ) • factorDensity X := by
  ext a b
  rw [factorDensity, factorScale, Matrix.smul_apply, Complex.real_smul, factorDensity,
    Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- Column concatenation `[U, Y_0, …, Y_{k-1}]` (`Alg. 4.1`, lines 412 & 422). -/
def concatFactorCols {ι : Type*} {k : ℕ} (U : FactorMatrix ι) (Y : Fin k → FactorMatrix ι) :
    FactorMatrix ι :=
  let e : Fin (U.1 + ∑ j : Fin k, (Y j).1) ≃ Fin U.1 ⊕ (Σ j : Fin k, Fin (Y j).1) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  ⟨U.1 + ∑ j : Fin k, (Y j).1, Matrix.of fun row col ↦
    match e col with
    | Sum.inl c => U.2 row c
    | Sum.inr ⟨j, c⟩ => (Y j).2 row c⟩

/-- Concatenating factor blocks sums their outer-product density matrices. -/
theorem concatFactorCols_density {ι : Type*} {k : ℕ}
    (U : FactorMatrix ι) (Y : Fin k → FactorMatrix ι) :
    factorDensity (concatFactorCols U Y) =
      factorDensity U + ∑ j : Fin k, factorDensity (Y j) := by
  let e : Fin (U.1 + ∑ j : Fin k, (Y j).1) ≃ Fin U.1 ⊕ (Σ j : Fin k, Fin (Y j).1) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let M : Matrix ι (Fin (U.1 + ∑ j : Fin k, (Y j).1)) ℂ := (concatFactorCols U Y).2
  ext a b
  change (M * Mᴴ) a b = (factorDensity U + ∑ j : Fin k, factorDensity (Y j)) a b
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma,
    Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · rw [factorDensity, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [M, concatFactorCols, e]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [factorDensity, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [M, concatFactorCols, e]

/-- MPO approximation perturbation bound for `TT-Schrodinger-Solve`: if `‖U_approx - U(dt)‖ ≤ ε_u`,
applying `U_approx` to `X : FactorMatrix ι` approximates `schrodingerConj dt Heff (X X†)` within
`(ε_u^2 + 2 ε_u ‖U(dt)‖) ‖X X†‖`. -/
theorem frobenius_norm_mpoApprox_factor_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_approx Heff : Matrix ι ι ℂ) {dt ε_u : ℝ}
    (hdiff : ‖U_approx - schrodingerFlow dt Heff‖ ≤ ε_u) (X : FactorMatrix ι) :
    ‖factorDensity ⟨X.1, U_approx * X.2⟩ - schrodingerConj dt Heff (factorDensity X)‖ ≤
      (ε_u ^ 2 + 2 * ε_u * ‖schrodingerFlow dt Heff‖) * ‖factorDensity X‖ := by
  let σ := factorDensity X
  let Δ := U_approx - schrodingerFlow dt Heff
  let U := schrodingerFlow dt Heff
  have hleft : factorDensity ⟨X.1, U_approx * X.2⟩ = U_approx * σ * U_approxᴴ := by
    simp only [factorDensity, σ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hright : schrodingerConj dt Heff σ = U * σ * Uᴴ := schrodingerConj_apply dt Heff σ
  have hsplit : U_approx * σ * U_approxᴴ - U * σ * Uᴴ =
      Δ * σ * Δᴴ + U * σ * Δᴴ + Δ * σ * Uᴴ := by
    have hU : U_approx = U + Δ := by dsimp [Δ, U]; abel
    rw [hU, Matrix.conjTranspose_add]
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  rw [hleft, hright, hsplit]
  have hstar_norm : ∀ M : Matrix ι ι ℂ, ‖Mᴴ‖ = ‖M‖ := Matrix.frobenius_norm_conjTranspose
  have hmul_le : ∀ A B : Matrix ι ι ℂ, ‖A * B‖ ≤ ‖A‖ * ‖B‖ := Matrix.frobenius_norm_mul
  have h1 : ‖Δ * σ * Δᴴ‖ ≤ ε_u ^ 2 * ‖σ‖ := by
    calc ‖Δ * σ * Δᴴ‖ ≤ ‖Δ * σ‖ * ‖Δᴴ‖ := hmul_le _ _
      _ ≤ (‖Δ‖ * ‖σ‖) * ‖Δ‖ := by
          rw [hstar_norm]; exact mul_le_mul_of_nonneg_right (hmul_le _ _) (norm_nonneg _)
      _ = ‖Δ‖ ^ 2 * ‖σ‖ := by ring
      _ ≤ ε_u ^ 2 * ‖σ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (norm_nonneg _)
  have h2 : ‖U * σ * Δᴴ‖ ≤ ε_u * ‖U‖ * ‖σ‖ := by
    calc ‖U * σ * Δᴴ‖ ≤ ‖U * σ‖ * ‖Δᴴ‖ := hmul_le _ _
      _ ≤ (‖U‖ * ‖σ‖) * ‖Δ‖ := by
          rw [hstar_norm]; exact mul_le_mul_of_nonneg_right (hmul_le _ _) (norm_nonneg _)
      _ = ‖Δ‖ * ‖U‖ * ‖σ‖ := by ring
      _ ≤ ε_u * ‖U‖ * ‖σ‖ := by gcongr
  have h3 : ‖Δ * σ * Uᴴ‖ ≤ ε_u * ‖U‖ * ‖σ‖ := by
    calc ‖Δ * σ * Uᴴ‖ ≤ ‖Δ * σ‖ * ‖Uᴴ‖ := hmul_le _ _
      _ ≤ (‖Δ‖ * ‖σ‖) * ‖U‖ := by
          rw [hstar_norm]; exact mul_le_mul_of_nonneg_right (hmul_le _ _) (norm_nonneg _)
      _ = ‖Δ‖ * ‖U‖ * ‖σ‖ := by ring
      _ ≤ ε_u * ‖U‖ * ‖σ‖ := by gcongr
  calc ‖Δ * σ * Δᴴ + U * σ * Δᴴ + Δ * σ * Uᴴ‖
      ≤ ‖Δ * σ * Δᴴ + U * σ * Δᴴ‖ + ‖Δ * σ * Uᴴ‖ := norm_add_le _ _
    _ ≤ ‖Δ * σ * Δᴴ‖ + ‖U * σ * Δᴴ‖ + ‖Δ * σ * Uᴴ‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε_u ^ 2 * ‖σ‖ + ε_u * ‖U‖ * ‖σ‖ + ε_u * ‖U‖ * ‖σ‖ :=
        add_le_add (add_le_add h1 h2) h3
    _ = (ε_u ^ 2 + 2 * ε_u * ‖U‖) * ‖σ‖ := by ring

/-- Strong-recursive intermediate stage factors `V^m` (`m : Fin s`, representing stages `1, …, s`)
of the general `s`-stage `Algorithm 4.1` (`main.tex`, lines 405–413), parameterized by the three TT
subroutines `ttSolve` (`TT-Schrodinger-Solve`), `ttCompL` (`TT-Compress-L`), and `ttComp`
(`TT-Compress`), with stage-aligned jump factor `W^j ≈ L V^j` matching `Alg. 3.1`. -/
def alg41StageFactorAux {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) : (k : ℕ) → k < s → FactorMatrix ι := fun k hk ↦
  let τ_sub := τ / (3 * ((s : ℝ) + 1))
  let U_k := ttSolve (T.nodes ⟨k, hk⟩ * h) τ_sub V₀
  let Y : Fin k → FactorMatrix ι := fun j ↦
    let V_j := alg41StageFactorAux T h τ ttSolve ttCompL ttComp V₀ j.1 (by omega)
    let W_j := ttCompL τ_sub V_j
    let α := Real.sqrt (T.matrix ⟨k, hk⟩ ⟨j.1, by omega⟩ * h)
    ttSolve ((T.nodes ⟨k, hk⟩ - T.nodes ⟨j.1, by omega⟩) * h) (τ_sub / ((k : ℝ) + 1))
      (factorScale α W_j)
  ttComp τ_sub (concatFactorCols U_k Y)
termination_by k => k
decreasing_by exact j.2

/-- Definitional unfolding of `alg41StageFactorAux`. -/
theorem alg41StageFactorAux_def {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) (k : ℕ) (hk : k < s) :
    alg41StageFactorAux T h τ ttSolve ttCompL ttComp V₀ k hk =
      let τ_sub := τ / (3 * ((s : ℝ) + 1))
      let U_k := ttSolve (T.nodes ⟨k, hk⟩ * h) τ_sub V₀
      let Y : Fin k → FactorMatrix ι := fun j ↦
        let V_j := alg41StageFactorAux T h τ ttSolve ttCompL ttComp V₀ j.1 (by omega)
        let W_j := ttCompL τ_sub V_j
        let α := Real.sqrt (T.matrix ⟨k, hk⟩ ⟨j.1, by omega⟩ * h)
        ttSolve ((T.nodes ⟨k, hk⟩ - T.nodes ⟨j.1, by omega⟩) * h) (τ_sub / ((k : ℝ) + 1))
          (factorScale α W_j)
      ttComp τ_sub (concatFactorCols U_k Y) := by
  conv_lhs => rw [alg41StageFactorAux]

/-- Intermediate stage factor matrix `V^m` of `Algorithm 4.1` at stage `m : Fin s`. -/
def alg41StageFactor {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) (m : Fin s) : FactorMatrix ι :=
  alg41StageFactorAux T h τ ttSolve ttCompL ttComp V₀ m.1 m.2

/-- Definitional expansion of `alg41StageFactor`. -/
theorem alg41StageFactor_def {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) (m : Fin s) :
    alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ m =
      alg41StageFactorAux T h τ ttSolve ttCompL ttComp V₀ m.1 m.2 := rfl

/-- Final uncompressed/compressed step factor `V'` of `Algorithm 4.1` (`main.tex`, lines 417–422)
for a general `s`-stage Butcher tableau `T`. -/
def alg41FinalFactor {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) : FactorMatrix ι :=
  let τ_sub := τ / (3 * ((s : ℝ) + 1))
  let U_fin := ttSolve h τ_sub V₀
  let Y_fin : Fin s → FactorMatrix ι := fun i ↦
    let V_i := alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ i
    let W_i := ttCompL τ_sub V_i
    let β := Real.sqrt (T.weights i * h)
    ttSolve ((1 - T.nodes i) * h) (τ_sub / (s : ℝ)) (factorScale β W_i)
  ttComp τ_sub (concatFactorCols U_fin Y_fin)

/-- Unnormalized output density matrix `V' (V')†` of `Algorithm 4.1`. -/
def alg41FinalDensity {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) : Matrix ι ι ℂ :=
  factorDensity (alg41FinalFactor T h τ ttSolve ttCompL ttComp V₀)

/-- Definitional expansion of `alg41FinalDensity`. -/
theorem alg41FinalDensity_def {ι : Type*} {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) :
    alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ =
      factorDensity (alg41FinalFactor T h τ ttSolve ttCompL ttComp V₀) := rfl

/-- Trace-normalized output density matrix `(V' / ‖V'‖_F)(V' / ‖V'‖_F)† = Tr(V' V'†)⁻¹ (V' V'†)`
of `Algorithm 4.1` (`main.tex`, line 425). -/
def alg41FinalDensityNormalized {ι : Type*} [Fintype ι] {s : ℕ} (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (V₀ : FactorMatrix ι) : Matrix ι ι ℂ :=
  let ρ' := alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀
  (ρ'.trace)⁻¹ • ρ'

/-- Every intermediate stage density matrix `V^m (V^m)†` of `Algorithm 4.1` is positive
semidefinite. -/
theorem alg41StageDensity_posSemidef {ι : Type*} [Finite ι] {s : ℕ} (T : ButcherTableau s)
    (h τ : ℝ) (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι) (V₀ : FactorMatrix ι) (m : Fin s) :
    (factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ m)).PosSemidef :=
  factorDensity_posSemidef _

/-- The unnormalized output `alg41FinalDensity` of `Algorithm 4.1` is positive semidefinite. -/
theorem alg41FinalDensity_posSemidef {ι : Type*} [Finite ι] {s : ℕ} (T : ButcherTableau s)
    (h τ : ℝ) (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι) (V₀ : FactorMatrix ι) :
    (alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀).PosSemidef :=
  factorDensity_posSemidef _

/-- Equivalence between `alg41FinalDensityNormalized` and the Frobenius-normalized factor outer
product `(V' / ‖V'‖_F) (V' / ‖V'‖_F)†` (`Alg. 4.1`, line 425), together with
`Matrix.IsDensityMatrix` whenever `V' ≠ 0`. -/
theorem alg41FinalDensityNormalized_isDensityMatrix {ι : Type*} [Fintype ι] {s : ℕ}
    (T : ButcherTableau s) (h τ : ℝ)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι) (V₀ : FactorMatrix ι)
    (hV' : (alg41FinalFactor T h τ ttSolve ttCompL ttComp V₀).2 ≠ 0) :
    let V' := (alg41FinalFactor T h τ ttSolve ttCompL ttComp V₀).2
    let Vnorm : Matrix ι (Fin _) ℂ := ((‖V'‖⁻¹ : ℝ) : ℂ) • V'
    alg41FinalDensityNormalized T h τ ttSolve ttCompL ttComp V₀ = Vnorm * Vnormᴴ ∧
      (alg41FinalDensityNormalized T h τ ttSolve ttCompL ttComp V₀).IsDensityMatrix := by
  intro V' Vnorm
  have hnorm_ne : (‖V'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hV')
  have heq : alg41FinalDensityNormalized T h τ ttSolve ttCompL ttComp V₀ = Vnorm * Vnormᴴ := by
    rw [alg41FinalDensityNormalized, alg41FinalDensity, factorDensity_def]
    dsimp only [V', Vnorm]
    rw [trace_mul_conjTranspose_eq_frobenius_norm_sq, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
    congr 1
    push_cast
    field_simp [hnorm_ne]
  have htr := trace_smul_inv_frobenius_norm_mul_conjTranspose hV'
  exact ⟨heq, heq ▸ Matrix.isDensityMatrix_iff.mpr ⟨htr.1, htr.2.2⟩⟩

private lemma real_smul_matrix' {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- When the TT subroutines `ttSolve`, `ttCompL`, and `ttComp` are exact at the density-matrix
level, `Algorithm 4.1` reproduces `kikDensityStage` and `kikDensityStep` identically for every
`s`-stage Butcher tableau with `0 ≤ h`, `0 ≤ a_{ij}`, and `0 ≤ b_i`. -/
theorem alg41_exact_eq_kikDensityStep {ι : Type*} [Fintype ι] [DecidableEq ι] {P s : ℕ}
    (T : ButcherTableau s) (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ)
    {h : ℝ} (τ : ℝ) (hh : 0 ≤ h) (ha : ∀ i j : Fin s, 0 ≤ T.matrix i j)
    (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (ttSolve : ℝ → ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttCompL : ℝ → FactorMatrix ι → FactorMatrix ι)
    (ttComp : ℝ → FactorMatrix ι → FactorMatrix ι)
    (hSolve : ∀ dt tol X,
      factorDensity (ttSolve dt tol X) = schrodingerConj dt Heff (factorDensity X))
    (hCompL : ∀ tol X, factorDensity (ttCompL tol X) = jumpSuperop L (factorDensity X))
    (hComp : ∀ tol X, factorDensity (ttComp tol X) = factorDensity X)
    (V₀ : FactorMatrix ι) :
    (∀ m : Fin s,
      factorDensity (alg41StageFactor T h τ ttSolve ttCompL ttComp V₀ m) =
        kikDensityStage T Heff L h (factorDensity V₀) m) ∧
      alg41FinalDensity T h τ ttSolve ttCompL ttComp V₀ =
        kikDensityStep T Heff L h (factorDensity V₀) := by
  have hstage : ∀ (k : ℕ) (hk : k < s),
      factorDensity (alg41StageFactorAux T h τ ttSolve ttCompL ttComp V₀ k hk) =
        kikDensityStage T Heff L h (factorDensity V₀) ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      conv_lhs => rw [alg41StageFactorAux]
      rw [hComp, concatFactorCols_density, hSolve]
      cases m with
      | zero =>
        rw [kikDensityStage_zero_idx, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      | succ m' =>
        rw [kikDensityStage_succ_idx, real_smul_matrix' h, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hSolve, factorDensity_scale, Real.sq_sqrt (mul_nonneg (ha _ _) hh), real_smul_matrix',
          hCompL, ih j.1 j.2 (by omega), map_smul, Complex.ofReal_mul,
          mul_comm (T.matrix _ _ : ℂ) _, smul_smul]
  refine ⟨fun m ↦ hstage m.1 m.2, ?_⟩
  rw [alg41FinalDensity, alg41FinalFactor, hComp, concatFactorCols_density, hSolve,
    kikDensityStep_def, real_smul_matrix' h, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hSolve, factorDensity_scale, Real.sq_sqrt (mul_nonneg (hb i) hh), real_smul_matrix', hCompL,
    alg41StageFactor, hstage i.1 i.2, map_smul, Complex.ofReal_mul,
    mul_comm (T.weights i : ℂ) _, smul_smul]

end TTKrausIsKing

end Papers.arxiv_2605_01494

end
