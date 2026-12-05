module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00714.BoundedDomainCorollaries
public import Papers.arxiv_2604_00714.ComplexBoundedDomainCore
public import Papers.arxiv_2604_00714.TransmutationOperators

/-!
# Transmuted Multidimensional Cartwright–McMullen Characterization (Section 7.3)

Formalization of Theorem 7.10 and its Remark 3.3 complex-valued
extension from *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`, `formato_plano_sin_color.tex`, Sections 3 and 7.3, lines 282–284 and
691–714) by Daniel Cao Labora and Marc Jornet, proved under standard Lean axioms.

Because $\phi \in \Xi$ is continuous and coordinatewise strictly increasing on $[a, T]$
(`IsContinuousBoxStrictlyIncreasing`, which strictly generalizes the classical $C^1$ setting),
conjugation by the isometric composition equivalence $Q_\phi$ reduces Theorem 7.10 directly to
Corollary 5.6 (`\label{th_CM2244}`, `corollary_5_6_L1_box`) on $\mathrm{L}^1((\phi(a), \phi(T)))$.
By Remark 3.3, any $\mathbb{C}$-linear operator family on
$\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi), \mathbb{C})$ preserving real-valued
functions reduces via real restriction to Theorem 7.10.

## Main declarations

- `theorem_7_10_cartwrightMcMullen_transmutation`: Theorem 7.10
  characterizing $I_{a,\phi}^\alpha$ on $\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume}\circ\phi))$
  for continuous $\phi \in \Xi$ via transmutation and Corollary 5.6.
- `theorem_7_10_hypotheses_jointly_satisfied_non_c1`: Joint non-vacuity witness showing all
  hypotheses of Theorem 7.10 hold simultaneously on a non-$C^1$ two-dimensional integrator $\phi$.
- `transmutedRLOpOpenComplex`, `pullbackConstOneComplex`: Complexification of $I_{a,\phi}^\alpha$
  and the constant-$1$ element on $\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume}\circ\phi),
  \mathbb{C})$.
- `theorem_7_10_cartwrightMcMullen_transmutation_complex`: Remark 3.3 complex-valued version of
  Theorem 7.10.
- `theorem_7_10_complex_hypotheses_jointly_satisfied`: Non-$C^1$ two-dimensional joint non-vacuity
  witness for the complex characterization.
-/

public section

namespace Papers.arxiv_2604_00714

open MeasureTheory

/-! ### 1. Real Theorem 7.10 and Non-$C^1$ Witness -/

/-- **Theorem 7.10**:
fix $n \ge 1$ and $a, T \in \mathbb{R}^n$ with $a_j < T_j$, and let $\phi \in \Xi$ be continuous
and coordinatewise strictly increasing on $[a, T]$ (`IsContinuousBoxStrictlyIncreasing a T φ`).
If $(J_{a,\phi}^\alpha)_{\alpha \in [0, \infty)^n}$ is a family of continuous linear operators on
$\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi))$ satisfying:
1. **Identity**: $J_{a,\phi}^{e_i} = I_{a,\phi}^{e_i}$ for all $i \in \{1, \dots, n\}$;
2. **Index law**: $J_{a,\phi}^{\alpha + \beta} = J_{a,\phi}^\alpha \circ J_{a,\phi}^\beta$ for all
   $\alpha, \beta \in [0, \infty)^n$;
3. **Continuity**: $\alpha \mapsto J_{a,\phi}^\alpha 1$ is continuous at at least one point
   $\alpha_0 \in (0, \infty)^n$;

then $J_{a,\phi}^\alpha = I_{a,\phi}^\alpha$ (`transmutedRLOpOpen`) for every
$\alpha \in [0, \infty)^n$. (Continuity of $\phi$ is necessary by
`counterexample_discontinuous_phi_compOp_not_injective` and
`counterexample_discontinuous_phi_rl_semigroup_fails`.) -/
theorem theorem_7_10_cartwrightMcMullen_transmutation {n : ℕ} (hn : 1 ≤ n)
    {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (J : (Fin n → ℝ) →
      (Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T) →L[ℝ]
        Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = transmutedRLOpOpen haT hφ (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (pullbackConstOne haT hφ)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = transmutedRLOpOpen haT hφ α (mem_nonnegOrthant_iff.mp hα) := by
  have hle : ∀ i, a i ≤ T i := fun i ↦ (haT i).le
  let e := compOpLpOpenEquiv hle hφ volume 1
  let Q := e.toLinearIsometry.toContinuousLinearMap
  let Qinv := e.symm.toLinearIsometry.toContinuousLinearMap
  let Jbase : (Fin n → ℝ) →
      (Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))) →L[ℝ]
        Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T)))) :=
    fun α ↦ Qinv.comp ((J α).comp Q)
  have hJbase_basis : ∀ i : Fin n,
      Jbase (stdBasisVec i) =
        multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top (stdBasisVec i) (stdBasisVec_nonneg i) :=
    fun i ↦ ContinuousLinearMap.ext fun g ↦ by
      simp only [Jbase, Q, Qinv, h_basis i, transmutedRLOpOpen_def,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply, e]
  have hJbase_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n,
      Jbase (α + β) = (Jbase α).comp (Jbase β) :=
    fun α hα β hβ ↦ ContinuousLinearMap.ext fun g ↦ by
      simp only [Jbase, Q, Qinv, h_add α hα β hβ, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
  have hJbase_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ Jbase γ (contToLp (hφ.lt_of_lt haT) 1 1)) α₀ := by
    obtain ⟨α₀, hα₀, hcont₀⟩ := h_cont
    refine ⟨α₀, hα₀, ?_⟩
    have heq : (fun γ : Fin n → ℝ ↦ Jbase γ (contToLp (hφ.lt_of_lt haT) 1 1)) =
        fun γ ↦ Qinv (J γ (pullbackConstOne haT hφ)) := by
      funext γ
      simp only [Jbase, Q, Qinv, pullbackConstOne_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, e]
    rw [heq]
    exact Qinv.continuous.continuousAt.comp hcont₀
  have hbase_eq := corollary_5_6_L1_box hn (hφ.lt_of_lt haT) Jbase
    hJbase_basis hJbase_add hJbase_cont
  intro α hα
  refine ContinuousLinearMap.ext fun g ↦ ?_
  have h1 := congrArg (fun L ↦ Q (L (Qinv g))) (hbase_eq α hα)
  simp only [Jbase, Q, Qinv, transmutedRLOpOpen_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, e] at h1 ⊢
  exact h1

/-- **Joint non-vacuity witness for Theorem 7.10**:
there exists a non-$C^1$ continuous coordinatewise strictly increasing integrator $\phi$ on
$[0, 1]^2$ together with a family of bounded linear operators $J_{0,\phi}^\alpha$ jointly
satisfying all hypotheses of `theorem_7_10_cartwrightMcMullen_transmutation`. -/
theorem theorem_7_10_hypotheses_jointly_satisfied_non_c1 :
    ∃ (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (hφ : IsContinuousBoxStrictlyIncreasing (0 : Fin 2 → ℝ) (onesVec 2) φ)
      (J : (Fin 2 → ℝ) →
        (Lp ℝ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2)) →L[ℝ]
          Lp ℝ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2)))),
      ¬ DifferentiableAt ℝ φ (fun _ ↦ 1 / 2) ∧
      (∀ i : Fin 2,
        J (stdBasisVec i) =
          transmutedRLOpOpen (a := 0) (T := onesVec 2) (fun _ ↦ by simp [onesVec_apply]) hφ
            (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
      (∀ α ∈ nonnegOrthant 2, ∀ β ∈ nonnegOrthant 2, J (α + β) = (J α).comp (J β)) ∧
      (∃ α₀ ∈ posOrthant 2,
        ContinuousAt
          (fun γ : Fin 2 → ℝ ↦
            J γ (pullbackConstOne (a := 0) (T := onesVec 2)
              (fun _ ↦ by simp [onesVec_apply]) hφ))
          α₀) := by
  obtain ⟨φ, hφ, hnot_diff, _, _, hcont_on⟩ := exists_non_c1_2d_transmutation_witness
  have h01 : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < onesVec 2 i := fun _ ↦ by simp [onesVec_apply]
  let J : (Fin 2 → ℝ) →
      (Lp ℝ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2)) →L[ℝ]
        Lp ℝ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2))) :=
    fun α ↦ transmutedRLOpOpen h01 hφ (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
  have hJ_eq : ∀ (α : Fin 2 → ℝ) (hα : ∀ i, 0 ≤ α i),
      J α = transmutedRLOpOpen h01 hφ α hα := by
    intro α hα
    have hmax : (fun j ↦ max (α j) 0) = α := funext fun j ↦ max_eq_left (hα j)
    dsimp only [J]
    congr 1
  refine ⟨φ, hφ, J, hnot_diff, ?_, ?_, ?_⟩
  · intro i
    exact hJ_eq (stdBasisVec i) (stdBasisVec_nonneg i)
  · intro α hα β hβ
    have hα' := mem_nonnegOrthant_iff.mp hα
    have hβ' := mem_nonnegOrthant_iff.mp hβ
    rw [hJ_eq (α + β) (fun i ↦ add_nonneg (hα' i) (hβ' i)), hJ_eq α hα', hJ_eq β hβ']
    exact transmutedRLOpOpen_add h01 hφ hα' hβ'
  · refine ⟨onesVec 2, mem_posOrthant_iff.mpr fun _ ↦ by simp [onesVec_apply], ?_⟩
    exact hcont_on.continuousAt
      ((isOpen_posOrthant 2).mem_nhds (mem_posOrthant_iff.mpr fun _ ↦ by simp [onesVec_apply]))

/-! ### 2. Complex Transmuted Operators and Remark 3.3 Complex Theorem 7.10 -/

/-- Complex transmuted Riemann–Liouville fractional integral on
$\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi), \mathbb{C})$ for continuous
$\phi \in \Xi$ and $\alpha \in [0, \infty)^n$. -/
noncomputable def transmutedRLOpOpenComplex {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    Lp ℂ 1 (pullbackOpenBoxMeasure φ volume a T) →L[ℂ]
      Lp ℂ 1 (pullbackOpenBoxMeasure φ volume a T) :=
  complexifyLpCLM (pullbackOpenBoxMeasure φ volume a T) 1 (transmutedRLOpOpen haT hφ α hα)

/-- Unfolding equality for `transmutedRLOpOpenComplex`. -/
theorem transmutedRLOpOpenComplex_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    transmutedRLOpOpenComplex haT hφ α hα =
      complexifyLpCLM (pullbackOpenBoxMeasure φ volume a T) 1
        (transmutedRLOpOpen haT hφ α hα) := by rfl

/-- Congruence of `transmutedRLOpOpenComplex` under order equality. -/
theorem transmutedRLOpOpenComplex_congr_order {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {α β : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (h : α = β) :
    transmutedRLOpOpenComplex haT hφ α hα = transmutedRLOpOpenComplex haT hφ β hβ := by
  subst h; rfl

/-- Semigroup law for `transmutedRLOpOpenComplex`:
$I_{a,\phi}^{\alpha + \beta} = I_{a,\phi}^\alpha \circ I_{a,\phi}^\beta$ for
$\alpha, \beta \in [0, \infty)^n$. -/
theorem transmutedRLOpOpenComplex_add {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {α β : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    transmutedRLOpOpenComplex haT hφ (α + β) (fun i ↦ add_nonneg (hα i) (hβ i)) =
      (transmutedRLOpOpenComplex haT hφ α hα).comp
        (transmutedRLOpOpenComplex haT hφ β hβ) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [transmutedRLOpOpenComplex_def, ContinuousLinearMap.comp_apply, complexifyLpCLM_apply,
    map_add, lpComplexRe_lpRealToComplex, lpComplexIm_lpRealToComplex,
    lpComplexRe_I_smul_lpRealToComplex, lpComplexIm_I_smul_lpRealToComplex,
    map_zero, smul_zero, add_zero, zero_add]
  rw [← ContinuousLinearMap.comp_apply (transmutedRLOpOpen haT hφ α hα),
    ← ContinuousLinearMap.comp_apply (transmutedRLOpOpen haT hφ α hα),
    ← transmutedRLOpOpen_add haT hφ hα hβ]

/-- `transmutedRLOpOpenComplex` preserves real-valued functions. -/
theorem transmutedRLOpOpenComplex_preserves_real {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i < T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (g : Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T)) :
    IsLpComplexReal (transmutedRLOpOpenComplex haT hφ α hα
      (lpRealToComplex (pullbackOpenBoxMeasure φ volume a T) 1 g)) := by
  rw [transmutedRLOpOpenComplex_def, complexifyLpCLM_lpRealToComplex]
  exact isLpComplexReal_lpRealToComplex _ 1 _

/-- Constant-$1$ element of
$\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi), \mathbb{C})$. -/
noncomputable def pullbackConstOneComplex {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    Lp ℂ 1 (pullbackOpenBoxMeasure φ volume a T) :=
  lpRealToComplex (pullbackOpenBoxMeasure φ volume a T) 1 (pullbackConstOne haT hφ)

/-- Unfolding equality for `pullbackConstOneComplex`. -/
theorem pullbackConstOneComplex_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    pullbackConstOneComplex haT hφ =
      lpRealToComplex (pullbackOpenBoxMeasure φ volume a T) 1 (pullbackConstOne haT hφ) := by rfl

/-- **Complex Theorem 7.10 (`\label{CartMc_several222}`, Remark 3.3)**:
if $(J_{a,\phi}^\alpha)_{\alpha \in [0, \infty)^n}$ is a family of $\mathbb{C}$-linear
continuous operators on $\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume}\circ\phi), \mathbb{C})$
that preserves real-valued functions (`h_real`), satisfies $J_{a,\phi}^{e_i} = I_{a,\phi}^{e_i}$,
the index law on $[0, \infty)^n$, and continuity of $\alpha \mapsto J_{a,\phi}^\alpha 1$ at one
point $\alpha_0 \in (0, \infty)^n$, then $J_{a,\phi}^\alpha = I_{a,\phi}^\alpha$
(`transmutedRLOpOpenComplex`) for all $\alpha \in [0, \infty)^n$. -/
theorem theorem_7_10_cartwrightMcMullen_transmutation_complex {n : ℕ} (hn : 1 ≤ n)
    {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (J : (Fin n → ℝ) →
      (Lp ℂ 1 (pullbackOpenBoxMeasure φ volume a T) →L[ℂ]
        Lp ℂ 1 (pullbackOpenBoxMeasure φ volume a T)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) =
        transmutedRLOpOpenComplex haT hφ (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n,
      ∀ g : Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T),
        IsLpComplexReal (J α (lpRealToComplex (pullbackOpenBoxMeasure φ volume a T) 1 g)))
    (h_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (pullbackConstOneComplex haT hφ)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = transmutedRLOpOpenComplex haT hφ α (mem_nonnegOrthant_iff.mp hα) := by
  let μ := pullbackOpenBoxMeasure φ volume a T
  let R := fun α ↦ lpRealRestriction μ 1 (J α)
  have hR_basis : ∀ i : Fin n,
      R (stdBasisVec i) = transmutedRLOpOpen haT hφ (stdBasisVec i) (stdBasisVec_nonneg i) :=
    fun i ↦ ContinuousLinearMap.ext fun g ↦ by
      simp [R, μ, lpRealRestriction_apply, h_basis i, transmutedRLOpOpenComplex_def]
  have hR_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n,
      R (α + β) = (R α).comp (R β) := fun α hα β hβ ↦ by
    rw [show R (α + β) = lpRealRestriction μ 1 (J (α + β)) from rfl, h_add α hα β hβ,
      lpRealRestriction_comp_of_preserves_real_lp _ 1 (h_real β hβ)]
  have hR_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ R γ (pullbackConstOne haT hφ)) α₀ := by
    obtain ⟨α₀, hα₀, hcont₀⟩ := h_cont
    refine ⟨α₀, hα₀, ?_⟩
    have hcont_re :
        ContinuousAt (fun γ ↦ lpComplexRe μ 1 (J γ (pullbackConstOneComplex haT hφ))) α₀ :=
      (lpComplexRe μ 1).continuous.continuousAt.comp hcont₀
    refine hcont_re.congr (Filter.Eventually.of_forall fun γ ↦ ?_)
    simp only [R, μ, pullbackConstOneComplex_def, lpRealRestriction_apply]
  have hR_eq :=
    theorem_7_10_cartwrightMcMullen_transmutation hn haT hφ R hR_basis hR_add hR_cont
  intro α hα
  rw [eq_complexify_of_preserves_real_lp μ 1 (J α) (h_real α hα)]
  change complexifyLpCLM μ 1 (R α) =
    transmutedRLOpOpenComplex haT hφ α (mem_nonnegOrthant_iff.mp hα)
  rw [hR_eq α hα, transmutedRLOpOpenComplex_def]

/-- **Joint non-vacuity witness for Complex Theorem 7.10 (`\label{CartMc_several222}`,
Remark 3.3)**: there exists a non-$C^1$ continuous coordinatewise strictly increasing integrator
$\phi$ on $[0, 1]^2$ together with a $\mathbb{C}$-linear family $J_{0,\phi}^\alpha$ jointly
satisfying all hypotheses of `theorem_7_10_cartwrightMcMullen_transmutation_complex`. -/
theorem theorem_7_10_complex_hypotheses_jointly_satisfied :
    ∃ (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (hφ : IsContinuousBoxStrictlyIncreasing (0 : Fin 2 → ℝ) (onesVec 2) φ)
      (J : (Fin 2 → ℝ) →
        (Lp ℂ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2)) →L[ℂ]
          Lp ℂ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2)))),
      ¬ DifferentiableAt ℝ φ (fun _ ↦ 1 / 2) ∧
      (∀ i : Fin 2,
        J (stdBasisVec i) =
          transmutedRLOpOpenComplex (a := 0) (T := onesVec 2)
            (fun _ ↦ by simp [onesVec_apply]) hφ
            (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
      (∀ α ∈ nonnegOrthant 2, ∀ β ∈ nonnegOrthant 2, J (α + β) = (J α).comp (J β)) ∧
      (∀ α ∈ nonnegOrthant 2,
        ∀ g : Lp ℝ 1 (pullbackOpenBoxMeasure φ volume 0 (onesVec 2)),
          IsLpComplexReal
            (J α (lpRealToComplex (pullbackOpenBoxMeasure φ volume 0 (onesVec 2)) 1 g))) ∧
      (∃ α₀ ∈ posOrthant 2,
        ContinuousAt
          (fun γ : Fin 2 → ℝ ↦
            J γ (pullbackConstOneComplex (a := 0) (T := onesVec 2)
              (fun _ ↦ by simp [onesVec_apply]) hφ))
          α₀) := by
  obtain ⟨φ, hφ, hnot_diff, _, _, hcont_on⟩ := exists_non_c1_2d_transmutation_witness
  have h01 : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < onesVec 2 i := fun _ ↦ by simp [onesVec_apply]
  let J : (Fin 2 → ℝ) →
      (Lp ℂ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2)) →L[ℂ]
        Lp ℂ 1 (pullbackOpenBoxMeasure φ volume (0 : Fin 2 → ℝ) (onesVec 2))) :=
    fun α ↦
      transmutedRLOpOpenComplex h01 hφ (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
  have hJ_eq : ∀ (α : Fin 2 → ℝ) (hα : ∀ i, 0 ≤ α i),
      J α = transmutedRLOpOpenComplex h01 hφ α hα := fun α hα ↦
    transmutedRLOpOpenComplex_congr_order h01 hφ _ _ (funext fun j ↦ max_eq_left (hα j))
  refine ⟨φ, hφ, J, hnot_diff, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hJ_eq (stdBasisVec i) (stdBasisVec_nonneg i)
  · intro α hα β hβ
    have hα' := mem_nonnegOrthant_iff.mp hα
    have hβ' := mem_nonnegOrthant_iff.mp hβ
    rw [hJ_eq (α + β) (fun i ↦ add_nonneg (hα' i) (hβ' i)), hJ_eq α hα', hJ_eq β hβ']
    exact transmutedRLOpOpenComplex_add h01 hφ hα' hβ'
  · intro α _ g
    exact transmutedRLOpOpenComplex_preserves_real h01 hφ _ g
  · have hones : onesVec 2 ∈ posOrthant 2 :=
      mem_posOrthant_iff.mpr fun _ ↦ by simp [onesVec_apply]
    refine ⟨onesVec 2, hones, ?_⟩
    have hcont_at := hcont_on.continuousAt ((isOpen_posOrthant 2).mem_nhds hones)
    have heq : (fun γ : Fin 2 → ℝ ↦ J γ (pullbackConstOneComplex h01 hφ)) =
        fun γ ↦ lpRealToComplex (pullbackOpenBoxMeasure φ volume 0 (onesVec 2)) 1
          (transmutedRLOpOpen h01 hφ (fun j ↦ max (γ j) 0) (fun _ ↦ le_max_right _ _)
            (pullbackConstOne h01 hφ)) := funext fun γ ↦ by
      dsimp only [J]
      rw [transmutedRLOpOpenComplex_def, pullbackConstOneComplex_def,
        complexifyLpCLM_lpRealToComplex]
    rw [heq]
    exact (lpRealToComplex (pullbackOpenBoxMeasure φ volume 0 (onesVec 2))
      1).continuous.continuousAt.comp hcont_at

end Papers.arxiv_2604_00714
