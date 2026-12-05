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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.BoundedDomainCore
public import Papers.arxiv_2604_00714.BoundedDomainCorollaries
public import Papers.arxiv_2604_00714.ComplexBoundedDomainCore
public import Papers.arxiv_2604_00714.MultidimBoxKernel
public import Papers.arxiv_2604_00714.MultidimRLCont
public import Papers.arxiv_2604_00714.MultidimRLLp
public import Papers.arxiv_2604_00714.RiemannLiouville1D

/-!
# Complex-Valued Bounded-Domain Characterizations (Remark 3.3)

Formalization of Remark 3.3 (`[Complex-valued functions]`, `formato_plano_sin_color.tex` lines
282–284) of *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved under standard Lean axioms.

Every $\mathbb{C}$-linear operator family acting on $L^p(\mu, \mathbb{C})$ ($1 \le p < \infty$) or
$C([a, T], \mathbb{C})$ that maps real-valued functions to real-valued functions coincides with the
complexification of its real restriction, reducing Theorem 3.1, Remark 3.2, Corollaries 4.7 and
4.10,
and Corollaries 5.5 and 5.6 to the real-valued characterizations.

## Source correspondence

* Section 3, Remark 3.3 (`formato_plano_sin_color.tex` lines 282–284) applied to:
  * Theorem 3.1: `theorem_3_1_cartwrightMcMullen_several_Lp_complex`,
    `theorem_3_1_cartwrightMcMullen_several_cont_complex`.
  * Remark 3.2: `remark_3_2_cartwrightMcMullen_several_Lp_box_complex`,
    `remark_3_2_cartwrightMcMullen_several_cont_box_complex`.
  * Section 4.2, Corollaries 4.7 & 4.10:
    `corollary_4_7_L1_zero_Ioo_complex`, `corollary_4_10_L1_Ioo_complex`.
  * Section 5.2, Corollaries 5.5 & 5.6:
    `corollary_5_5_L1_zero_box_complex`, `corollary_5_6_L1_box_complex`, together with
    `boundedBox_singlePointCont_Lp_complex` and `boundedBox_singlePointCont_cont_complex`.
-/

namespace Papers.arxiv_2604_00714

open MeasureTheory Set Filter Topology

public section

open scoped ENNReal Topology

/-! ### 1. Complex Multidimensional Riemann–Liouville Operators -/

/-- Complex multidimensional Riemann–Liouville fractional integral on $C([a, T], \mathbb{C})$. -/
noncomputable def multidimRLContComplex {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ) :=
  complexifyContCLM (closedBox a T) (multidimRLCont haT α hα)

/-- Unfolding formula for `multidimRLContComplex`. -/
theorem multidimRLContComplex_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    multidimRLContComplex haT α hα = complexifyContCLM (closedBox a T) (multidimRLCont haT α hα) :=
  by rfl

/-- Complex multidimensional Riemann–Liouville fractional integral on
$L^p(\mathrm{openBox}\,a\,T, \mathbb{C})$ for $1 \le p < \infty$. -/
noncomputable def multidimRLLpComplex {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T)) :=
  complexifyLpCLM (volume.restrict (openBox a T)) p (multidimRLLp haT hp α hα)

/-- Unfolding formula for `multidimRLLpComplex`. -/
theorem multidimRLLpComplex_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    multidimRLLpComplex haT hp α hα =
      complexifyLpCLM (volume.restrict (openBox a T)) p (multidimRLLp haT hp α hα) := by rfl

/-- Congruence of `multidimRLContComplex` under order equality. -/
theorem multidimRLContComplex_congr_order {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) (h : α = β) :
    multidimRLContComplex haT α hα = multidimRLContComplex haT β hβ := by
  subst h; rfl

/-- Congruence of `multidimRLLpComplex` under order equality. -/
theorem multidimRLLpComplex_congr_order {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α β : Fin n → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) (h : α = β) :
    multidimRLLpComplex haT hp α hα = multidimRLLpComplex haT hp β hβ := by
  subst h; rfl

/-- Semigroup law for `multidimRLContComplex`. -/
theorem multidimRLContComplex_comp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    (multidimRLContComplex haT α hα).comp (multidimRLContComplex haT β hβ) =
      multidimRLContComplex haT (α + β) (fun j ↦ add_nonneg (hα j) (hβ j)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [multidimRLContComplex_def, ContinuousLinearMap.comp_apply, complexifyContCLM_apply,
    map_add, contComplexRe_contRealToComplex, contComplexIm_contRealToComplex,
    contComplexRe_I_smul_contRealToComplex, contComplexIm_I_smul_contRealToComplex,
    map_zero, smul_zero, add_zero, zero_add]
  rw [← ContinuousLinearMap.comp_apply (multidimRLCont haT α hα),
    ← ContinuousLinearMap.comp_apply (multidimRLCont haT α hα), multidimRLCont_comp haT hα hβ]

/-- Semigroup law for `multidimRLLpComplex`. -/
theorem multidimRLLpComplex_comp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α β : Fin n → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    (multidimRLLpComplex haT hp α hα).comp (multidimRLLpComplex haT hp β hβ) =
      multidimRLLpComplex haT hp (α + β) (fun j ↦ add_nonneg (hα j) (hβ j)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [multidimRLLpComplex_def, ContinuousLinearMap.comp_apply, complexifyLpCLM_apply,
    map_add, lpComplexRe_lpRealToComplex, lpComplexIm_lpRealToComplex,
    lpComplexRe_I_smul_lpRealToComplex, lpComplexIm_I_smul_lpRealToComplex,
    map_zero, smul_zero, add_zero, zero_add]
  rw [← ContinuousLinearMap.comp_apply (multidimRLLp haT hp α hα),
    ← ContinuousLinearMap.comp_apply (multidimRLLp haT hp α hα), multidimRLLp_comp haT hp hα hβ]

/-- `multidimRLContComplex` preserves real-valued functions. -/
theorem multidimRLContComplex_preserves_real {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (g : C(closedBox a T, ℝ)) :
    IsContComplexReal (multidimRLContComplex haT α hα (contRealToComplex (closedBox a T) g)) := by
  rw [isContComplexReal_iff]
  intro x
  simp [multidimRLContComplex_def, complexifyContCLM_apply]

/-- `multidimRLLpComplex` preserves real-valued functions. -/
theorem multidimRLLpComplex_preserves_real {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j)
    (g : Lp ℝ p (volume.restrict (openBox a T))) :
    IsLpComplexReal (multidimRLLpComplex haT hp α hα
      (lpRealToComplex (volume.restrict (openBox a T)) p g)) := by
  rw [multidimRLLpComplex_def, complexifyLpCLM_lpRealToComplex]
  exact isLpComplexReal_lpRealToComplex _ p _

/-- Operator-norm continuity of `multidimRLContComplex haT` on `posOrthant n`. -/
theorem continuousOn_multidimRLContComplex_posOrthant {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j) :
    ContinuousOn (fun α : Fin n → ℝ ↦
      multidimRLContComplex haT (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))
      (posOrthant n) := by
  simpa only [Function.comp_def, multidimRLContComplex_def] using
    (continuous_complexifyContCLM (closedBox a T)).comp_continuousOn
      (continuousOn_multidimRLCont_posOrthant haT)

/-- Operator-norm continuity of `multidimRLLpComplex haT hp` on `posOrthant n`. -/
theorem continuousOn_multidimRLLpComplex_posOrthant {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ContinuousOn (fun α : Fin n → ℝ ↦
      multidimRLLpComplex haT hp (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))
      (posOrthant n) := by
  simpa only [Function.comp_def, multidimRLLpComplex_def] using
    (continuous_complexifyLpCLM (volume.restrict (openBox a T)) p).comp_continuousOn
      (continuousOn_multidimRLLp_posOrthant haT hp)

/-! ### 2. Remark 3.3 Complex Extensions of Bounded-Domain Characterizations -/

private lemma induced_t2Space_of_injective {A B : Type*} {f : A → B} (hf : Function.Injective f)
    {τ : TopologicalSpace B} (hτ : @T2Space B τ) : @T2Space A (TopologicalSpace.induced f τ) := by
  let _ : TopologicalSpace B := τ
  rw [t2Space_iff]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (hf.ne hxy)
  exact ⟨f ⁻¹' U, f ⁻¹' V, ⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, hxU, hyV,
    Set.disjoint_iff.mpr fun _ ⟨hz1, hz2⟩ ↦ Set.disjoint_left.mp hUV hz1 hz2⟩

private lemma induced_le_of_continuous {A B : Type*} {τA : TopologicalSpace A}
    {τB : TopologicalSpace B} {f : A → B} (hf : @Continuous A B τA τB f)
    {τ : TopologicalSpace B} (hτ : τB ≤ τ) : τA ≤ TopologicalSpace.induced f τ :=
  continuous_iff_le_induced.mp ((@continuous_def _ _ τA τ f).mpr fun s hs ↦
    ((@continuous_def _ _ τA τB f).mp hf) s (hτ s hs))

private lemma continuousOn_congr_top {X B : Type*} [TopologicalSpace X] {τB : TopologicalSpace B}
    {f g : X → B} {s : Set X} (hf : @ContinuousOn X B _ τB f s)
    (hfg : ∀ x ∈ s, g x = f x) : @ContinuousOn X B _ τB g s :=
  let _ : TopologicalSpace B := τB
  hf.congr hfg

private lemma continuousOn_induced_of_comp {X A B : Type*} [TopologicalSpace X]
    {τB : TopologicalSpace B} {f : A → B} {g : X → A} {s : Set X}
    (hf : @ContinuousOn X B _ τB (fun x ↦ f (g x)) s) :
    @ContinuousOn X A _ (TopologicalSpace.induced f τB) g s := by
  let _ : TopologicalSpace B := τB
  let _ : TopologicalSpace A := TopologicalSpace.induced f τB
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  exact continuous_induced_rng.mpr hf

private lemma realRestriction_basis_and_add_lp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLpComplex haT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : Lp ℝ p (volume.restrict (openBox a T)),
      IsLpComplexReal (J α (lpRealToComplex (volume.restrict (openBox a T)) p g))) :
    let μ := volume.restrict (openBox a T)
    (∀ i : Fin n, lpRealRestriction μ p (J (stdBasisVec i)) =
      multidimRLLp haT hp (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
    (∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n,
      lpRealRestriction μ p (J (α + β)) =
        (lpRealRestriction μ p (J α)).comp (lpRealRestriction μ p (J β))) := by
  refine ⟨fun i ↦ ?_, fun α hα β hβ ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun g ↦ ?_
    simp [lpRealRestriction_apply, h_basis i, multidimRLLpComplex_def]
  · rw [h_add α hα β hβ, lpRealRestriction_comp_of_preserves_real_lp _ p (h_real β hβ)]

private lemma realRestriction_basis_and_add_cont {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) → (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLContComplex haT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : C(closedBox a T, ℝ),
      IsContComplexReal (J α (contRealToComplex (closedBox a T) g))) :
    (∀ i : Fin n, contRealRestriction (closedBox a T) (J (stdBasisVec i)) =
      multidimRLCont haT (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
    (∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n,
      contRealRestriction (closedBox a T) (J (α + β)) =
        (contRealRestriction (closedBox a T) (J α)).comp
          (contRealRestriction (closedBox a T) (J β))) := by
  refine ⟨fun i ↦ ?_, fun α hα β hβ ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun g ↦ ?_
    ext x
    simp [contRealRestriction_apply, h_basis i, multidimRLContComplex_def]
  · rw [h_add α hα β hβ, contRealRestriction_comp_of_preserves_real_cont _ (h_real β hβ)]

/-- **Complex Remark 3.2 (and Theorem 3.1) on $L^p(\mathrm{openBox}\,a\,T, \mathbb{C})$**
($1 \le p < \infty$, arbitrary compact box): if a $\mathbb{C}$-linear family preserves real-valued
functions and is continuous on $(0, \infty)^n$ into a Hausdorff topology coarser than the
operator-norm topology, then $J^\alpha = I^\alpha$ on $[0, \infty)^n$. -/
theorem remark_3_2_cartwrightMcMullen_several_Lp_box_complex {n : ℕ} (hn : 1 ≤ n)
    {a T : Fin n → ℝ} (haT : ∀ j, a j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLpComplex haT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : Lp ℝ p (volume.restrict (openBox a T)),
      IsLpComplexReal (J α (lpRealToComplex (volume.restrict (openBox a T)) p g)))
    {τ : TopologicalSpace
      (Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T)))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space
      (Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T))) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T)))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLpComplex haT hp α (mem_nonnegOrthant_iff.mp hα) := by
  let μ := volume.restrict (openBox a T)
  let R := fun α ↦ lpRealRestriction μ p (J α)
  obtain ⟨hR_basis, hR_add⟩ := realRestriction_basis_and_add_lp haT hp J h_basis h_add h_real
  let τR := TopologicalSpace.induced (complexifyLpCLM μ p) τ
  have hτR_le : ContinuousLinearMap.topologicalSpace ≤ τR :=
    induced_le_of_continuous (continuous_complexifyLpCLM μ p) hτ_le
  have hτR_t2 : @T2Space (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) τR :=
    induced_t2Space_of_injective (complexifyLpCLM_injective μ p) hτ_t2
  have h_cont' := continuousOn_congr_top h_cont fun α hα ↦
    eq_complexify_of_preserves_real_lp μ p (J α)
      (h_real α (mem_nonnegOrthant_iff.mpr fun j ↦ (mem_posOrthant_iff.mp hα j).le)) |>.symm
  have hR_cont : @ContinuousOn (Fin n → ℝ) (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) _ τR R (posOrthant n) :=
    continuousOn_induced_of_comp h_cont'
  have hR_eq := remark_3_2_cartwrightMcMullen_several_Lp_box hn haT hp R hR_basis hR_add
    hτR_le hτR_t2 hR_cont
  intro α hα
  rw [eq_complexify_of_preserves_real_lp μ p (J α) (h_real α hα)]
  change complexifyLpCLM μ p (R α) = multidimRLLpComplex haT hp α (mem_nonnegOrthant_iff.mp hα)
  rw [hR_eq α hα, multidimRLLpComplex_def]

/-- **Complex Theorem 3.1 on $L^p((0, 1)^n, \mathbb{C})$** ($1 \le p < \infty$, Remark 3.3). -/
theorem theorem_3_1_cartwrightMcMullen_several_Lp_complex {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℂ p (volume.restrict (openBox 0 (onesVec n))) →L[ℂ]
        Lp ℂ p (volume.restrict (openBox 0 (onesVec n)))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) =
        multidimRLLpComplex (onesVec_pos n) hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : Lp ℝ p (volume.restrict (openBox 0 (onesVec n))),
      IsLpComplexReal (J α (lpRealToComplex (volume.restrict (openBox 0 (onesVec n))) p g)))
    {τ : TopologicalSpace
      (Lp ℂ p (volume.restrict (openBox 0 (onesVec n))) →L[ℂ]
        Lp ℂ p (volume.restrict (openBox 0 (onesVec n))))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space
      (Lp ℂ p (volume.restrict (openBox 0 (onesVec n))) →L[ℂ]
        Lp ℂ p (volume.restrict (openBox 0 (onesVec n)))) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (Lp ℂ p (volume.restrict (openBox 0 (onesVec n))) →L[ℂ]
        Lp ℂ p (volume.restrict (openBox 0 (onesVec n))))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLpComplex (onesVec_pos n) hp α (mem_nonnegOrthant_iff.mp hα) :=
  remark_3_2_cartwrightMcMullen_several_Lp_box_complex hn (onesVec_pos n) hp J h_basis h_add h_real
    hτ_le hτ_t2 h_cont

/-- **Complex Remark 3.2 (and Theorem 3.1) on $C([a, T], \mathbb{C})$** (arbitrary compact box). -/
theorem remark_3_2_cartwrightMcMullen_several_cont_box_complex {n : ℕ} (hn : 1 ≤ n)
    {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) → (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLContComplex haT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : C(closedBox a T, ℝ),
      IsContComplexReal (J α (contRealToComplex (closedBox a T) g)))
    {τ : TopologicalSpace (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ)) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ) (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLContComplex haT α (mem_nonnegOrthant_iff.mp hα) := by
  let R := fun α ↦ contRealRestriction (closedBox a T) (J α)
  obtain ⟨hR_basis, hR_add⟩ := realRestriction_basis_and_add_cont haT J h_basis h_add h_real
  let τR := TopologicalSpace.induced (complexifyContCLM (closedBox a T)) τ
  have hτR_le : ContinuousLinearMap.topologicalSpace ≤ τR :=
    induced_le_of_continuous (continuous_complexifyContCLM (closedBox a T)) hτ_le
  have hτR_t2 : @T2Space (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ)) τR :=
    induced_t2Space_of_injective (complexifyContCLM_injective (closedBox a T)) hτ_t2
  have h_cont' := continuousOn_congr_top h_cont fun α hα ↦
    eq_complexify_of_preserves_real_cont (closedBox a T) (J α)
      (h_real α (mem_nonnegOrthant_iff.mpr fun j ↦ (mem_posOrthant_iff.mp hα j).le)) |>.symm
  have hR_cont : @ContinuousOn (Fin n → ℝ) (C(closedBox a T, ℝ) →L[ℝ] C(closedBox a T, ℝ))
      _ τR R (posOrthant n) := continuousOn_induced_of_comp h_cont'
  have hR_eq := remark_3_2_cartwrightMcMullen_several_cont_box hn haT R hR_basis hR_add
    hτR_le hτR_t2 hR_cont
  intro α hα
  rw [eq_complexify_of_preserves_real_cont (closedBox a T) (J α) (h_real α hα)]
  change complexifyContCLM (closedBox a T) (R α) =
    multidimRLContComplex haT α (mem_nonnegOrthant_iff.mp hα)
  rw [hR_eq α hα, multidimRLContComplex_def]

/-- **Complex Theorem 3.1 on $C([0, 1]^n, \mathbb{C})$** (Remark 3.3). -/
theorem theorem_3_1_cartwrightMcMullen_several_cont_complex {n : ℕ} (hn : 1 ≤ n)
    (J : (Fin n → ℝ) → (C(closedBox 0 (onesVec n), ℂ) →L[ℂ] C(closedBox 0 (onesVec n), ℂ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) =
        multidimRLContComplex (onesVec_pos n) (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : C(closedBox 0 (onesVec n), ℝ),
      IsContComplexReal (J α (contRealToComplex (closedBox 0 (onesVec n)) g)))
    {τ : TopologicalSpace (C(closedBox 0 (onesVec n), ℂ) →L[ℂ] C(closedBox 0 (onesVec n), ℂ))}
    (hτ_le : ContinuousLinearMap.topologicalSpace ≤ τ)
    (hτ_t2 : @T2Space (C(closedBox 0 (onesVec n), ℂ) →L[ℂ] C(closedBox 0 (onesVec n), ℂ)) τ)
    (h_cont : @ContinuousOn (Fin n → ℝ)
      (C(closedBox 0 (onesVec n), ℂ) →L[ℂ] C(closedBox 0 (onesVec n), ℂ))
      _ τ J (posOrthant n)) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLContComplex (onesVec_pos n) α (mem_nonnegOrthant_iff.mp hα) :=
  remark_3_2_cartwrightMcMullen_several_cont_box_complex hn (onesVec_pos n) J h_basis h_add h_real
    hτ_le hτ_t2 h_cont

/-- **Complex general-$p$ single-point continuity characterization on $L^p(\mathrm{openBox}\,a\,T,
\mathbb{C})$** ($1 \le p < \infty$, Remark 3.3). -/
theorem boundedBox_singlePointCont_Lp_complex {n : ℕ} (hn : 1 ≤ n) {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : (Fin n → ℝ) →
      (Lp ℂ p (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLLpComplex haT hp (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : Lp ℝ p (volume.restrict (openBox a T)),
      IsLpComplexReal (J α (lpRealToComplex (volume.restrict (openBox a T)) p g)))
    (h_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLpComplex haT p 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLpComplex haT hp α (mem_nonnegOrthant_iff.mp hα) := by
  let μ := volume.restrict (openBox a T)
  let R := fun α ↦ lpRealRestriction μ p (J α)
  obtain ⟨hR_basis, hR_add⟩ := realRestriction_basis_and_add_lp haT hp J h_basis h_add h_real
  obtain ⟨α₀, hα₀, hcont_α₀⟩ := h_cont
  have hR_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ ↦ R γ (contToLp haT p 1)) α₀ := by
    refine ⟨α₀, hα₀, ?_⟩
    have hcont_re : ContinuousAt (fun γ ↦ lpComplexRe μ p (J γ (contToLpComplex haT p 1))) α₀ :=
      (lpComplexRe μ p).continuous.continuousAt.comp hcont_α₀
    refine hcont_re.congr ?_
    filter_upwards [(isOpen_posOrthant n).mem_nhds hα₀] with γ _
    rw [contToLpComplex_one, ← lpRealRestriction_apply]
  have hR_eq := boundedBox_singlePointCont_Lp hn haT hp R hR_basis hR_add hR_cont
  intro α hα
  rw [eq_complexify_of_preserves_real_lp μ p (J α) (h_real α hα)]
  change complexifyLpCLM μ p (R α) = multidimRLLpComplex haT hp α (mem_nonnegOrthant_iff.mp hα)
  rw [hR_eq α hα, multidimRLLpComplex_def]

/-- **Complex single-point continuity characterization on $C([a, T], \mathbb{C})$**
(Remark 3.3). -/
theorem boundedBox_singlePointCont_cont_complex {n : ℕ} (hn : 1 ≤ n) {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) → (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ)))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) = multidimRLContComplex haT (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : C(closedBox a T, ℝ),
      IsContComplexReal (J α (contRealToComplex (closedBox a T) g)))
    (h_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ : Fin n → ℝ ↦ J γ 1) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLContComplex haT α (mem_nonnegOrthant_iff.mp hα) := by
  let R := fun α ↦ contRealRestriction (closedBox a T) (J α)
  obtain ⟨hR_basis, hR_add⟩ := realRestriction_basis_and_add_cont haT J h_basis h_add h_real
  obtain ⟨α₀, hα₀, hcont_α₀⟩ := h_cont
  have hR_cont : ∃ α₀ ∈ posOrthant n, ContinuousAt (fun γ ↦ R γ 1) α₀ := by
    refine ⟨α₀, hα₀, ?_⟩
    have hcont_re : ContinuousAt (fun γ ↦ contComplexRe (closedBox a T) (J γ 1)) α₀ :=
      (contComplexRe (closedBox a T)).continuous.continuousAt.comp hcont_α₀
    refine hcont_re.congr ?_
    filter_upwards [(isOpen_posOrthant n).mem_nhds hα₀] with γ _
    simp [R, contRealRestriction_apply]
  have hR_eq := boundedBox_singlePointCont_cont hn haT R hR_basis hR_add hR_cont
  intro α hα
  rw [eq_complexify_of_preserves_real_cont (closedBox a T) (J α) (h_real α hα)]
  change complexifyContCLM (closedBox a T) (R α) =
    multidimRLContComplex haT α (mem_nonnegOrthant_iff.mp hα)
  rw [hR_eq α hα, multidimRLContComplex_def]

/-- **Complex Corollary 5.5 (`\label{th_CM22}`, Remark 3.3)**: characterization on
$L^1(\mathrm{openBox}\,0\,T, \mathbb{C})$ from single-point continuity at
$\alpha_0 \in (0,\infty)^n$. -/
theorem corollary_5_5_L1_zero_box_complex {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, 0 < T j)
    (J : (Fin n → ℝ) →
      (Lp ℂ 1 (volume.restrict (openBox 0 T)) →L[ℂ] Lp ℂ 1 (volume.restrict (openBox 0 T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) =
        multidimRLLpComplex hT ENNReal.one_ne_top (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : Lp ℝ 1 (volume.restrict (openBox 0 T)),
      IsLpComplexReal (J α (lpRealToComplex (volume.restrict (openBox 0 T)) 1 g)))
    (h_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLpComplex hT 1 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLpComplex hT ENNReal.one_ne_top α (mem_nonnegOrthant_iff.mp hα) :=
  boundedBox_singlePointCont_Lp_complex hn hT ENNReal.one_ne_top J h_basis h_add h_real h_cont

/-- **Complex Corollary 5.6 (`\label{th_CM2244}`, Remark 3.3)**: characterization on
$L^1(\mathrm{openBox}\,a\,T, \mathbb{C})$ for an arbitrary box $[a, T]$. -/
theorem corollary_5_6_L1_box_complex {n : ℕ} (hn : 1 ≤ n) {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j)
    (J : (Fin n → ℝ) →
      (Lp ℂ 1 (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ 1 (volume.restrict (openBox a T))))
    (h_basis : ∀ i : Fin n,
      J (stdBasisVec i) =
        multidimRLLpComplex haT ENNReal.one_ne_top (stdBasisVec i) (stdBasisVec_nonneg i))
    (h_add : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (h_real : ∀ α ∈ nonnegOrthant n, ∀ g : Lp ℝ 1 (volume.restrict (openBox a T)),
      IsLpComplexReal (J α (lpRealToComplex (volume.restrict (openBox a T)) 1 g)))
    (h_cont : ∃ α₀ ∈ posOrthant n,
      ContinuousAt (fun γ : Fin n → ℝ ↦ J γ (contToLpComplex haT 1 1)) α₀) :
    ∀ (α : Fin n → ℝ) (hα : α ∈ nonnegOrthant n),
      J α = multidimRLLpComplex haT ENNReal.one_ne_top α (mem_nonnegOrthant_iff.mp hα) :=
  boundedBox_singlePointCont_Lp_complex hn haT ENNReal.one_ne_top J h_basis h_add h_real h_cont

/-- **Complex Corollary 4.7 (`\label{th_CM}`, Remark 3.3)**: 1D characterization on
$L^1((0, T), \mathbb{C})$. -/
theorem corollary_4_7_L1_zero_Ioo_complex {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℂ 1 (volume.restrict (Ioo 0 T)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = complexRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_real : ∀ α : ℝ, 0 < α → ∀ g : Lp ℝ 1 (volume.restrict (Ioo 0 T)),
      IsL1ComplexReal (J α (l1RealToComplex (volume.restrict (Ioo 0 T)) g)))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ComplexConstOne 0 T)) α₀) :
    ∀ α : ℝ, 0 < α → J α = complexRLOp1D 0 T hT α := by
  let μ := volume.restrict (Ioo 0 T)
  let R := fun α ↦ l1RealRestriction μ (J α)
  have hR_one : R 1 = unitalRLOp1D 0 T hT 1 := by
    rw [show R 1 = l1RealRestriction μ (complexRLOp1D 0 T hT 1) by simp [R, h_one]]
    exact l1RealRestriction_complexRLOp1D 0 T hT 1
  have hR_add : ∀ α > 0, ∀ β > 0, R (α + β) = (R α).comp (R β) := by
    intro α hα β hβ
    refine ContinuousLinearMap.ext fun g ↦ ?_
    have hreal_β : IsLpComplexReal (J β (lpRealToComplex μ 1 g)) := by
      simpa [isLpComplexReal_iff, isL1ComplexReal_iff, lpRealToComplex_def, l1RealToComplex_def]
        using h_real β hβ g
    have hJβ : J β (l1RealToComplex μ g) =
        l1RealToComplex μ (l1ComplexRe μ (J β (l1RealToComplex μ g))) := by
      simpa [lpRealToComplex_def, l1RealToComplex_def, lpComplexRe_def, l1ComplexRe_def]
        using eq_lpRealToComplex_re_of_isLpComplexReal μ 1 hreal_β
    dsimp only [R]
    rw [l1RealRestriction_apply, ContinuousLinearMap.comp_apply, l1RealRestriction_apply,
      l1RealRestriction_apply, ← hJβ, h_add α hα β hβ]; rfl
  obtain ⟨α₀, hα₀, hcont_α₀⟩ := h_cont
  have hR_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ R γ (l1ConstOne 0 T)) α₀ := by
    refine ⟨α₀, hα₀, ?_⟩
    have hcont_re : ContinuousAt (fun γ ↦ l1ComplexRe μ (J γ (l1ComplexConstOne 0 T))) α₀ :=
      (l1ComplexRe μ).continuous.continuousAt.comp hcont_α₀
    refine hcont_re.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hα₀] with γ _
    rw [← l1RealToComplex_l1ConstOne, ← l1RealRestriction_apply]
  have hR_eq := corollary_4_7_L1_zero_Ioo hT R hR_one hR_add hR_cont
  intro α hα
  have hreal_α : ∀ g : Lp ℝ 1 μ, IsLpComplexReal (J α (lpRealToComplex μ 1 g)) := fun g ↦ by
    simpa [isLpComplexReal_iff, isL1ComplexReal_iff, lpRealToComplex_def, l1RealToComplex_def]
      using h_real α hα g
  have heq : J α = complexifyLpCLM μ 1 (R α) := by
    simpa [R, lpRealRestriction_def_eq] using eq_complexify_of_preserves_real_lp μ 1 (J α) hreal_α
  rw [heq, hR_eq α hα, complexifyLpCLM_unitalRLOp1D hT α]
where
  lpRealRestriction_def_eq (μ : Measure ℝ) (K : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) :
      lpRealRestriction μ 1 K = l1RealRestriction μ K := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [lpRealRestriction_apply, l1RealRestriction_apply, lpComplexRe_def, l1ComplexRe_def,
      lpRealToComplex_def, l1RealToComplex_def]

/-- **Complex Corollary 4.10 (`\label{th_CM22111}`, Remark 3.3)**: 1D characterization on
$L^1((a, T), \mathbb{C})$ for an arbitrary bounded interval $(a, T)$. -/
theorem corollary_4_10_L1_Ioo_complex {a T : ℝ} (haT : a < T)
    (J : ℝ → (Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo a T))))
    (h_one : J 1 = complexRLOp1D a T haT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_real : ∀ α : ℝ, 0 < α → ∀ g : Lp ℝ 1 (volume.restrict (Ioo a T)),
      IsL1ComplexReal (J α (l1RealToComplex (volume.restrict (Ioo a T)) g)))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ComplexConstOne a T)) α₀) :
    ∀ α : ℝ, 0 < α → J α = complexRLOp1D a T haT α := by
  let μ := volume.restrict (Ioo a T)
  let R := fun α ↦ l1RealRestriction μ (J α)
  have hR_one : R 1 = unitalRLOp1D a T haT 1 := by
    rw [show R 1 = l1RealRestriction μ (complexRLOp1D a T haT 1) by simp [R, h_one]]
    exact l1RealRestriction_complexRLOp1D a T haT 1
  have hR_add : ∀ α > 0, ∀ β > 0, R (α + β) = (R α).comp (R β) := by
    intro α hα β hβ
    refine ContinuousLinearMap.ext fun g ↦ ?_
    have hreal_β : IsLpComplexReal (J β (lpRealToComplex μ 1 g)) := by
      simpa [isLpComplexReal_iff, isL1ComplexReal_iff, lpRealToComplex_def, l1RealToComplex_def]
        using h_real β hβ g
    have hJβ : J β (l1RealToComplex μ g) =
        l1RealToComplex μ (l1ComplexRe μ (J β (l1RealToComplex μ g))) := by
      simpa [lpRealToComplex_def, l1RealToComplex_def, lpComplexRe_def, l1ComplexRe_def]
        using eq_lpRealToComplex_re_of_isLpComplexReal μ 1 hreal_β
    dsimp only [R]
    rw [l1RealRestriction_apply, ContinuousLinearMap.comp_apply, l1RealRestriction_apply,
      l1RealRestriction_apply, ← hJβ, h_add α hα β hβ]; rfl
  obtain ⟨α₀, hα₀, hcont_α₀⟩ := h_cont
  have hR_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ R γ (l1ConstOne a T)) α₀ := by
    refine ⟨α₀, hα₀, ?_⟩
    have hcont_re : ContinuousAt (fun γ ↦ l1ComplexRe μ (J γ (l1ComplexConstOne a T))) α₀ :=
      (l1ComplexRe μ).continuous.continuousAt.comp hcont_α₀
    refine hcont_re.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hα₀] with γ _
    rw [← l1RealToComplex_l1ConstOne, ← l1RealRestriction_apply]
  have hR_eq := corollary_4_10_L1_Ioo haT R hR_one hR_add hR_cont
  intro α hα
  have hreal_α : ∀ g : Lp ℝ 1 μ, IsLpComplexReal (J α (lpRealToComplex μ 1 g)) := fun g ↦ by
    simpa [isLpComplexReal_iff, isL1ComplexReal_iff, lpRealToComplex_def, l1RealToComplex_def]
      using h_real α hα g
  have hR_eq' : lpRealRestriction μ 1 (J α) = unitalRLOp1D a T haT α := by
    rw [← hR_eq α hα]
    refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [lpRealRestriction_apply, l1RealRestriction_apply, lpComplexRe_def, l1ComplexRe_def,
      lpRealToComplex_def, l1RealToComplex_def]
  rw [eq_complexify_of_preserves_real_lp μ 1 (J α) hreal_α, hR_eq',
    complexifyLpCLM_unitalRLOp1D haT α]

/-! ### 3. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness showing that the canonical complex operators `multidimRLLpComplex`,
`multidimRLContComplex`, and `complexRLOp1D` satisfy all hypotheses of the Remark 3.3 complex
bounded-domain characterizations simultaneously on non-degenerate domains ($n = 2$, $p = 2$,
box $[1, 3] \times [2, 5]$, and interval $(1, 3)$). -/
theorem complexBoundedDomain_hypotheses_jointly_satisfied :
    let a : Fin 2 → ℝ := ![1, 2]
    let T : Fin 2 → ℝ := ![3, 5]
    ∃ (haT : ∀ j, a j < T j)
      (J_lp : (Fin 2 → ℝ) →
        (Lp ℂ 2 (volume.restrict (openBox a T)) →L[ℂ]
          Lp ℂ 2 (volume.restrict (openBox a T))))
      (J_cont : (Fin 2 → ℝ) → (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ)))
      (J_1d : ℝ →
        (Lp ℂ 1 (volume.restrict (Ioo 1 3)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo 1 3)))),
      (∀ i : Fin 2,
        J_lp (stdBasisVec i) =
          multidimRLLpComplex haT (by norm_num) (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
      (∀ α ∈ nonnegOrthant 2, ∀ β ∈ nonnegOrthant 2, J_lp (α + β) = (J_lp α).comp (J_lp β)) ∧
      (∀ α ∈ nonnegOrthant 2, ∀ g : Lp ℝ 2 (volume.restrict (openBox a T)),
        IsLpComplexReal (J_lp α (lpRealToComplex (volume.restrict (openBox a T)) 2 g))) ∧
      ContinuousOn J_lp (posOrthant 2) ∧
      (∀ i : Fin 2,
        J_cont (stdBasisVec i) =
          multidimRLContComplex haT (stdBasisVec i) (stdBasisVec_nonneg i)) ∧
      (∀ α ∈ nonnegOrthant 2, ∀ β ∈ nonnegOrthant 2, J_cont (α + β) = (J_cont α).comp (J_cont β)) ∧
      (∀ α ∈ nonnegOrthant 2, ∀ g : C(closedBox a T, ℝ),
        IsContComplexReal (J_cont α (contRealToComplex (closedBox a T) g))) ∧
      ContinuousOn J_cont (posOrthant 2) ∧
      J_1d 1 = complexRLOp1D 1 3 (by norm_num) 1 ∧
      (∀ α > 0, ∀ β > 0, J_1d (α + β) = (J_1d α).comp (J_1d β)) ∧
      (∀ α > 0, ∀ g : Lp ℝ 1 (volume.restrict (Ioo 1 3)),
        IsL1ComplexReal (J_1d α (l1RealToComplex (volume.restrict (Ioo 1 3)) g))) ∧
      (∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ ↦ J_1d γ (l1ComplexConstOne 1 3)) α₀) := by
  let a : Fin 2 → ℝ := ![1, 2]
  let T : Fin 2 → ℝ := ![3, 5]
  have haT : ∀ j : Fin 2, a j < T j := by intro j; fin_cases j <;> norm_num [a, T]
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h13 : (1 : ℝ) < 3 := by norm_num
  let J_lp : (Fin 2 → ℝ) →
      (Lp ℂ 2 (volume.restrict (openBox a T)) →L[ℂ] Lp ℂ 2 (volume.restrict (openBox a T))) :=
    fun α ↦ multidimRLLpComplex haT hp (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
  let J_cont : (Fin 2 → ℝ) → (C(closedBox a T, ℂ) →L[ℂ] C(closedBox a T, ℂ)) :=
    fun α ↦ multidimRLContComplex haT (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
  let J_1d := complexRLOp1D 1 3 h13
  refine ⟨haT, J_lp, J_cont, J_1d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro i
    exact multidimRLLpComplex_congr_order haT hp _ _
      (funext fun j ↦ max_eq_left (stdBasisVec_nonneg i j))
  · intro α hα β hβ
    have hα_eq : (fun j ↦ max (α j) 0) = α := funext fun j ↦ max_eq_left (hα j)
    have hβ_eq : (fun j ↦ max (β j) 0) = β := funext fun j ↦ max_eq_left (hβ j)
    have hαβ_eq : (fun j ↦ max ((α + β) j) 0) = α + β :=
      funext fun j ↦ max_eq_left (add_nonneg (hα j) (hβ j))
    dsimp only [J_lp]
    rw [multidimRLLpComplex_congr_order haT hp _ _ hα_eq,
      multidimRLLpComplex_congr_order haT hp _ _ hβ_eq,
      multidimRLLpComplex_congr_order haT hp _ _ hαβ_eq]
    exact (multidimRLLpComplex_comp haT hp (fun j ↦ hα j) (fun j ↦ hβ j)).symm
  · intro α _ g
    exact multidimRLLpComplex_preserves_real haT hp _ g
  · exact continuousOn_multidimRLLpComplex_posOrthant haT hp
  · intro i
    exact multidimRLContComplex_congr_order haT _ _
      (funext fun j ↦ max_eq_left (stdBasisVec_nonneg i j))
  · intro α hα β hβ
    have hα_eq : (fun j ↦ max (α j) 0) = α := funext fun j ↦ max_eq_left (hα j)
    have hβ_eq : (fun j ↦ max (β j) 0) = β := funext fun j ↦ max_eq_left (hβ j)
    have hαβ_eq : (fun j ↦ max ((α + β) j) 0) = α + β :=
      funext fun j ↦ max_eq_left (add_nonneg (hα j) (hβ j))
    dsimp only [J_cont]
    rw [multidimRLContComplex_congr_order haT _ _ hα_eq,
      multidimRLContComplex_congr_order haT _ _ hβ_eq,
      multidimRLContComplex_congr_order haT _ _ hαβ_eq]
    exact (multidimRLContComplex_comp haT (fun j ↦ hα j) (fun j ↦ hβ j)).symm
  · intro α _ g
    exact multidimRLContComplex_preserves_real haT _ g
  · exact continuousOn_multidimRLContComplex_posOrthant haT
  · intro α hα β hβ
    exact complexRLOp1D_add h13 hα.le hβ.le
  · intro α _ g
    rw [show J_1d α (l1RealToComplex (volume.restrict (Ioo 1 3)) g) =
        l1RealToComplex (volume.restrict (Ioo 1 3)) (unitalRLOp1D 1 3 h13 α g) from
      complexRLOp1D_l1RealToComplex 1 3 h13 α g]
    simpa [isL1ComplexReal_iff, isLpComplexReal_iff, l1RealToComplex_def, lpRealToComplex_def]
      using isLpComplexReal_lpRealToComplex (volume.restrict (Ioo 1 3)) 1 (unitalRLOp1D 1 3 h13 α g)
  · refine ⟨1, zero_lt_one, ?_⟩
    exact ((continuousOn_complexRLOp1D 1 3 h13).continuousAt
      (isOpen_Ioi.mem_nhds zero_lt_one)).clm_apply continuousAt_const

end

end Papers.arxiv_2604_00714
