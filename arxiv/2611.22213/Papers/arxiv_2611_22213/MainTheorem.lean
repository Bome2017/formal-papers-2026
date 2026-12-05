module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2611_22213.Basic
public import Papers.arxiv_2611_22213.ContinuousLog
public import Papers.arxiv_2611_22213.Preparation

/-!
# Main Theorem: Five-Factor Unitriangular Decomposition on $\mathbb{R}^2$

Lean 4 formalization of Sections 10 and 11, the abstract and introductory $\mathbb{R}^2$
consequences, and compiling counterexamples for the verified source discrepancies of Jürgen
Leiterer,
*On continuous unitriangular matrices on $\mathbb{R}^2$*
(`Sept2026.tex`, `arXiv:2611.22213v1`, lines 89–151 and 1380–1439).

## Main declarations

* `Complex.exists_continuous_add_mul_ne_zero_complex`: solution of `g * (a + f * b) + b ≠ 0` on
  `ℂ` for continuous `a, b : C(ℂ, ℂ)` with no common zeros (Section 10, repaired).
* `Matrix.SpecialLinearGroup.sl2_factor_five_complex_lower`,
  `Matrix.SpecialLinearGroup.sl2_factor_five_complex_upper`: 5-factor alternating unitriangular
  decompositions `L U L U L` and `U L U L U` for continuous maps `ℂ → SL(2, ℂ)`.
* `Matrix.SpecialLinearGroup.sl2_factor_five_r2_upper`,
  `Matrix.SpecialLinearGroup.sl2_factor_five_r2_lower`: 5-factor alternating unitriangular
  decompositions for continuous maps `EuclideanSpace ℝ (Fin 2) → SL(2, ℂ)`.
* `Matrix.SpecialLinearGroup.vMin_complex_eq_five`,
  `Matrix.SpecialLinearGroup.vMin_r2_eq_five`: $V_{\min}(\mathbb{C}) = V_{\min}(\mathbb{R}^2) = 5$.
* `Complex.exists_continuous_add_mul_ne_zero_complex_counterexample`,
  `Matrix.SpecialLinearGroup.sl2_left_mul_step_counterexample`,
  `Complex.lem_17_8_26_case_split_counterexample`: compiling counterexamples for the verified
  source discrepancies.

## Source correspondence

Source file: `Sept2026.tex` (`arXiv:2611.22213v1`):

* Theorem `\label{7.10.2611--}` (Section `\ref{7.10.2611-}`, lines 1380–1415, repaired):
  `Complex.exists_continuous_add_mul_ne_zero_complex`.
* Theorem `\label{9.10.2618}` (Section 1, lines 106–113; proved in Section `\ref{12.10.2616}`,
  lines 1417–1439): `Matrix.SpecialLinearGroup.sl2_factor_five_complex_lower`.
* Abstract & Section 1 (lines 89–97, 114):
  `Matrix.SpecialLinearGroup.sl2_factor_five_complex_upper`,
  `Matrix.SpecialLinearGroup.sl2_factor_five_r2_upper`,
  `Matrix.SpecialLinearGroup.sl2_factor_five_r2_lower`.
* Section 1 (lines 148–150): `Matrix.SpecialLinearGroup.vMin_complex_eq_five`,
  `Matrix.SpecialLinearGroup.vMin_r2_eq_five`.

## Formalization Notes

* **Section 10, Theorem `\label{7.10.2611--}`, equation `\eqref{8.10.26**}` (line 1382)**:
  The hypothesis is printed as $\{a = 0\} \cap \{b = 0\} \ne \emptyset$ instead of
  $\{a = 0\} \cap \{b = 0\} = \emptyset$. When $a$ and $b$ share a zero $z_0$, any
  $g(a + fb) + b$ vanishes at $z_0$. Witnessed by
  `Complex.exists_continuous_add_mul_ne_zero_complex_counterexample` (`a = 0`, `b = 0`).
  In the proof of Theorem `\label{7.10.2611--}` (line 1390, `\eqref{14.11.26+}`), the text also
  prints $a + fg \ne 0$ for $a + fb \ne 0$.
* **Section 6, Proof of Theorem `\label{11.10.2613'}` (ii) (lines 583–589)**:
  The proof multiplies on the left by $L(-g_4)$ to obtain
  $L(-g_4) A = U(g_1) L(g_2) U(g_3)$, which implies $A = L(g_4) U(g_1) L(g_2) U(g_3)$ rather
  than `\eqref{30.11.13a'26}` ($A = U(g_1) L(g_2) U(g_3) L(g_4)$). Witnessed by
  `Matrix.SpecialLinearGroup.sl2_left_mul_step_counterexample`. (Theorem `\label{11.10.2613'}` (ii)
  itself holds as formalized in `Papers/arxiv_2611_22213/RealLine.lean`.)
* **Section 9, Proof of Lemma `\label{17.8.26-}` (lines 1022–1045)**:
  The proof splits on $|b(0)| \ge \frac{3}{4}\varepsilon(0)$ versus
  $|b(0)| \le \frac{3}{4}\varepsilon(t_1)$, leaving the interval
  $(\frac{3}{4}\varepsilon(t_1), \frac{3}{4}\varepsilon(0))$ uncovered when
  $\varepsilon(t_1) < \varepsilon(0)$. Witnessed by
  `Complex.lem_17_8_26_case_split_counterexample`. (Lemma `\label{17.8.26-}` itself holds using
  the threshold $\frac{5}{8}\varepsilon(t_1)$, as formalized in
  `Papers/arxiv_2611_22213/Preparation.lean`.)
-/

public section

open Set Topology

namespace Complex

section Section10

/-- Theorem `\label{7.10.2611--}` (repaired): for continuous functions `a, b : C(ℂ, ℂ)` with no
common zeros (`{z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅`), there exist continuous functions
`g, f : C(ℂ, ℂ)` such that `g z * (a z + f z * b z) + b z ≠ 0` for all `z : ℂ`. -/
theorem exists_continuous_add_mul_ne_zero_complex (a b : C(ℂ, ℂ))
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    ∃ g f : C(ℂ, ℂ), ∀ z : ℂ, g z * (a z + f z * b z) + b z ≠ 0 := by
  obtain ⟨fFun, hf⟩ := exists_isPreparationOnComplex a.continuous b.continuous hab
  obtain ⟨hf_cont, hbranch⟩ := (isPreparationOnComplex_def a b fFun).mp hf
  let f : C(ℂ, ℂ) := ⟨fFun, hf_cont⟩
  rcases hbranch with hne | ⟨ι, X, hX, hdisj, hb_ne, hcov⟩
  · let g : C(ℂ, ℂ) :=
      ⟨fun z ↦ (1 - b z) / (a z + f z * b z),
        (continuous_const.sub b.continuous).div
          (a.continuous.add (f.continuous.mul b.continuous)) hne⟩
    refine ⟨g, f, fun z ↦ ?_⟩
    have hval : g z * (a z + f z * b z) + b z = 1 := by
      change ((1 - b z) / (a z + fFun z * b z)) * (a z + fFun z * b z) + b z = 1
      rw [div_mul_cancel₀ _ (hne z), sub_add_cancel]
    rw [hval]
    exact one_ne_zero
  · let U : Set ℂ := ⋃ μ, X μ
    have hU_open : IsOpen U := isOpen_iUnion fun μ ↦ (hX μ).2.1
    have hcomp : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x) := by
      intro x hx
      obtain ⟨μ, hxμ⟩ := Set.mem_iUnion.mp hx
      have hsc : SimplyConnectedSpace (X μ) := (hX μ).2.2
      have hconn : IsConnected (X μ) := by
        rw [isConnected_iff_connectedSpace]
        exact PathConnectedSpace.connectedSpace
      have hsub1 : X μ ⊆ connectedComponentIn U x :=
        hconn.isPreconnected.subset_connectedComponentIn hxμ (Set.subset_iUnion X μ)
      let V : Set ℂ := ⋃ ν : {ν : ι // ν ≠ μ}, X ν.1
      have hV_open : IsOpen V := isOpen_iUnion fun ν ↦ (hX ν.1).2.1
      have hUV : U ⊆ X μ ∪ V := by
        intro y hy
        obtain ⟨ν, hyν⟩ := Set.mem_iUnion.mp hy
        by_cases hν : ν = μ
        · exact Or.inl (hν ▸ hyν)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨ν, hν⟩, hyν⟩)
      have hdisjUV : Disjoint (X μ) V := by
        rw [Set.disjoint_iUnion_right]
        intro ⟨ν, hν⟩
        exact hdisj hν.symm
      have hsub2 : connectedComponentIn U x ⊆ X μ :=
        (isPreconnected_connectedComponentIn.subset_left_of_subset_union
          (hX μ).2.1 hV_open hdisjUV (connectedComponentIn_subset U x |>.trans hUV)
          ⟨x, mem_connectedComponentIn hx, hxμ⟩)
      have hcomp_eq : connectedComponentIn U x = X μ := le_antisymm hsub2 hsub1
      rw [hcomp_eq]
      exact (hX μ).2.2
    have hbU_ne : ∀ x ∈ U, b x ≠ 0 := by
      intro x hx
      obtain ⟨μ, hxμ⟩ := Set.mem_iUnion.mp hx
      exact hb_ne μ x hxμ
    obtain ⟨uFun, hu_cont, hu_exp⟩ :=
      exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components
        hU_open hcomp b.continuous.continuousOn hbU_ne
    let Γ : Set ℂ := {z : ℂ | a z + f z * b z = 0}
    have hΓ_closed : IsClosed Γ :=
      isClosed_eq (a.continuous.add (f.continuous.mul b.continuous)) continuous_const
    have hΓ_sub : Γ ⊆ U := hcov
    let uΓ : C(Γ, ℂ) :=
      ⟨Γ.domRestrict uFun, continuousOn_iff_continuous_domRestrict.mp (hu_cont.mono hΓ_sub)⟩
    have huΓ : ∀ z : Γ, b z = exp (uΓ z) := fun ⟨z, hz⟩ ↦ (hu_exp z (hΓ_sub hz)).symm
    obtain ⟨h, g, -, -, hbg⟩ := exists_continuous_add_mul_eq_exp_of_isClosed
      (a + f * b) b hΓ_closed Set.Subset.rfl uΓ huΓ
    refine ⟨g, f, fun z ↦ ?_⟩
    have hsum : g z * (a z + f z * b z) + b z = exp (h z) := by
      simpa [add_comm] using hbg z
    rw [hsum]
    exact exp_ne_zero (h z)

end Section10

end Complex

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups

section MainTheorems

private lemma continuous_sl2Entry {M : Type*} [TopologicalSpace M]
    (A : C(M, SL(2, ℂ))) (i j : Fin 2) :
    Continuous fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  (_root_.continuous_apply j).comp
    ((_root_.continuous_apply i).comp (continuous_induced_dom.comp A.continuous))

private lemma sl2_det_fin_two {M : Type*} [TopologicalSpace M] (A : C(M, SL(2, ℂ))) (z : M) :
    (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact (A z).det_coe

/-- Theorem `\label{9.10.2618}`: every continuous map `A : C(ℂ, SL(2, ℂ))` admits a 5-factor
alternating unitriangular decomposition
`A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ * sl2LowerMap f₅`. -/
theorem sl2_factor_five_complex_lower (A : C(ℂ, SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ f₅ : C(ℂ, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ * sl2LowerMap f₅ := by
  let a : C(ℂ, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0, continuous_sl2Entry A 0 0⟩
  let b : C(ℂ, ℂ) := ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1, continuous_sl2Entry A 0 1⟩
  have hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hb
    have hdet := sl2_det_fin_two A z
    change a z * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      b z * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 at hdet
    rw [ha, hb] at hdet
    norm_num at hdet
  obtain ⟨g, f, hgf⟩ := Complex.exists_continuous_add_mul_ne_zero_complex a b hab
  let f₅ : C(ℂ, ℂ) := -f
  let f₄ : C(ℂ, ℂ) := -g
  let B : C(ℂ, SL(2, ℂ)) := A * sl2LowerMap (-f₅) * sl2UpperMap (-f₄)
  have hB : ∀ z : ℂ, (B z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
    intro z
    have hentry : (B z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = g z * (a z + f z * b z) + b z := by
      simp only [B, ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, sl2LowerMap_apply, sl2UpperMap_apply, sl2Lower_apply_zero_zero,
        sl2Lower_apply_zero_one, sl2Lower_apply_one_zero, sl2Lower_apply_one_one,
        sl2Upper_apply_zero_one, sl2Upper_apply_one_one, f₅, f₄, neg_neg, a, b,
        ContinuousMap.coe_mk]
      ring
    rw [hentry]
    exact hgf z
  obtain ⟨f₁, f₂, f₃, hf⟩ := sl2_factor_three_lower_of_b_ne_zero B hB
  refine ⟨f₁, f₂, f₃, f₄, f₅, ?_⟩
  have hmul := congrArg (· * sl2UpperMap f₄ * sl2LowerMap f₅) hf
  simpa [B, mul_assoc, ← sl2UpperMap_add, ← sl2LowerMap_add] using hmul

/-- Transpose variant of Theorem `\label{9.10.2618}` (Introduction, line 114): every continuous map
`A : C(ℂ, SL(2, ℂ))` admits a 5-factor alternating unitriangular decomposition
`A = sl2UpperMap f₁ * sl2LowerMap f₂ * sl2UpperMap f₃ * sl2LowerMap f₄ * sl2UpperMap f₅`. -/
theorem sl2_factor_five_complex_upper (A : C(ℂ, SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ f₅ : C(ℂ, ℂ),
      A = sl2UpperMap f₁ * sl2LowerMap f₂ * sl2UpperMap f₃ * sl2LowerMap f₄ * sl2UpperMap f₅ := by
  let AT : C(ℂ, SL(2, ℂ)) :=
    ⟨fun z ↦ (A z)ᵀ,
      Continuous.subtype_mk (continuous_induced_dom.comp A.continuous).matrix_transpose _⟩
  obtain ⟨g₁, g₂, g₃, g₄, g₅, hfact⟩ := sl2_factor_five_complex_lower AT
  refine ⟨g₅, g₄, g₃, g₂, g₁, ?_⟩
  ext z : 1
  have hz : AT z =
      sl2Lower (g₁ z) * sl2Upper (g₂ z) * sl2Lower (g₃ z) * sl2Upper (g₄ z) * sl2Lower (g₅ z) := by
    simpa using congrArg (fun X : C(ℂ, SL(2, ℂ)) ↦ X z) hfact
  apply Subtype.ext
  ext i j
  have hji := congrArg (fun M : SL(2, ℂ) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) j i) hz
  change (A z : Matrix (Fin 2) (Fin 2) ℂ) i j =
    (sl2Upper (g₅ z) * sl2Lower (g₄ z) * sl2Upper (g₃ z) * sl2Lower (g₂ z) * sl2Upper (g₁ z) :
      Matrix (Fin 2) (Fin 2) ℂ) i j
  have hATji : (AT z : Matrix (Fin 2) (Fin 2) ℂ) j i = (A z : Matrix (Fin 2) (Fin 2) ℂ) i j := rfl
  rw [hATji] at hji
  rw [hji]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Abstract result on $\mathbb{R}^2$ (lines 89–97): every continuous map
`A : C(EuclideanSpace ℝ (Fin 2), SL(2, ℂ))` admits a 5-factor alternating unitriangular
decomposition
`A = sl2UpperMap f₁ * sl2LowerMap f₂ * sl2UpperMap f₃ * sl2LowerMap f₄ * sl2UpperMap f₅`. -/
theorem sl2_factor_five_r2_upper (A : C(EuclideanSpace ℝ (Fin 2), SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ f₅ : C(EuclideanSpace ℝ (Fin 2), ℂ),
      A = sl2UpperMap f₁ * sl2LowerMap f₂ * sl2UpperMap f₃ * sl2LowerMap f₄ * sl2UpperMap f₅ := by
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  obtain ⟨g₁, g₂, g₃, g₄, g₅, hfact⟩ := sl2_factor_five_complex_upper (A.comp (e : C(ℂ, _)))
  refine ⟨g₁.comp (e.symm : C(_, ℂ)), g₂.comp (e.symm : C(_, ℂ)), g₃.comp (e.symm : C(_, ℂ)),
    g₄.comp (e.symm : C(_, ℂ)), g₅.comp (e.symm : C(_, ℂ)), ?_⟩
  ext x : 1
  have hx := congrArg (fun X : C(ℂ, SL(2, ℂ)) ↦ X (e.symm x)) hfact
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mul, Pi.mul_apply, sl2UpperMap_apply,
    sl2LowerMap_apply, ContinuousMap.coe_ofClass, Homeomorph.apply_symm_apply] using hx

/-- Lower-first 5-factor alternating unitriangular decomposition on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sl2_factor_five_r2_lower (A : C(EuclideanSpace ℝ (Fin 2), SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ f₅ : C(EuclideanSpace ℝ (Fin 2), ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ * sl2LowerMap f₅ := by
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  obtain ⟨g₁, g₂, g₃, g₄, g₅, hfact⟩ := sl2_factor_five_complex_lower (A.comp (e : C(ℂ, _)))
  refine ⟨g₁.comp (e.symm : C(_, ℂ)), g₂.comp (e.symm : C(_, ℂ)), g₃.comp (e.symm : C(_, ℂ)),
    g₄.comp (e.symm : C(_, ℂ)), g₅.comp (e.symm : C(_, ℂ)), ?_⟩
  ext x : 1
  have hx := congrArg (fun X : C(ℂ, SL(2, ℂ)) ↦ X (e.symm x)) hfact
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mul, Pi.mul_apply, sl2UpperMap_apply,
    sl2LowerMap_apply, ContinuousMap.coe_ofClass, Homeomorph.apply_symm_apply] using hx

/-- Equality $V_{\min}(\mathbb{C}) = 5$ (Section 1, lines 148–150). -/
theorem vMin_complex_eq_five : vMin ℂ = 5 := by
  refine le_antisymm ?_ (five_le_vMin_of_isClosed_homeomorph Metric.isClosed_closedBall
    (Homeomorph.refl _))
  rw [vMin_def]
  refine sInf_le ⟨5, rfl, fun A _ ↦ ?_⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, hf⟩ := sl2_factor_five_complex_lower A
  refine ⟨[sl2LowerMap f₁, sl2UpperMap f₂, sl2LowerMap f₃, sl2UpperMap f₄, sl2LowerMap f₅],
    by simp, ?_, ?_⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hf]

/-- Equality $V_{\min}(\mathbb{R}^2) = 5$ (Section 1, lines 148–150). -/
theorem vMin_r2_eq_five : vMin (EuclideanSpace ℝ (Fin 2)) = 5 := by
  refine le_antisymm ?_ ?_
  · rw [vMin_def]
    refine sInf_le ⟨5, rfl, fun A _ ↦ ?_⟩
    obtain ⟨f₁, f₂, f₃, f₄, f₅, hf⟩ := sl2_factor_five_r2_upper A
    refine ⟨[sl2UpperMap f₁, sl2LowerMap f₂, sl2UpperMap f₃, sl2LowerMap f₄, sl2UpperMap f₅],
      by simp, ?_, ?_⟩
    · intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
        List.prod_nil, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hf]
  · let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
    let D : Set ℂ := Metric.closedBall (0 : ℂ) 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := e '' D
    have hK : IsClosed K := e.isClosed_image.mpr Metric.isClosed_closedBall
    let γ : D ≃ₜ K :=
      { toFun := fun z ↦ ⟨e z.1, Set.mem_image_of_mem e z.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          obtain ⟨z, hz, hy⟩ := y.2
          simpa [← hy] using hz⟩
        left_inv := fun ⟨z, hz⟩ ↦ by ext1; simp
        right_inv := fun ⟨y, hy⟩ ↦ by ext1; simp
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
          obtain ⟨z, hz, hy⟩ := y.2
          simpa [← hy] using hz }
    exact five_le_vMin_of_isClosed_homeomorph hK γ

end MainTheorems

end Matrix.SpecialLinearGroup

section ErrataCounterexamples

namespace Complex

/-- Counterexample to the printed hypothesis `{a = 0} ∩ {b = 0} ≠ ∅` in Theorem
`\label{7.10.2611--}` (`\eqref{8.10.26**}`, `Sept2026.tex` line 1382): taking `a = 0` and `b = 0`,
their zero sets have nonempty intersection, yet `g z * (a z + f z * b z) + b z = 0` for all
`g, f` and all `z`. -/
theorem exists_continuous_add_mul_ne_zero_complex_counterexample :
    ∃ a b : C(ℂ, ℂ), ({z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0}).Nonempty ∧
      ¬ ∃ g f : C(ℂ, ℂ), ∀ z : ℂ, g z * (a z + f z * b z) + b z ≠ 0 := by
  refine ⟨0, 0, ⟨0, rfl, rfl⟩, ?_⟩
  rintro ⟨g, f, h⟩
  exact h 0 (by simp)

/-- Counterexample to the exhaustive case split claimed in the proof of Lemma `\label{17.8.26-}`
(`Sept2026.tex` lines 1022–1045): for `a z = 10/32 - min ‖z‖ (2/32)` and `b z = 26/32`, we have
`{a = 0} ∩ {b = 0} = ∅`, `omegaEps a b 0 = 36/32`, `omegaPart a b 1 = 1`, `omegaEps a b 1 = 34/32`,
and `‖b 0‖ = 26/32` lies strictly between `3/4 * (34/32)` and `3/4 * (36/32)`. -/
theorem lem_17_8_26_case_split_counterexample :
    ∃ a b : ℂ → ℂ, Continuous a ∧ Continuous b ∧
      {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅ ∧
      ¬ (3 / 4 * omegaEps a b 0 ≤ ‖b 0‖) ∧
      ¬ (‖b 0‖ ≤ 3 / 4 * omegaEps a b (omegaPart a b 1)) := by
  let a : ℂ → ℂ := fun z ↦ (((10 / 32 : ℝ) - min ‖z‖ (2 / 32 : ℝ) : ℝ) : ℂ)
  let b : ℂ → ℂ := fun _ ↦ ((26 / 32 : ℝ) : ℂ)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := continuous_const
  have hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hb0
    have hne : b z ≠ 0 := by norm_num [b]
    exact hne hb0
  have ha_norm : ∀ z : ℂ, ‖a z‖ = 10 / 32 - min ‖z‖ (2 / 32 : ℝ) := by
    intro z
    have hnonneg : 0 ≤ (10 / 32 : ℝ) - min ‖z‖ (2 / 32 : ℝ) := by
      have := min_le_right ‖z‖ (2 / 32 : ℝ)
      linarith
    simp only [a, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hb_norm : ∀ z : ℂ, ‖b z‖ = 26 / 32 := fun z ↦ by
    simp only [b, Complex.norm_real]
    norm_num
  have heps0 : omegaEps a b 0 = 36 / 32 := by
    rw [omegaEps_zero, ha_norm 0, hb_norm 0]
    norm_num
  have heps1 : omegaEps a b 1 = 34 / 32 := by
    refine le_antisymm ?_ ?_
    · have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
      have hle := omegaEps_le a b h1
      rw [ha_norm 1, hb_norm 1] at hle
      norm_num at hle ⊢
      exact hle
    · rw [omegaEps_def]
      refine le_csInf ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨z, _, rfl⟩
      dsimp only
      rw [ha_norm z, hb_norm z]
      have := min_le_right ‖z‖ (2 / 32 : ℝ)
      linarith
  have hset1 : omegaSet a b 1 = Set.Ioi 0 := by
    ext ω
    simp only [mem_omegaSet_iff, Set.mem_Ioi]
    refine ⟨fun h ↦ h.1, fun hω ↦ ⟨hω, fun z _ w _ _ ↦ ⟨?_, ?_⟩⟩⟩
    · have hadiff : a z - a w = (((min ‖w‖ (2 / 32 : ℝ) - min ‖z‖ (2 / 32 : ℝ)) : ℝ) : ℂ) := by
        simp only [a]
        push_cast
        ring
      rw [hadiff, Complex.norm_real, Real.norm_eq_abs, heps1]
      have hz0 : 0 ≤ min ‖z‖ (2 / 32 : ℝ) := le_min (norm_nonneg z) (by norm_num)
      have hz1 : min ‖z‖ (2 / 32 : ℝ) ≤ 2 / 32 := min_le_right _ _
      have hw0 : 0 ≤ min ‖w‖ (2 / 32 : ℝ) := le_min (norm_nonneg w) (by norm_num)
      have hw1 : min ‖w‖ (2 / 32 : ℝ) ≤ 2 / 32 := min_le_right _ _
      rw [abs_le]
      constructor <;> linarith
    · simp only [b, sub_self, norm_zero, heps1]
      norm_num
  have hsup1 : supOmega a b 1 = ⊤ := by
    rw [supOmega_def, hset1, sSup_eq_top]
    intro r hr
    obtain ⟨x, _, hrx, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    refine ⟨ENNReal.ofReal (max x 1), ⟨max x 1, lt_max_of_lt_right zero_lt_one, rfl⟩, ?_⟩
    exact lt_of_lt_of_le hrx (ENNReal.ofReal_le_ofReal (le_max_left x 1))
  have ht1 : omegaPart a b 1 = 1 := by
    simp [omegaPart_succ, omegaPart_zero, omegaStep_def, hsup1]
  refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
  · rw [heps0, hb_norm 0]
    norm_num
  · rw [ht1, heps1, hb_norm 0]
    norm_num

end Complex

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups

/-- Counterexample to the left-multiplication step in the proof of Theorem `\label{11.10.2613'}`
(ii) (`Sept2026.tex` lines 583–589):
`sl2LowerMap (-g₄) * A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃`
does not imply `A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄` (it instead
yields `sl2LowerMap g₄` on the left). -/
theorem sl2_left_mul_step_counterexample :
    ∃ A : C(ℝ, SL(2, ℂ)), ∃ g₁ g₂ g₃ g₄ : C(ℝ, ℂ),
      sl2LowerMap (-g₄) * A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ ∧
        A ≠ sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄ := by
  let c1 : C(ℝ, ℂ) := ContinuousMap.const ℝ 1
  let A : C(ℝ, SL(2, ℂ)) := sl2LowerMap c1 * sl2UpperMap c1
  refine ⟨A, c1, 0, 0, c1, ?_, ?_⟩
  · simp [A, ← mul_assoc, ← sl2LowerMap_add]
  · intro heq
    have h00 := congrArg (fun X : C(ℝ, SL(2, ℂ)) ↦ (X 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
    simp [A, c1, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Matrix.SpecialLinearGroup

end ErrataCounterexamples

end
