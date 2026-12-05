module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.DenseGraphLimits.Counting
public import TauCeti.MeasureTheory.Integral.Pi
public import Papers.arxiv_2610_39317.Defs

/-!
# Weighted Counting Lemma

Two-kernel weighted counting lemma (`lem:counting` in Section 4) for arbitrary measurable
probability spaces and measurable bounded vertex weights `‖f_v‖_∞ ≤ 1`, from Jun Yue's
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».lemma_counting`: Two-kernel weighted counting lemma
  `|t(F, W; \mathbf{f}) - t(F, W'; \mathbf{f})| \le 4 \ell \|W - W'\|_\square`.

## Source correspondence

Lemma `lem:counting` in Section 4 of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

private lemma abs_prod_le_one_of_abs_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, |g i| ≤ 1) : |∏ i ∈ s, g i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact abs_mul_le_one (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma abs_integral_prod_signed_factors_le {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype U] [DecidableEq U]
    (K : SymmKernel Ω μ) {a b : U} (hab : a ≠ b)
    (h : (U → Ω) → ℝ) (hh : Integrable h (Measure.pi fun _ : U ↦ μ))
    (p q : (U → Ω) → Ω → ℝ) (hpm : ∀ z, Measurable (p z)) (hqm : ∀ z, Measurable (q z))
    (hp1 : ∀ z u, p z u ∈ Set.Icc (-1 : ℝ) 1) (hq1 : ∀ z t, q z t ∈ Set.Icc (-1 : ℝ) 1)
    (hfac : ∀ z u t, h (Function.update (Function.update z a u) b t) = p z u * q z t * K u t) :
    |∫ x, h x ∂(Measure.pi fun _ : U ↦ μ)| ≤ 4 * cutNorm μ K := by
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : U ↦ μ) hab hh]
  have hbound : ∀ z : U → Ω,
      ‖∫ w : Ω × Ω, h (Function.update (Function.update z a w.1) b w.2) ∂μ.prod μ‖ ≤
        4 * cutNorm μ K := by
    intro z
    have hinner : (∫ w : Ω × Ω, h (Function.update (Function.update z a w.1) b w.2) ∂μ.prod μ) =
        K.testIntegral μ (p z) (q z) := by
      rw [SymmKernel.testIntegral_def]
      exact integral_congr_ae (ae_of_all _ fun w ↦ hfac z w.1 w.2)
    rw [Real.norm_eq_abs, hinner]
    calc |K.testIntegral μ (p z) (q z)|
        ≤ cutNormSigned μ K :=
            abs_testIntegral_le_cutNormSigned μ K (hpm z) (hqm z) (hp1 z) (hq1 z)
      _ ≤ 4 * cutNorm μ K := cutNormSigned_le_four_mul_cutNorm μ K
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : U ↦ μ) (ae_of_all _ hbound)
  simpa [Real.norm_eq_abs] using hnorm

/-- Two-kernel weighted counting lemma for arbitrary measurable probability spaces and measurable
bounded vertex weights `‖f_v‖_∞ ≤ 1`. -/
theorem lemma_counting {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (W W' : Graphon Ω μ)
    (f : U → Ω → ℝ) (hfm : ∀ u, Measurable (f u)) (hfb : ∀ u x, |f u x| ≤ 1) :
    |weightedHomDensity μ F W f - weightedHomDensity μ F W' f| ≤
      4 * (F.edgeFinset.card : ℝ) * cutNorm μ (W.toSymmKernel - W'.toSymmKernel) := by
  classical
  set E : Finset (Sym2 U) := F.edgeFinset
  have hE : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    rcases e with ⟨a, b⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    simpa [Sym2.mk_isDiag_iff] using F.ne_of_adj he
  have hker_symm : ∀ (G : Graphon Ω μ) (x : U → Ω) (e : Sym2 U),
      kernelEdgeFactor (⇑G) x e = edgeFactor G x e := fun G x e ↦ by
    rcases e with ⟨a, b⟩
    rw [kernelEdgeFactor_mk_of_symm G.symm, edgeFactor_mk]
  have hmeas_edge : ∀ (G : Sym2 U → Graphon Ω μ) (e : Sym2 U),
      Measurable fun x : U → Ω ↦ edgeFactor (G e) x e := fun G e ↦ measurable_edgeFactor (G e) e
  have hint_prod : ∀ G : Sym2 U → Graphon Ω μ,
      Integrable (fun x : U → Ω ↦
        (∏ e ∈ E, edgeFactor (G e) x e) * ∏ u : U, f u (x u))
        (Measure.pi fun _ : U ↦ μ) := by
    intro G
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · exact Measurable.aestronglyMeasurable (Measurable.mul
        (Finset.measurable_prod _ fun e _ ↦ hmeas_edge G e)
        (Finset.measurable_prod _ fun u _ ↦ (hfm u).comp (measurable_pi_apply u)))
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |∏ e ∈ E, edgeFactor (G e) x e| ≤ 1 :=
        abs_prod_le_one_of_abs_le_one E _ fun e _ ↦ by
          rw [abs_of_nonneg (edgeFactor_nonneg (G e) x e)]
          exact edgeFactor_le_one (G e) x e
      have h2 : |∏ u : U, f u (x u)| ≤ 1 :=
        abs_prod_le_one_of_abs_le_one Finset.univ _ fun u _ ↦ hfb u (x u)
      calc |∏ e ∈ E, edgeFactor (G e) x e| * |∏ u : U, f u (x u)| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
  have hsingle : ∀ (D' : Finset (Sym2 U)) (e₀ : Sym2 U), e₀ ∈ E → e₀ ∉ D' →
      |(∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D' then W else W') x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ)) -
        (∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor (if e ∈ D' then W else W') x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ))| ≤
        4 * cutNorm μ (W.toSymmKernel - W'.toSymmKernel) := by
    intro D' e₀ he₀E he₀D'
    have he₀ : ¬ e₀.IsDiag := hE e₀ he₀E
    revert he₀E he₀D' he₀
    induction e₀ using Sym2.ind with
    | _ a b =>
      intro he₀E he₀D' he₀
      have hab : a ≠ b := fun h ↦ he₀ (Sym2.mk_isDiag_iff.mpr h)
      let G : Sym2 U → Graphon Ω μ := fun e ↦ if e ∈ D' then W else W'
      rw [← integral_sub (hint_prod _) (hint_prod _)]
      have hsub_eq : (fun x : U → Ω ↦
          (∏ e ∈ E, edgeFactor (if e ∈ insert s(a, b) D' then W else W') x e) *
            (∏ u : U, f u (x u)) -
          (∏ e ∈ E, edgeFactor (if e ∈ D' then W else W') x e) *
            (∏ u : U, f u (x u))) =
          fun x ↦ (∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e) *
            (∏ u : U, f u (x u)) * (W (x a) (x b) - W' (x a) (x b)) := by
        ext x
        rw [← Finset.mul_prod_erase E (fun e ↦ edgeFactor (if e ∈ insert s(a, b) D' then W else W')
          x e) he₀E, ← Finset.mul_prod_erase E (fun e ↦ edgeFactor (G e) x e) he₀E]
        have hcongr : ∀ e ∈ E.erase s(a, b),
            edgeFactor (if e ∈ insert s(a, b) D' then W else W') x e = edgeFactor (G e) x e := by
          intro e he
          have hmem : (e ∈ insert s(a, b) D') ↔ e ∈ D' := by
            simp [Finset.mem_insert, Finset.ne_of_mem_erase he]
          simp [G, hmem]
        rw [Finset.prod_congr rfl hcongr]
        have h1 : (if s(a, b) ∈ insert s(a, b) D' then W else W') = W := by simp
        have h2 : (if s(a, b) ∈ D' then W else W') = W' := by simp [he₀D']
        simp only [G, h1, h2, edgeFactor_mk]
        ring
      rw [hsub_eq]
      have hint_sub : Integrable (fun x : U → Ω ↦
          (∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e) * (∏ u : U, f u (x u)) *
            (W (x a) (x b) - W' (x a) (x b))) (Measure.pi fun _ : U ↦ μ) := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
        · refine Measurable.aestronglyMeasurable (Measurable.mul (Measurable.mul ?_ ?_) ?_)
          · exact Finset.measurable_prod _ fun e _ ↦ hmeas_edge G e
          · exact Finset.measurable_prod _ fun u _ ↦ (hfm u).comp (measurable_pi_apply u)
          · have hsubm : Measurable (fun x : U → Ω ↦
                edgeFactor W x s(a, b) - edgeFactor W' x s(a, b)) :=
              (measurable_edgeFactor W s(a, b)).sub (measurable_edgeFactor W' s(a, b))
            simpa only [edgeFactor_mk] using hsubm
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hp1 : |∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e| ≤ 1 :=
            abs_prod_le_one_of_abs_le_one _ _ fun e _ ↦ by
              rw [abs_of_nonneg (edgeFactor_nonneg (G e) x e)]
              exact edgeFactor_le_one (G e) x e
          have hp2 : |∏ u : U, f u (x u)| ≤ 1 :=
            abs_prod_le_one_of_abs_le_one _ _ fun u _ ↦ hfb u (x u)
          have hp3 : |W (x a) (x b) - W' (x a) (x b)| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [W.nonneg (x a) (x b), W'.le_one (x a) (x b)],
              by linarith [W.le_one (x a) (x b), W'.nonneg (x a) (x b)]⟩
          calc |∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e| * |∏ u : U, f u (x u)| *
                  |W (x a) (x b) - W' (x a) (x b)| ≤ (1 * 1) * 1 := by gcongr
            _ = 1 := by norm_num
      let p : (U → Ω) → Ω → ℝ := fun z u ↦
        (∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e),
          edgeFactor (G e) (Function.update z a u) e) *
          f a u * ∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b), f w (z w)
      let q : (U → Ω) → Ω → ℝ := fun z t ↦
        (∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e),
          edgeFactor (G e) (Function.update z b t) e) *
          f b t
      refine abs_integral_prod_signed_factors_le (W.toSymmKernel - W'.toSymmKernel) hab _
        hint_sub p q ?_ ?_ ?_ ?_ ?_
      · intro z
        exact ((Finset.measurable_prod _ fun e _ ↦
          (hmeas_edge G e).comp (measurable_update z)).mul (hfm a)).mul measurable_const
      · intro z
        exact (Finset.measurable_prod _ fun e _ ↦
          (hmeas_edge G e).comp (measurable_update z)).mul (hfm b)
      · intro z u
        rw [Set.mem_Icc, ← abs_le]
        change |p z u| ≤ 1
        dsimp only [p]
        rw [abs_mul, abs_mul]
        have h1 : |∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e),
            edgeFactor (G e) (Function.update z a u) e| ≤ 1 :=
          abs_prod_le_one_of_abs_le_one _ _ fun e _ ↦ by
            rw [abs_of_nonneg (edgeFactor_nonneg (G e) _ e)]
            exact edgeFactor_le_one (G e) _ e
        have h2 : |f a u| ≤ 1 := hfb a u
        have h3 : |∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b), f w (z w)| ≤ 1 :=
          abs_prod_le_one_of_abs_le_one _ _ fun w _ ↦ hfb w (z w)
        calc |∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e),
                edgeFactor (G e) (Function.update z a u) e| * |f a u| *
                |∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b), f w (z w)| ≤
              (1 * 1) * 1 := by gcongr
          _ = 1 := by norm_num
      · intro z t
        rw [Set.mem_Icc, ← abs_le]
        change |q z t| ≤ 1
        dsimp only [q]
        rw [abs_mul]
        have h1 : |∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e),
            edgeFactor (G e) (Function.update z b t) e| ≤ 1 :=
          abs_prod_le_one_of_abs_le_one _ _ fun e _ ↦ by
            rw [abs_of_nonneg (edgeFactor_nonneg (G e) _ e)]
            exact edgeFactor_le_one (G e) _ e
        have h2 : |f b t| ≤ 1 := hfb b t
        calc |∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e),
                edgeFactor (G e) (Function.update z b t) e| * |f b t| ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      · intro z u t
        have ha_val : Function.update (Function.update z a u) b t a = u := by
          rw [Function.update_of_ne hab t (Function.update z a u), Function.update_self]
        have hb_val : Function.update (Function.update z a u) b t b = t :=
          Function.update_self b t (Function.update z a u)
        have h_edge : ∏ e ∈ E.erase s(a, b),
            edgeFactor (G e) (Function.update (Function.update z a u) b t) e =
            (∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e),
              edgeFactor (G e) (Function.update z a u) e) *
              ∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e),
                edgeFactor (G e) (Function.update z b t) e := by
          rw [← Finset.prod_filter_mul_prod_filter_not (E.erase s(a, b)) (fun e ↦ b ∉ e)]
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
            (Finset.prod_congr rfl fun e he ↦ ?_)
          · refine edgeFactor_congr (G e) fun v hv ↦ ?_
            have hvb : v ≠ b := fun h ↦ (Finset.mem_filter.mp he).2 (h ▸ hv)
            exact Function.update_of_ne hvb t (Function.update z a u)
          · refine edgeFactor_congr (G e) fun v hv ↦ ?_
            have hva : v ≠ a := by
              rintro rfl
              have hmem := (Finset.mem_filter.mp he).1
              have hb : b ∈ e := by simpa using (Finset.mem_filter.mp he).2
              exact Finset.ne_of_mem_erase hmem ((Sym2.mem_and_mem_iff hab).mp ⟨hv, hb⟩)
            by_cases hvb : v = b
            · subst hvb
              rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hvb t (Function.update z a u),
                Function.update_of_ne hva u z, Function.update_of_ne hvb t z]
        have h_vert : ∏ w : U, f w (Function.update (Function.update z a u) b t w) =
            f a u * f b t *
              ∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b), f w (z w) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
          rw [ha_val, hb_val]
          have hfil : ((Finset.univ.erase a).erase b) =
              Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b) := by
            ext w; simp [and_comm]
          rw [hfil]
          have hprod : ∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b),
              f w (Function.update (Function.update z a u) b t w) =
              ∏ w ∈ Finset.univ.filter (fun w ↦ w ≠ a ∧ w ≠ b), f w (z w) := by
            refine Finset.prod_congr rfl fun w hw ↦ ?_
            have hne := (Finset.mem_filter.mp hw).2
            rw [Function.update_of_ne hne.2, Function.update_of_ne hne.1]
          rw [hprod]
          ring
        have hK : (W.toSymmKernel - W'.toSymmKernel) u t =
            W (Function.update (Function.update z a u) b t a)
              (Function.update (Function.update z a u) b t b) -
            W' (Function.update (Function.update z a u) b t a)
              (Function.update (Function.update z a u) b t b) := by
          rw [ha_val, hb_val]
          simp [SymmKernel.coe_sub]
        rw [h_edge, h_vert, hK]
        simp only [p, q]
        ring
  have htele : ∀ D : Finset (Sym2 U), D ⊆ E →
      |(∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor (if e ∈ D then W else W') x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ)) -
        (∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor W' x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ))| ≤
        4 * (D.card : ℝ) * cutNorm μ (W.toSymmKernel - W'.toSymmKernel) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert e₀ D' he₀D' ih =>
      intro hsub
      have he₀E : e₀ ∈ E := hsub (Finset.mem_insert_self e₀ D')
      have hD'E : D' ⊆ E := (Finset.subset_insert _ _).trans hsub
      have hstep := hsingle D' e₀ he₀E he₀D'
      have htri := abs_sub_le
        (∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D' then W else W') x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ))
        (∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor (if e ∈ D' then W else W') x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ))
        (∫ x : U → Ω,
          (∏ e ∈ E, edgeFactor W' x e) * (∏ u : U, f u (x u))
          ∂(Measure.pi fun _ : U ↦ μ))
      have hcard : ((insert e₀ D').card : ℝ) = (D'.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem he₀D', Nat.cast_add, Nat.cast_one]
      rw [hcard]
      linarith [htri, hstep, ih hD'E]
  have hW_eq : weightedHomDensity μ F W f =
      ∫ x : U → Ω, (∏ e ∈ E, edgeFactor (if e ∈ E then W else W') x e) * (∏ u : U, f u (x u))
        ∂(Measure.pi fun _ : U ↦ μ) := by
    rw [weightedHomDensity_def]
    congr 1
    ext x
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ ?_
    simp [he, hker_symm]
  have hW'_eq : weightedHomDensity μ F W' f =
      ∫ x : U → Ω, (∏ e ∈ E, edgeFactor W' x e) * (∏ u : U, f u (x u))
        ∂(Measure.pi fun _ : U ↦ μ) := by
    rw [weightedHomDensity_def]
    congr 1
    ext x
    congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    exact hker_symm W' x e
  rw [hW_eq, hW'_eq]
  exact htele E Finset.Subset.rfl

end Papers.arxiv_2610_39317

end
