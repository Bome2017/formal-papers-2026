module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Andre-Sloan, Dibyakanti Kumar,
   Alejandro F Frangi, Anirbit Mukherjee, "Generalization Bounds for Physics-Informed Neural
   Networks for the Incompressible Navier-Stokes Equations", arXiv:2603.23072 (v1),
   https://arxiv.org/abs/2603.23072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2603_23072.Defs

import Papers.arxiv_2603_23072.Activations

/-!
# Symmetrization, Rademacher Contraction Principles, and Linear Complexity Bounds

Formalizes Sections 4 and 5 of Andre-Sloan, Kumar, Frangi, and Mukherjee (`arXiv:2603.23072v1`):
one-sided symmetrization under an integrable envelope and the PINN generalization error
decomposition (`\label{lem:genbound}`), shifted absolute-value removal
(`\label{lem:dabsvalremtanh}`), linear and convective Rademacher contractions over
$\mathrm{RS}(\mathcal{C})$ (`\label{lem:dcontract1tanh}`, `\label{lem:dcontract2}`), a
genuine-carrier counterexample refuting the one-sided bound in `\label{lem:dcontract2}`, and
empirical/collocation-averaged Euclidean linear Rademacher bounds (`Sections/NSMainProof.tex`
lines 216–223, 259–266).

## Main declarations

- `integrable_empiricalSupExcess_of_envelope`,
  `integrable_empiricalRademacherComplexity_of_envelope`,
  `integral_empiricalSupExcess_le_two_mul_of_envelope`: symmetrization and product integrability
  under `HasCountablePointwiseDense` and an $L^1$ envelope.
- `integrable_pinnGeneralizationSup_of_continuous`, `pinn_generalization_le_two_rademacher`,
  `pinn_generalization_le_two_rademacher_of_continuous`: PINN generalization bound (`lem:genbound`).
- `expect_sSup_rademacher_sub_const_eq`, `expect_sSup_abs_rademacher_le_shifted`,
  `expect_sSup_abs_rademacher_le_unshifted`: shifted absolute-value removal (`lem:dabsvalremtanh`).
- `pinn_linear_contraction_le`, `pinn_convective_contraction_sharp_le`,
  `pinn_convective_contraction_le`, `counterexample_dcontract2_oneSided`: linear
  (`lem:dcontract1tanh`) and repaired convective (`lem:dcontract2`) contractions and one-sided
  disproof.
- `expect_sSup_linear_rademacher_le`, `integrable_expect_sSup_linear_rademacher_interior`,
  `integral_expect_sSup_linear_rademacher_interior_le`,
  `integrable_expect_sSup_linear_rademacher_initial`,
  `integral_expect_sSup_linear_rademacher_initial_le`: Euclidean linear Rademacher bounds.

## Source correspondence

- `Sections/NSMainProof.tex` (`\label{lem:genbound}`, `\label{lem:dabsvalremtanh}`,
  `\label{lem:dcontract1tanh}`, `\label{lem:dcontract2}`, lines 216–223, 259–266) and
  `Sections/NSSupportingLemmas.tex` (`\label{prf:lem:genbound}`, `\label{prf:lem:dabsvalremtanh}`,
  `\label{prf:lem:dcontract1tanh}`, `\label{prf:lem:dcontract2}`).
- In `\label{lem:dcontract2}`, the text states one-sided bounds $\phi_1 \le B_{\phi_1}$ and
  $\phi_2 \le B_{\phi_2}$, while `\label{prf:lem:dcontract2}` requires $|\phi_1(x)| \le B_{\phi_1}$
  and $|\phi_2(x)| \le B_{\phi_2}$ (and applies an unindexed pull-out across a coupled supremum at
  lines 196–198). `counterexample_dcontract2_oneSided` refutes the one-sided statement on
  `weightClass` ($d = p = N_r = 1$); `pinn_convective_contraction_le` proves the repaired bound.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_23072

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Symmetrization under an Integrable Envelope and PINN Generalization (`lem:genbound`) -/

private lemma abs_zunit (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma abs_sSup_image_le {ι : Type*} {S : Set ι} {q : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ u ∈ S, |q u| ≤ B) : |sSup (q '' S)| ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩; · simpa using hB
  have hbd : BddAbove (q '' S) := ⟨B, fun _ ⟨u, hu, h⟩ ↦ h ▸ (le_abs_self _).trans (hle u hu)⟩
  refine abs_le.mpr ⟨(neg_le_of_abs_le (hle u₀ hu₀)).trans (le_csSup hbd (mem_image_of_mem q hu₀)),
    csSup_le (Set.Nonempty.image q ⟨u₀, hu₀⟩) ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hle u hu)

private lemma sSup_eq_of_approx {ι : Type*} {S₀ S : Set ι} (hsub : S₀ ⊆ S) (q : ι → ℝ)
    (hbdd : BddAbove (q '' S)) (happrox : ∀ u ∈ S, ∃ seq : ℕ → ι, (∀ k, seq k ∈ S₀) ∧
      Tendsto (fun k ↦ q (seq k)) atTop (𝓝 (q u))) : sSup (q '' S) = sSup (q '' S₀) := by
  rcases S.eq_empty_or_nonempty with rfl | hne; · simp [subset_empty_iff.mp hsub]
  have hne₀ : S₀.Nonempty := let ⟨u, hu⟩ := hne; let ⟨s, hs, _⟩ := happrox u hu; ⟨s 0, hs 0⟩
  have hbdd₀ : BddAbove (q '' S₀) := hbdd.mono (image_mono hsub)
  refine le_antisymm (csSup_le (hne.image q) ?_)
    (csSup_le_csSup hbdd (hne₀.image q) (image_mono hsub))
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨seq, hseq, hlim⟩ := happrox u hu
  exact le_of_tendsto hlim
    (Eventually.of_forall fun k ↦ le_csSup hbdd₀ (mem_image_of_mem q (hseq k)))

private lemma tendsto_sup'_range {ι : Type*} (g : ℕ → ι) (φ : ι → ℝ)
    (hbdd : BddAbove (range fun k ↦ φ (g k))) :
    Tendsto (fun n : ℕ ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ φ (g k))
      atTop (𝓝 (sSup (range fun k ↦ φ (g k)))) :=
  tendsto_atTop_isLUB
    (fun _ _ hmn ↦ Finset.sup'_mono (fun k ↦ φ (g k))
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
    ⟨by rintro _ ⟨n, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩,
     fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, hk⟩ ↦
       hk ▸ (Finset.le_sup' (fun m ↦ φ (g m))
         (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩

private lemma integrable_of_le_envelope {α : Type*} [MeasurableSpace α] {P : Measure α}
    {M f : α → ℝ} (hM : Integrable M P) (hf : Measurable f) (hle : ∀ a, |f a| ≤ M a) :
    Integrable f P :=
  hM.norm.mono' hf.aestronglyMeasurable (ae_of_all P fun a ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hle a).trans (le_abs_self _))

private lemma abs_empExp_sub_integral_le_envelope {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {P : Measure α} {M f : α → ℝ} (hM : Integrable M P) (hf : Measurable f)
    (hle : ∀ a, |f a| ≤ M a) (x : κ → α) :
    |empiricalExpectation x f - ∫ a, f a ∂P| ≤
      empiricalExpectation x (fun a ↦ ‖M a‖) + ∫ a, ‖M a‖ ∂P := by
  have hf_int : Integrable f P := integrable_of_le_envelope hM hf hle
  have h1 : |empiricalExpectation x f| ≤ empiricalExpectation x (fun a ↦ ‖M a‖) := by
    rw [empiricalExpectation_def, empiricalExpectation_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs]; exact (hle (x i)).trans (le_abs_self _)
  have h2 : |∫ a, f a ∂P| ≤ ∫ a, ‖M a‖ ∂P :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm f).trans
      (integral_mono hf_int.norm hM.norm fun a ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hle a).trans (le_abs_self _))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma integrable_envelope_dom {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {M : α → ℝ} (hM : Integrable M P) :
    Integrable (fun x : κ → α ↦ empiricalExpectation x (fun a ↦ ‖M a‖) + ∫ a, ‖M a‖ ∂P)
      (Measure.pi fun _ : κ ↦ P) := by
  simp_rw [empiricalExpectation_def]
  exact ((integrable_finsetSum Finset.univ fun i _ ↦
    integrable_comp_eval (μ := fun _ : κ ↦ P) hM.norm).const_mul _).add (integrable_const _)

private lemma envelope_dom_nonneg {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) (M : α → ℝ) (x : κ → α) :
    0 ≤ empiricalExpectation x (fun a ↦ ‖M a‖) + ∫ a, ‖M a‖ ∂P :=
  add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma empiricalSupExcess_eq_of_envelope_dense {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : α → ℝ} (hM : Integrable M P) (hle : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M a)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ a, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a))) (x : κ → α) :
    empiricalSupExcess P ℱ x = empiricalSupExcess P ℱ₀ x := by
  rw [empiricalSupExcess_def, empiricalSupExcess_def]
  refine sSup_eq_of_approx hsub _
    ⟨empiricalExpectation x (fun a ↦ ‖M a‖) + ∫ a, ‖M a‖ ∂P, fun _ ⟨f, hf, h⟩ ↦
      h ▸ (le_abs_self _).trans (abs_empExp_sub_integral_le_envelope hM (hmeas f hf) (hle f hf) x)⟩
    fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  have h_emp : Tendsto (fun k ↦ empiricalExpectation x (u k)) atTop
      (𝓝 (empiricalExpectation x f)) := by
    simp_rw [empiricalExpectation_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (x i))
  have h_int := tendsto_integral_of_dominated_convergence (fun a ↦ ‖M a‖)
    (fun k ↦ (hmeas _ (hsub (hu k))).aestronglyMeasurable) hM.norm
    (fun k ↦ ae_of_all P fun a ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hle _ (hsub (hu k)) a).trans (le_abs_self _))
    (ae_of_all P hlim)
  exact ⟨u, hu, h_emp.sub h_int⟩

private lemma empiricalRademacherComplexity_eq_of_envelope_dense {α κ : Type*} [Fintype κ]
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) {M : α → ℝ} (hle : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M a)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ a, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a))) (x : κ → α) :
    empiricalRademacherComplexity ℱ x = empiricalRademacherComplexity ℱ₀ x := by
  classical
  simp_rw [empiricalRademacherComplexity_def]
  refine Finset.expect_congr (s := Finset.univ) rfl fun ε _ ↦
    sSup_eq_of_approx hsub _ ⟨empiricalExpectation x (fun a ↦ ‖M a‖), ?_⟩ fun f hf ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩; rw [empiricalExpectation_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [abs_mul, abs_zunit, one_mul, Real.norm_eq_abs]; exact (hle g hg (x i)).trans (le_abs_self _)
  · obtain ⟨u, hu, hlim⟩ := hdense f hf
    exact ⟨u, hu, tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hlim (x i)))⟩

/-- Product integrability of `empiricalSupExcess P ℱ` under `HasCountablePointwiseDense ℱ` and an
integrable envelope on $P$. -/
theorem integrable_empiricalSupExcess_of_envelope {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (henv : ∃ M : α → ℝ, Integrable M P ∧ ∀ f ∈ ℱ, ∀ a, |f a| ≤ M a) :
    Integrable (empiricalSupExcess P ℱ) (Measure.pi fun _ : κ ↦ P) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep; obtain ⟨M, hM_int, hle⟩ := henv
  rw [funext (empiricalSupExcess_eq_of_envelope_dense (κ := κ) P hsub hmeas hM_int hle hdense)]
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  refine (integrable_envelope_dom P hM_int).mono'
    (measurable_empiricalSupExcess P hcnt hm₀).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, empiricalSupExcess_def]
  exact abs_sSup_image_le (envelope_dom_nonneg P M x) fun f hf ↦
    abs_empExp_sub_integral_le_envelope hM_int (hm₀ f hf) (hle f (hsub hf)) x

/-- Product integrability of `empiricalRademacherComplexity ℱ` under `HasCountablePointwiseDense ℱ`
and an integrable envelope on $P$. -/
theorem integrable_empiricalRademacherComplexity_of_envelope {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (henv : ∃ M : α → ℝ, Integrable M P ∧ ∀ f ∈ ℱ, ∀ a, |f a| ≤ M a) :
    Integrable (empiricalRademacherComplexity ℱ) (Measure.pi fun _ : κ ↦ P) := by
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep; obtain ⟨M, hM_int, hle⟩ := henv
  rw [funext (empiricalRademacherComplexity_eq_of_envelope_dense (κ := κ) hsub hle hdense)]
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hdom : Integrable (fun x : κ → α ↦ empiricalExpectation x (fun a ↦ ‖M a‖))
      (Measure.pi fun _ : κ ↦ P) := by
    simp_rw [empiricalExpectation_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : κ ↦ P) hM_int.norm).const_mul _
  refine hdom.mono' (measurable_empiricalRademacherComplexity hcnt hm₀).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hbx : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C :=
    ⟨∑ j : κ, ‖M (x j)‖, fun f hf i ↦ (hle f (hsub hf) (x i)).trans ((le_abs_self _).trans
      (Real.norm_eq_abs _ ▸ Finset.single_le_sum (fun j _ ↦ norm_nonneg (M (x j)))
        (Finset.mem_univ i)))⟩
  rw [Real.norm_of_nonneg (empiricalRademacherComplexity_nonneg hbx)]
  classical
  rw [empiricalRademacherComplexity_def]; refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦ ?_
  have hnn : 0 ≤ empiricalExpectation x (fun a ↦ ‖M a‖) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rcases ℱ₀.eq_empty_or_nonempty with rfl | hne₀; · simpa using hnn
  refine csSup_le (hne₀.image _) ?_; rintro _ ⟨f, hf, rfl⟩; dsimp only
  rw [empiricalExpectation_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [abs_mul, abs_zunit, one_mul, Real.norm_eq_abs]
  exact (hle f (hsub hf) (x i)).trans (le_abs_self _)

/-- One-sided Gini–Vapnik–Chervonenkis symmetrization for pointwise-separable classes with an
integrable envelope: $\mathbb{E}[\sup_{f \in \mathcal{F}}(\hat{P}_x f - \int f\,\mathrm{d}P)] \le
2\,\mathfrak{R}_{\kappa, P}(\mathcal{F})$. -/
theorem integral_empiricalSupExcess_le_two_mul_of_envelope {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (henv : ∃ M : α → ℝ, Integrable M P ∧ ∀ f ∈ ℱ, ∀ a, |f a| ≤ M a) :
    ∫ x : κ → α, empiricalSupExcess P ℱ x ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * populationRademacherComplexity κ P ℱ := by
  have hint_rad := integrable_empiricalRademacherComplexity_of_envelope (κ := κ) P hsep hmeas henv
  obtain ⟨ℱ₀, hsub, hcnt, hdense⟩ := hsep; obtain ⟨M, hM_int, hle⟩ := henv
  have heq_r := funext (empiricalRademacherComplexity_eq_of_envelope_dense (κ := κ) hsub hle hdense)
  have hint_rad₀ : Integrable (empiricalRademacherComplexity ℱ₀) (Measure.pi fun _ : κ ↦ P) := by
    rwa [heq_r] at hint_rad
  rw [funext (empiricalSupExcess_eq_of_envelope_dense (κ := κ) P hsub hmeas hM_int hle hdense),
    populationRademacherComplexity_def, heq_r, ← populationRademacherComplexity_def]
  rcases ℱ₀.eq_empty_or_nonempty with rfl | hne₀; · simp
  classical
  obtain ⟨g, rfl⟩ := hcnt.exists_eq_range hne₀
  have hm_g : ∀ f ∈ range g, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hi_g : ∀ f ∈ range g, Integrable f P :=
    fun f hf ↦ integrable_of_le_envelope hM_int (hm_g f hf) (hle f (hsub hf))
  let S (n : ℕ) : Finset (α → ℝ) := (Finset.range (n + 1)).image g
  have hS_ne : ∀ n, (S n).Nonempty := fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hS_sub : ∀ n, (S n : Set (α → ℝ)) ⊆ range g := fun _ _ hf ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hf; hk ▸ mem_range_self k
  have hmS (n : ℕ) : ∀ f ∈ S n, Measurable f := fun f hf ↦ hm_g f (hS_sub n hf)
  have hiS (n : ℕ) : ∀ f ∈ S n, Integrable f P := fun f hf ↦ hi_g f (hS_sub n hf)
  have hstep : ∀ n : ℕ, ∫ x : κ → α, empiricalSupExcess P ↑(S n) x ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * populationRademacherComplexity κ P (range g) := fun n ↦ by
    have hrad_le : populationRademacherComplexity κ P ↑(S n) ≤
        populationRademacherComplexity κ P (range g) :=
      integral_mono (integrable_empiricalRademacherComplexity_finset P (hmS n) (hiS n))
        hint_rad₀ fun x ↦ empiricalRademacherComplexity_mono (hS_sub n)
          ⟨∑ j : κ, ‖M (x j)‖, fun f hf i ↦ (hle f (hsub hf) (x i)).trans ((le_abs_self _).trans
            (Real.norm_eq_abs _ ▸ Finset.single_le_sum (fun j _ ↦ norm_nonneg (M (x j)))
              (Finset.mem_univ i)))⟩
    linarith [integral_empiricalSupExcess_finset_le (κ := κ) P (hS_ne n) (hmS n) (hiS n)]
  let dom (x : κ → α) : ℝ := empiricalExpectation x (fun a ↦ ‖M a‖) + ∫ a, ‖M a‖ ∂P
  have htend : Tendsto
      (fun n : ℕ ↦ ∫ x : κ → α, empiricalSupExcess P ↑(S n) x ∂Measure.pi (fun _ : κ ↦ P))
      atTop (𝓝 (∫ x : κ → α, empiricalSupExcess P (range g) x ∂Measure.pi (fun _ : κ ↦ P))) := by
    refine tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (measurable_empiricalSupExcess P (S n).finite_toSet.countable
        (hmS n)).aestronglyMeasurable) (integrable_envelope_dom P hM_int)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, empiricalSupExcess_def]
      exact abs_sSup_image_le (envelope_dom_nonneg P M x) fun f hf ↦
        abs_empExp_sub_integral_le_envelope hM_int (hmS n f hf) (hle f (hsub (hS_sub n hf))) x
    · have hfn : (fun n : ℕ ↦ empiricalSupExcess P ↑(S n) x) =
          fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            fun k ↦ empiricalExpectation x (g k) - ∫ a, g k a ∂P := funext fun n ↦ by
        rw [empiricalSupExcess_coe_finset_eq_sup' P (hS_ne n), Finset.sup'_image]; rfl
      rw [hfn, empiricalSupExcess_def, ← range_comp]
      exact tendsto_sup'_range g (fun f ↦ empiricalExpectation x f - ∫ a, f a ∂P)
        ⟨dom x, fun _ ⟨k, hk⟩ ↦ hk ▸ (le_abs_self _).trans
          (abs_empExp_sub_integral_le_envelope hM_int (hm_g (g k) (mem_range_self k))
            (hle (g k) (hsub (mem_range_self k))) x)⟩
  exact le_of_tendsto htend (Eventually.of_forall hstep)

private lemma pinnGen_pointwise_le {d Nr N0 : ℕ} (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₁ : Measure (SpacePoint d × ℝ))
    (D₂ : Measure (SpacePoint d)) (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ))
    {M₁ : SpacePoint d × ℝ → ℝ} (hM₁ : Integrable M₁ D₁)
    (hmeas_res : ∀ h ∈ ℋ, Measurable (residualLoss ell ν lam0 h))
    (hle_res : ∀ h ∈ ℋ, ∀ xt, |residualLoss ell ν lam0 h xt| ≤ M₁ xt)
    {M₂ : SpacePoint d → ℝ} (hM₂ : Integrable M₂ D₂)
    (hmeas_init : ∀ h ∈ ℋ, Measurable (initialLoss ell lam1 f₀ h))
    (hle_init : ∀ h ∈ ℋ, ∀ x₀, |initialLoss ell lam1 f₀ h x₀| ≤ M₂ x₀)
    (S : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d)) :
    sSup ((fun h ↦ pinnEmpiricalRisk ell ν lam0 lam1 f₀ h S.1 S.2 -
        pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' ℋ) ≤
      empiricalSupExcess D₁ ((fun h ↦ residualLoss ell ν lam0 h) '' ℋ) S.1 +
        empiricalSupExcess D₂ ((fun h ↦ initialLoss ell lam1 f₀ h) '' ℋ) S.2 := by
  rcases ℋ.eq_empty_or_nonempty with rfl | hne; · simp
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨h, hh, rfl⟩; dsimp only
  rw [pinnEmpiricalRisk_eq_sum_empiricalExpectation, pinnPopulationRisk_def]
  have h1 := le_empiricalSupExcess
    ⟨empiricalExpectation S.1 (fun xt ↦ ‖M₁ xt‖) + ∫ xt, ‖M₁ xt‖ ∂D₁, by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact (le_abs_self _).trans (abs_empExp_sub_integral_le_envelope hM₁ (hmeas_res g hg)
        (hle_res g hg) S.1)⟩ (mem_image_of_mem (fun g ↦ residualLoss ell ν lam0 g) hh)
  have h2 := le_empiricalSupExcess
    ⟨empiricalExpectation S.2 (fun x₀ ↦ ‖M₂ x₀‖) + ∫ x₀, ‖M₂ x₀‖ ∂D₂, by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact (le_abs_self _).trans (abs_empExp_sub_integral_le_envelope hM₂ (hmeas_init g hg)
        (hle_init g hg) S.2)⟩ (mem_image_of_mem (fun g ↦ initialLoss ell lam1 f₀ g) hh)
  linarith

/-- Product integrability of the worst-case PINN generalization supremum over any continuous
parametric family `Φ '' S` on a first- and second-countable parameter space `Θ`. -/
theorem integrable_pinnGeneralizationSup_of_continuous {Θ : Type*} [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [SecondCountableTopology Θ] {d Nr N0 : ℕ}
    (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (D₁ : Measure (SpacePoint d × ℝ)) [IsProbabilityMeasure D₁]
    (D₂ : Measure (SpacePoint d)) [IsProbabilityMeasure D₂]
    (S : Set Θ) (Φ : Θ → SpacePoint d × ℝ → SpacePoint d × ℝ)
    (hcont_res : ∀ xt, Continuous (fun θ ↦ residualLoss ell ν lam0 (Φ θ) xt))
    (hcont_init : ∀ x₀, Continuous (fun θ ↦ initialLoss ell lam1 f₀ (Φ θ) x₀))
    (hmeas_res : ∀ θ ∈ S, Measurable (residualLoss ell ν lam0 (Φ θ)))
    (henv_res : ∃ M₁ : SpacePoint d × ℝ → ℝ, Integrable M₁ D₁ ∧
      ∀ θ ∈ S, ∀ xt, |residualLoss ell ν lam0 (Φ θ) xt| ≤ M₁ xt)
    (hmeas_init : ∀ θ ∈ S, Measurable (initialLoss ell lam1 f₀ (Φ θ)))
    (henv_init : ∃ M₂ : SpacePoint d → ℝ, Integrable M₂ D₂ ∧
      ∀ θ ∈ S, ∀ x₀, |initialLoss ell lam1 f₀ (Φ θ) x₀| ≤ M₂ x₀) :
    Integrable (fun P_samp : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d) ↦
      sSup ((fun h ↦ pinnEmpiricalRisk ell ν lam0 lam1 f₀ h P_samp.1 P_samp.2 -
        pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' (Φ '' S)))
      ((Measure.pi fun _ : Fin Nr ↦ D₁).prod (Measure.pi fun _ : Fin N0 ↦ D₂)) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  obtain ⟨M₁, hM₁, hle₁⟩ := henv_res; obtain ⟨M₂, hM₂, hle₂⟩ := henv_init
  let S₀ : Set Θ := Subtype.val '' D
  have hS₀_sub : S₀ ⊆ S := by rintro _ ⟨⟨_, hs⟩, _, rfl⟩; exact hs
  let q (P_samp : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d)) (θ : Θ) : ℝ :=
    pinnEmpiricalRisk ell ν lam0 lam1 f₀ (Φ θ) P_samp.1 P_samp.2 -
      pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ (Φ θ)
  let dom (P_samp : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d)) : ℝ :=
    (empiricalExpectation P_samp.1 (fun xt ↦ ‖M₁ xt‖) + ∫ xt, ‖M₁ xt‖ ∂D₁) +
      (empiricalExpectation P_samp.2 (fun x₀ ↦ ‖M₂ x₀‖) + ∫ x₀, ‖M₂ x₀‖ ∂D₂)
  have hq_le : ∀ P_samp, ∀ θ ∈ S, |q P_samp θ| ≤ dom P_samp := fun P_samp θ hθ ↦ by
    dsimp only [q, dom]
    rw [pinnEmpiricalRisk_eq_sum_empiricalExpectation, pinnPopulationRisk_def,
      show empiricalExpectation P_samp.1 (residualLoss ell ν lam0 (Φ θ)) +
          empiricalExpectation P_samp.2 (initialLoss ell lam1 f₀ (Φ θ)) -
          ((∫ xt, residualLoss ell ν lam0 (Φ θ) xt ∂D₁) +
            ∫ x₀, initialLoss ell lam1 f₀ (Φ θ) x₀ ∂D₂) =
        (empiricalExpectation P_samp.1 (residualLoss ell ν lam0 (Φ θ)) -
          ∫ xt, residualLoss ell ν lam0 (Φ θ) xt ∂D₁) +
        (empiricalExpectation P_samp.2 (initialLoss ell lam1 f₀ (Φ θ)) -
          ∫ x₀, initialLoss ell lam1 f₀ (Φ θ) x₀ ∂D₂) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_empExp_sub_integral_le_envelope hM₁ (hmeas_res θ hθ) (hle₁ θ hθ) P_samp.1)
      (abs_empExp_sub_integral_le_envelope hM₂ (hmeas_init θ hθ) (hle₂ θ hθ) P_samp.2))
  have heq_sup : ∀ P_samp, sSup ((fun h ↦ pinnEmpiricalRisk ell ν lam0 lam1 f₀ h P_samp.1 P_samp.2 -
      pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' (Φ '' S)) =
      sSup (q P_samp '' S₀) := fun P_samp ↦ by
    rw [← image_comp]
    refine sSup_eq_of_approx hS₀_sub (q P_samp)
      ⟨dom P_samp, fun _ ⟨θ, hθ, h⟩ ↦ h ▸ (le_abs_self _).trans (hq_le P_samp θ hθ)⟩ fun θ hθ ↦ ?_
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨θ, hθ⟩)
    have hθ_lim := continuous_subtype_val.continuousAt.tendsto.comp hu_tend
    have hlim_res := fun xt ↦ (hcont_res xt).continuousAt.tendsto.comp hθ_lim
    have hlim_init := fun x₀ ↦ (hcont_init x₀).continuousAt.tendsto.comp hθ_lim
    have h_emp₁ : Tendsto (fun k ↦ empiricalExpectation P_samp.1
        (residualLoss ell ν lam0 (Φ (u k).1))) atTop
        (𝓝 (empiricalExpectation P_samp.1 (residualLoss ell ν lam0 (Φ θ)))) := by
      simp_rw [empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim_res (P_samp.1 i))
    have h_emp₂ : Tendsto (fun k ↦ empiricalExpectation P_samp.2
        (initialLoss ell lam1 f₀ (Φ (u k).1))) atTop
        (𝓝 (empiricalExpectation P_samp.2 (initialLoss ell lam1 f₀ (Φ θ)))) := by
      simp_rw [empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ hlim_init (P_samp.2 j))
    have h_int₁ := tendsto_integral_of_dominated_convergence (fun xt ↦ ‖M₁ xt‖)
      (fun k ↦ (hmeas_res _ (u k).2).aestronglyMeasurable) hM₁.norm
      (fun k ↦ ae_of_all D₁ fun xt ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hle₁ _ (u k).2 xt).trans (le_abs_self _))
      (ae_of_all D₁ hlim_res)
    have h_int₂ := tendsto_integral_of_dominated_convergence (fun x₀ ↦ ‖M₂ x₀‖)
      (fun k ↦ (hmeas_init _ (u k).2).aestronglyMeasurable) hM₂.norm
      (fun k ↦ ae_of_all D₂ fun x₀ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hle₂ _ (u k).2 x₀).trans (le_abs_self _))
      (ae_of_all D₂ hlim_init)
    refine ⟨fun k ↦ (u k).1, fun k ↦ mem_image_of_mem _ (hu_mem k), ?_⟩
    simp_rw [q, pinnEmpiricalRisk_eq_sum_empiricalExpectation, pinnPopulationRisk_def]
    exact (h_emp₁.add h_emp₂).sub (h_int₁.add h_int₂)
  simp_rw [heq_sup]
  have hmeas_sup : Measurable (fun P_samp ↦ sSup (q P_samp '' S₀)) := by
    refine Measurable.sSup (hD_cnt.image _) fun θ hθ ↦ ?_
    simp_rw [pinnEmpiricalRisk_eq_sum_empiricalExpectation]
    exact (((measurable_empiricalExpectation (hmeas_res θ (hS₀_sub hθ))).comp measurable_fst).add
      ((measurable_empiricalExpectation (hmeas_init θ (hS₀_sub hθ))).comp measurable_snd)).sub
      measurable_const
  refine (((integrable_envelope_dom D₁ hM₁).comp_fst _).add
    ((integrable_envelope_dom D₂ hM₂).comp_snd _)).mono' hmeas_sup.aestronglyMeasurable
    (ae_of_all _ fun P_samp ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_sSup_image_le
    (add_nonneg (envelope_dom_nonneg D₁ M₁ P_samp.1) (envelope_dom_nonneg D₂ M₂ P_samp.2))
    fun θ hθ ↦ hq_le P_samp θ (hS₀_sub hθ)

/-- Expected PINN generalization error decomposition (`\label{lem:genbound}`): the expected
supremum excess of empirical risk over population risk is at most
$2 \mathcal{R}_{\mathrm{res}}(\mathcal{H}) + 2 \mathcal{R}_0(\mathcal{H})$. -/
theorem pinn_generalization_le_two_rademacher {d Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0)
    (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (D₁ : Measure (SpacePoint d × ℝ)) [IsProbabilityMeasure D₁]
    (D₂ : Measure (SpacePoint d)) [IsProbabilityMeasure D₂]
    (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ))
    (hsep_res : HasCountablePointwiseDense ((fun h ↦ residualLoss ell ν lam0 h) '' ℋ))
    (hmeas_res : ∀ h ∈ ℋ, Measurable (residualLoss ell ν lam0 h))
    (henv_res : ∃ M₁ : SpacePoint d × ℝ → ℝ, Integrable M₁ D₁ ∧
      ∀ h ∈ ℋ, ∀ xt, |residualLoss ell ν lam0 h xt| ≤ M₁ xt)
    (hsep_init : HasCountablePointwiseDense ((fun h ↦ initialLoss ell lam1 f₀ h) '' ℋ))
    (hmeas_init : ∀ h ∈ ℋ, Measurable (initialLoss ell lam1 f₀ h))
    (henv_init : ∃ M₂ : SpacePoint d → ℝ, Integrable M₂ D₂ ∧
      ∀ h ∈ ℋ, ∀ x₀, |initialLoss ell lam1 f₀ h x₀| ≤ M₂ x₀)
    (hint_gen : Integrable (fun S : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d) ↦
      sSup ((fun h ↦ pinnEmpiricalRisk ell ν lam0 lam1 f₀ h S.1 S.2 -
        pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' ℋ))
      ((Measure.pi fun _ : Fin Nr ↦ D₁).prod (Measure.pi fun _ : Fin N0 ↦ D₂))) :
    pinnExpectedGeneralizationError Nr N0 ell ν lam0 lam1 f₀ D₁ D₂ ℋ ≤
      2 * residualRademacherComplexity Nr ell ν lam0 D₁ ℋ +
        2 * initialRademacherComplexity N0 ell lam1 f₀ D₂ ℋ := by
  have : Nonempty (Fin Nr) := Fin.pos_iff_nonempty.mp hNr
  have : Nonempty (Fin N0) := Fin.pos_iff_nonempty.mp hN0
  obtain ⟨M₁, hM₁, hle₁⟩ := henv_res; obtain ⟨M₂, hM₂, hle₂⟩ := henv_init
  let ℱ_res := (fun h ↦ residualLoss ell ν lam0 h) '' ℋ
  let ℱ_init := (fun h ↦ initialLoss ell lam1 f₀ h) '' ℋ
  have hm_res' : ∀ f ∈ ℱ_res, Measurable f := by rintro _ ⟨h, hh, rfl⟩; exact hmeas_res h hh
  have he_res' : ∃ M, Integrable M D₁ ∧ ∀ f ∈ ℱ_res, ∀ xt, |f xt| ≤ M xt :=
    ⟨M₁, hM₁, by rintro _ ⟨h, hh, rfl⟩ xt; exact hle₁ h hh xt⟩
  have hm_init' : ∀ f ∈ ℱ_init, Measurable f := by rintro _ ⟨h, hh, rfl⟩; exact hmeas_init h hh
  have he_init' : ∃ M, Integrable M D₂ ∧ ∀ f ∈ ℱ_init, ∀ x₀, |f x₀| ≤ M x₀ :=
    ⟨M₂, hM₂, by rintro _ ⟨h, hh, rfl⟩ x₀; exact hle₂ h hh x₀⟩
  let μ₁ := Measure.pi fun _ : Fin Nr ↦ D₁; let μ₂ := Measure.pi fun _ : Fin N0 ↦ D₂
  have hi₁ := integrable_empiricalSupExcess_of_envelope (κ := Fin Nr) D₁ hsep_res hm_res' he_res'
  have hi₂ := integrable_empiricalSupExcess_of_envelope (κ := Fin N0) D₂ hsep_init hm_init' he_init'
  rw [pinnExpectedGeneralizationError_def]
  calc ∫ S, sSup ((fun h ↦ pinnEmpiricalRisk ell ν lam0 lam1 f₀ h S.1 S.2 -
          pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' ℋ) ∂(μ₁.prod μ₂)
      ≤ ∫ S, (empiricalSupExcess D₁ ℱ_res S.1 + empiricalSupExcess D₂ ℱ_init S.2) ∂(μ₁.prod μ₂) :=
        integral_mono hint_gen ((hi₁.comp_fst μ₂).add (hi₂.comp_snd μ₁))
          (pinnGen_pointwise_le ell ν lam0 lam1 f₀ D₁ D₂ ℋ hM₁ hmeas_res hle₁ hM₂ hmeas_init hle₂)
    _ = (∫ Sr, empiricalSupExcess D₁ ℱ_res Sr ∂μ₁) +
          ∫ S0, empiricalSupExcess D₂ ℱ_init S0 ∂μ₂ := by
        rw [integral_add (hi₁.comp_fst μ₂) (hi₂.comp_snd μ₁),
          integral_prod _ (hi₁.comp_fst μ₂), integral_prod_symm _ (hi₂.comp_snd μ₁)]
        simp only [integral_const, probReal_univ, one_smul]; rfl
    _ ≤ 2 * residualRademacherComplexity Nr ell ν lam0 D₁ ℋ +
          2 * initialRademacherComplexity N0 ell lam1 f₀ D₂ ℋ := by
        rw [residualRademacherComplexity_def, initialRademacherComplexity_def]
        exact add_le_add
          (integral_empiricalSupExcess_le_two_mul_of_envelope D₁ hsep_res hm_res' he_res')
          (integral_empiricalSupExcess_le_two_mul_of_envelope D₂ hsep_init hm_init' he_init')

/-- Parametric specialization of `pinn_generalization_le_two_rademacher` (`\label{lem:genbound}`)
over `Φ '' S` on a first- and second-countable parameter space `Θ`, discharging both countable
pointwise-dense separability and product integrability from parameter continuity. -/
theorem pinn_generalization_le_two_rademacher_of_continuous {Θ : Type*} [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [SecondCountableTopology Θ] {d Nr N0 : ℕ}
    (hNr : 0 < Nr) (hN0 : 0 < N0) (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d)
    (D₁ : Measure (SpacePoint d × ℝ)) [IsProbabilityMeasure D₁]
    (D₂ : Measure (SpacePoint d)) [IsProbabilityMeasure D₂]
    (S : Set Θ) (Φ : Θ → SpacePoint d × ℝ → SpacePoint d × ℝ)
    (hcont_res : ∀ xt, Continuous (fun θ ↦ residualLoss ell ν lam0 (Φ θ) xt))
    (hcont_init : ∀ x₀, Continuous (fun θ ↦ initialLoss ell lam1 f₀ (Φ θ) x₀))
    (hmeas_res : ∀ θ ∈ S, Measurable (residualLoss ell ν lam0 (Φ θ)))
    (henv_res : ∃ M₁ : SpacePoint d × ℝ → ℝ, Integrable M₁ D₁ ∧
      ∀ θ ∈ S, ∀ xt, |residualLoss ell ν lam0 (Φ θ) xt| ≤ M₁ xt)
    (hmeas_init : ∀ θ ∈ S, Measurable (initialLoss ell lam1 f₀ (Φ θ)))
    (henv_init : ∃ M₂ : SpacePoint d → ℝ, Integrable M₂ D₂ ∧
      ∀ θ ∈ S, ∀ x₀, |initialLoss ell lam1 f₀ (Φ θ) x₀| ≤ M₂ x₀) :
    pinnExpectedGeneralizationError Nr N0 ell ν lam0 lam1 f₀ D₁ D₂ (Φ '' S) ≤
      2 * residualRademacherComplexity Nr ell ν lam0 D₁ (Φ '' S) +
        2 * initialRademacherComplexity N0 ell lam1 f₀ D₂ (Φ '' S) := by
  have hsep_res : HasCountablePointwiseDense ((fun h ↦ residualLoss ell ν lam0 h) '' (Φ '' S)) := by
    rw [← image_comp]; exact hasCountablePointwiseDense_image_of_continuous S _ hcont_res
  have hsep_init :
      HasCountablePointwiseDense ((fun h ↦ initialLoss ell lam1 f₀ h) '' (Φ '' S)) := by
    rw [← image_comp]; exact hasCountablePointwiseDense_image_of_continuous S _ hcont_init
  obtain ⟨M₁, hM₁, hle₁⟩ := henv_res; obtain ⟨M₂, hM₂, hle₂⟩ := henv_init
  exact pinn_generalization_le_two_rademacher hNr hN0 ell ν lam0 lam1 f₀ D₁ D₂ (Φ '' S)
    hsep_res (by rintro _ ⟨θ, hθ, rfl⟩; exact hmeas_res θ hθ)
    ⟨M₁, hM₁, by rintro _ ⟨θ, hθ, rfl⟩ xt; exact hle₁ θ hθ xt⟩
    hsep_init (by rintro _ ⟨θ, hθ, rfl⟩; exact hmeas_init θ hθ)
    ⟨M₂, hM₂, by rintro _ ⟨θ, hθ, rfl⟩ x₀; exact hle₂ θ hθ x₀⟩
    (integrable_pinnGeneralizationSup_of_continuous ell ν lam0 lam1 f₀ D₁ D₂ S Φ
      hcont_res hcont_init hmeas_res ⟨M₁, hM₁, hle₁⟩ hmeas_init ⟨M₂, hM₂, hle₂⟩)

/-! ### 2. Shifted Absolute-Value Removal Lemma (`lem:dabsvalremtanh`) -/

private lemma expect_le_sqrt_expect_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ) :
    (𝔼 ω : Ω, g ω) ≤ √(𝔼 ω : Ω, (g ω) ^ 2) := by
  let μ : ℝ := 𝔼 ω : Ω, g ω
  have hnn : 0 ≤ 𝔼 ω : Ω, (g ω - μ) ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (𝔼 ω : Ω, (g ω - μ) ^ 2) = (𝔼 ω : Ω, (g ω) ^ 2) - μ ^ 2 := by
    rw [show (fun ω : Ω ↦ (g ω - μ) ^ 2) = fun ω ↦ (g ω) ^ 2 - 2 * μ * g ω + μ ^ 2 from
      funext fun _ ↦ by ring]
    rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty]
    change (𝔼 ω : Ω, (g ω) ^ 2) - 2 * μ * μ + μ ^ 2 = _; ring
  exact (le_abs_self μ).trans
    ((Real.sqrt_sq_eq_abs μ).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))

private lemma expect_mul_rademacher_signs {n : ℕ} (i j : Fin n) :
    (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have h1 : ∀ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [h1]; exact Finset.expect_const Finset.univ_nonempty 1
  · let flip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε i (-ε i)
        invFun := fun ε ↦ Function.update ε i (-ε i)
        left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hflip : (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -(𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      exact Fintype.expect_equiv flip _ _ fun ε ↦ by
        simp [flip, Function.update_of_ne (Ne.symm hij)]
    linarith

private lemma expect_sum_rademacher_zero {n : ℕ} (v : Fin n → ℝ) :
    (𝔼 ε : Fin n → ℤˣ, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) = 0 := by
  have h : (𝔼 ε : Fin n → ℤˣ, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) =
      -(𝔼 ε : Fin n → ℤˣ, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) := by
    rw [← Finset.expect_neg_distrib]
    exact Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun _ ↦ by simp [Finset.sum_neg_distrib]
  linarith

private lemma expect_abs_sum_rademacher_le_sqrt (n : ℕ) :
    (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ)|) ≤ √(n : ℝ) := by
  refine (expect_le_sqrt_expect_sq
    (fun ε : Fin n → ℤˣ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ)|)).trans_eq ?_
  have hsq : (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ)| ^ 2) = (n : ℝ) := by
    simp_rw [sq_abs, sq, Finset.sum_mul_sum]
    rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm, expect_mul_rademacher_signs]; simp
  rw [hsq]

private lemma bddAbove_rademacher_image {ι α : Type*} {n : ℕ} {S : Set ι}
    (Z : Fin n → α) (f : ι → α → ℝ) (hbdd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i)| ≤ M)
    (ε : Fin n → ℤˣ) :
    BddAbove ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) '' S) ∧
      BddAbove ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)|) '' S) := by
  choose M hM using hbdd
  let C : ℝ := ∑ i : Fin n, max (M i) 0
  have hle : ∀ w ∈ S, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)| ≤ C := fun w hw ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 : |((ε i : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [abs_mul, h1, one_mul]; exact (hM i w hw).trans (le_max_left _ _)
  exact ⟨⟨C, fun _ ⟨w, hw, h⟩ ↦ h ▸ (le_abs_self _).trans (hle w hw)⟩,
    ⟨C, fun _ ⟨w, hw, h⟩ ↦ h ▸ hle w hw⟩⟩

private lemma bdd_sub_const {ι α : Type*} {n : ℕ} {S : Set ι} {Z : Fin n → α} {f : ι → α → ℝ}
    (hbdd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i)| ≤ M) (c : ℝ) :
    ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i) - c| ≤ M := fun i ↦ by
  obtain ⟨Mi, hMi⟩ := hbdd i
  exact ⟨Mi + |c|, fun w hw ↦ (abs_sub _ _).trans (add_le_add (hMi w hw) le_rfl)⟩

/-- Subtracting a sample-independent constant $c$ inside a Rademacher supremum leaves its Rademacher
expectation unchanged since $\mathbb{E}_{\boldsymbol{\epsilon}}[\sum_i \epsilon_i c] = 0$. -/
theorem expect_sSup_rademacher_sub_const_eq {ι α : Type*} {n : ℕ} {S : Set ι}
    (hS : S.Nonempty) (Z : Fin n → α) (f : ι → α → ℝ) (c : ℝ)
    (hbdd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i)| ≤ M) :
    (𝔼 ε : Fin n → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) '' S)) =
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) '' S) := by
  have hbd_g := bdd_sub_const hbdd c
  have hshift : ∀ ε : Fin n → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) '' S) =
        sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) '' S) -
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * c := fun ε ↦ by
    have hid : ∀ w, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) =
        (∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) - ∑ i : Fin n, ((ε i : ℤ) : ℝ) * c :=
      fun _ ↦ by simp_rw [mul_sub, Finset.sum_sub_distrib]
    refine le_antisymm (csSup_le (hS.image _) ?_) (sub_le_iff_le_add.mpr (csSup_le (hS.image _) ?_))
    · rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hid w]
      exact sub_le_sub_right
        (le_csSup (bddAbove_rademacher_image Z f hbdd ε).1 (mem_image_of_mem _ hw)) _
    · rintro _ ⟨w, hw, rfl⟩; dsimp only
      have hw' : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i) =
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) +
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * c := by linarith [hid w]
      rw [hw']
      exact add_le_add
        (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ f w z - c) hbd_g ε).1
          (mem_image_of_mem _ hw)) le_rfl
  simp_rw [hshift, Finset.expect_sub_distrib, expect_sum_rademacher_zero (fun _ ↦ c), sub_zero]

/-- Shifted absolute-value removal for Rademacher suprema (`\label{lem:dabsvalremtanh}`): if
$g_w(z) = f_w(z) - c$ has nonnegative Rademacher supremum for every sign vector
$\boldsymbol{\epsilon} \in \{\pm 1\}^n$, then
$\mathbb{E}_{\boldsymbol{\epsilon}}[\sup_{w \in S} |\sum_{i=1}^n \epsilon_i f_w(Z_i)|] \le
2\,\mathbb{E}_{\boldsymbol{\epsilon}}[\sup_{w \in S} \sum_{i=1}^n \epsilon_i g_w(Z_i)] +
|c|\sqrt{n}$. -/
theorem expect_sSup_abs_rademacher_le_shifted {ι α : Type*} {n : ℕ} {S : Set ι}
    (hS : S.Nonempty) (Z : Fin n → α) (f : ι → α → ℝ) (c : ℝ)
    (hbdd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i)| ≤ M)
    (hnonneg : ∀ ε : Fin n → ℤˣ,
      0 ≤ sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) '' S)) :
    (𝔼 ε : Fin n → ℤˣ,
      sSup ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)|) '' S)) ≤
      2 * (𝔼 ε : Fin n → ℤˣ,
        sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) '' S)) +
        |c| * √(n : ℝ) := by
  let g : ι → α → ℝ := fun w z ↦ f w z - c
  have hbd_g : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |g w (Z i)| ≤ M := bdd_sub_const hbdd c
  let U (ε : Fin n → ℤˣ) : ℝ := sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g w (Z i)) '' S)
  have hcomb : ∀ ε : Fin n → ℤˣ,
      sSup ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)|) '' S) ≤
        (U ε + U (-ε)) + |c| * |∑ i : Fin n, ((ε i : ℤ) : ℝ)| := fun ε ↦ by
    have hstep1 : sSup ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)|) '' S) ≤
        sSup ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g w (Z i)|) '' S) +
          |c| * |∑ i : Fin n, ((ε i : ℤ) : ℝ)| := by
      refine csSup_le (hS.image _) ?_
      rintro _ ⟨w, hw, rfl⟩; dsimp only
      have hsplit : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) =
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * g w (Z i)) + c * ∑ i : Fin n, ((ε i : ℤ) : ℝ) := by
        simp_rw [g, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm c]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul]
        exact add_le_add
          (le_csSup (bddAbove_rademacher_image Z g hbd_g ε).2 (mem_image_of_mem _ hw)) le_rfl)
    have hstep2 : sSup ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g w (Z i)|) '' S) ≤
        U ε + U (-ε) := by
      refine csSup_le (hS.image _) ?_
      rintro _ ⟨w, hw, rfl⟩; dsimp only
      have hneg : -(∑ i : Fin n, ((ε i : ℤ) : ℝ) * g w (Z i)) =
          ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * g w (Z i) := by simp [Finset.sum_neg_distrib]
      exact abs_le'.mpr
        ⟨(le_csSup (bddAbove_rademacher_image Z g hbd_g ε).1 (mem_image_of_mem _ hw)).trans
          (le_add_of_nonneg_right (hnonneg (-ε))),
         hneg ▸ (le_csSup (bddAbove_rademacher_image Z g hbd_g (-ε)).1
           (mem_image_of_mem _ hw)).trans (le_add_of_nonneg_left (hnonneg ε))⟩
    exact hstep1.trans (add_le_add hstep2 le_rfl)
  have hexp1 := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hcomb ε
  have hneg_eq : (𝔼 ε : Fin n → ℤˣ, U (-ε)) = 𝔼 ε : Fin n → ℤˣ, U ε :=
    Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun _ ↦ rfl
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, hneg_eq, ← two_mul,
    ← Finset.mul_expect] at hexp1
  exact hexp1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (expect_abs_sum_rademacher_le_sqrt n) (abs_nonneg c)))

/-- Unshifted right-hand side form of `expect_sSup_abs_rademacher_le_shifted`
(`\label{lem:dabsvalremtanh}`), obtained via `expect_sSup_rademacher_sub_const_eq`. -/
theorem expect_sSup_abs_rademacher_le_unshifted {ι α : Type*} {n : ℕ} {S : Set ι}
    (hS : S.Nonempty) (Z : Fin n → α) (f : ι → α → ℝ) (c : ℝ)
    (hbdd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i)| ≤ M)
    (hnonneg : ∀ ε : Fin n → ℤˣ,
      0 ≤ sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (Z i) - c)) '' S)) :
    (𝔼 ε : Fin n → ℤˣ,
      sSup ((fun w ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)|) '' S)) ≤
      2 * (𝔼 ε : Fin n → ℤˣ,
        sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) '' S)) +
        |c| * √(n : ℝ) := by
  rw [← expect_sSup_rademacher_sub_const_eq hS Z f c hbdd]
  exact expect_sSup_abs_rademacher_le_shifted hS Z f c hbdd hnonneg

/-! ### 3. Linear PDE-Term Rademacher Contraction (`lem:dcontract1tanh`) -/

private lemma expect_sSup_rademacher_comp_lipschitz_le {ι α : Type*} {n : ℕ} {S : Set ι}
    (hS : S.Nonempty) (Z : Fin n → α) (f : ι → α → ℝ)
    (hbdd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |f w (Z i)| ≤ M)
    {L : ℝ} (hL : 0 ≤ L) (φ : ℝ → ℝ) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    (𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (f w (Z i))) '' S)) ≤
      L * 𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f w (Z i)) '' S) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [hS]
  choose M hM using hbdd
  let C : ℝ := ∑ j : Fin n, max (M j) 0
  have hC : ∀ g ∈ f '' S, ∀ i : Fin n, |g (Z i)| ≤ C := by
    rintro _ ⟨w, hw, rfl⟩ i
    exact (hM i w hw).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) (Finset.mem_univ i)))
  have hlt := empiricalRademacherComplexity_comp_lipschitz_le (ℱ := f '' S) (x := Z) ⟨C, hC⟩ hL φ hφ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have huniv : @Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) _ (Classical.decEq (Fin n)) _ _) =
      Finset.univ := by ext; simp
  have hscale : ∀ g : ι → α → ℝ,
      (n : ℝ) * empiricalRademacherComplexity (g '' S) Z =
        𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g w (Z i)) '' S) := by
    intro g
    rw [empiricalRademacherComplexity_def, huniv, Finset.mul_expect]
    refine Finset.expect_congr (s := Finset.univ) rfl fun ε _ ↦ ?_
    rw [Fintype.card_fin, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hn_pos.le,
      ← image_smul, ← image_comp, ← image_comp]
    congr 1; ext w; simp [Function.comp_apply, smul_eq_mul, hn_pos.ne']
  rw [show (fun g a ↦ φ (g a)) '' (f '' S) = (fun w a ↦ φ (f w a)) '' S by rw [← image_comp]; rfl]
    at hlt
  have hmul := mul_le_mul_of_nonneg_left hlt hn_pos.le
  rwa [hscale (fun w a ↦ φ (f w a)), ← mul_assoc, mul_comm (n : ℝ) L, mul_assoc, hscale f] at hmul

private lemma lipschitz_const_nonneg {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) : 0 ≤ L := by
  simpa using (abs_nonneg (φ 1 - φ 0)).trans (hφ 1 0)

private lemma inner_hiddenAct {p d : ℕ} (u : HiddenVec p) (φ : ℝ → ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (z : SpaceTimeVec d) :
    ⟪u, hiddenAct φ W z⟫ = ∑ q : Fin p, u q * φ ⟪rowVec W q, z⟫ := by
  rw [PiLp.inner_apply]; simp [mul_comm]

private lemma div_mul_sqrt_eq {B c : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) :
    (B / (n : ℝ)) * (c * √(n : ℝ)) = B * c / √(n : ℝ) := by
  have hs_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
  rw [eq_div_iff hs_ne]
  calc (B / (n : ℝ)) * (c * √(n : ℝ)) * √(n : ℝ)
      = (B / (n : ℝ)) * c * (√(n : ℝ) * √(n : ℝ)) := by ring
    _ = (B / (n : ℝ)) * c * (n : ℝ) := by rw [Real.mul_self_sqrt hn.le]
    _ = B * c := by field_simp

/-- Rademacher contraction for linear hidden-layer inner products (`\label{lem:dcontract1tanh}`):
for $L_\phi$-Lipschitz $\phi$ with $\phi(0) = c$ and $\sum_{q=1}^p |f(W)_q| \le B$ on
$\mathcal{C}$ containing $\mathbf{0}$, the empirical Rademacher complexity reduces to the linear
class over $\mathrm{RS}(\mathcal{C})$ plus $B|c| / \sqrt{N_r}$. -/
theorem pinn_linear_contraction_le {p d Nr : ℕ} (hp : 0 < p) (hNr : 0 < Nr)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)}
    (h0 : (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ 𝒞)
    (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw)
    (Z : Fin Nr → SpaceTimeVec d) (φ : ℝ → ℝ) {Lφ c B : ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|) (hφ0 : φ 0 = c)
    (f : Matrix (Fin p) (Fin (d + 1)) ℝ → HiddenVec p)
    (hf : ∀ W ∈ 𝒞, l1NormHidden (f W) ≤ B) :
    (𝔼 ε : Fin Nr → ℤˣ,
      sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr,
        ((ε i : ℤ) : ℝ) * ⟪f W, hiddenAct φ W (Z i)⟫) '' 𝒞)) ≤
      (2 * B * Lφ / (Nr : ℝ)) *
        (𝔼 ε : Fin Nr → ℤˣ,
          sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)) +
        B * |c| / √(Nr : ℝ) := by
  obtain ⟨Bw, hBw⟩ := hrow
  have h0_rs : (0 : SpaceTimeVec d) ∈ rowSpace 𝒞 := zero_mem_rowSpace hp h0
  have hS_ne : (rowSpace 𝒞).Nonempty := ⟨0, h0_rs⟩
  have hB_nn : 0 ≤ B := (l1NormHidden_nonneg (f 0)).trans (hf 0 h0)
  have hLφ_nn : 0 ≤ Lφ := lipschitz_const_nonneg hφ
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hbd_lin : ∀ i : Fin Nr, ∃ M, ∀ w ∈ rowSpace 𝒞, |⟪w, Z i⟫| ≤ M := fun i ↦
    ⟨Bw * ‖Z i‖, by
      rintro w ⟨W, hW, q, rfl⟩
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hBw W hW q) (norm_nonneg _))⟩
  have hbd_phi : ∀ i : Fin Nr, ∃ M, ∀ w ∈ rowSpace 𝒞, |φ ⟪w, Z i⟫| ≤ M := fun i ↦ by
    obtain ⟨Mi, hMi⟩ := hbd_lin i
    refine ⟨Lφ * Mi + |c|, fun w hw ↦ ?_⟩
    have hsub := hφ ⟪w, Z i⟫ 0; rw [sub_zero, hφ0] at hsub
    have htri : |φ ⟪w, Z i⟫| ≤ |φ ⟪w, Z i⟫ - c| + |c| := by
      simpa using abs_add_le (φ ⟪w, Z i⟫ - c) c
    exact htri.trans (add_le_add (hsub.trans (mul_le_mul_of_nonneg_left (hMi w hw) hLφ_nn)) le_rfl)
  have hpt : ∀ ε : Fin Nr → ℤˣ,
      sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr,
          ((ε i : ℤ) : ℝ) * ⟪f W, hiddenAct φ W (Z i)⟫) '' 𝒞) ≤
        (B / (Nr : ℝ)) *
          sSup ((fun w ↦ |∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * φ ⟪w, Z i⟫|) '' rowSpace 𝒞) := fun ε ↦ by
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨W, hW, rfl⟩; dsimp only
    let S_abs := sSup ((fun w ↦ |∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * φ ⟪w, Z i⟫|) '' rowSpace 𝒞)
    have hS_abs_nn : 0 ≤ S_abs := (abs_nonneg _).trans
      (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ φ ⟪w, z⟫) hbd_phi ε).2
        (mem_image_of_mem _ h0_rs))
    have hswap : (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪f W, hiddenAct φ W (Z i)⟫) =
        ∑ q : Fin p, f W q * ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * φ ⟪rowVec W q, Z i⟫ := by
      simp_rw [inner_hiddenAct, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_le : (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪f W, hiddenAct φ W (Z i)⟫) ≤ B * S_abs := by
      rw [hswap]
      calc ∑ q : Fin p, f W q * ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * φ ⟪rowVec W q, Z i⟫
          ≤ ∑ q : Fin p, |f W q| * S_abs := Finset.sum_le_sum fun q _ ↦ by
            refine (le_abs_self _).trans ?_; rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ φ ⟪w, z⟫) hbd_phi ε).2
                (mem_image_of_mem _ (rowVec_mem_rowSpace hW q))) (abs_nonneg _)
        _ = l1NormHidden (f W) * S_abs := by rw [l1NormHidden_def, Finset.sum_mul]
        _ ≤ B * S_abs := mul_le_mul_of_nonneg_right (hf W hW) hS_abs_nn
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNr_pos.le)).trans_eq
      (by rw [div_eq_inv_mul, mul_assoc])
  have hexp_pt := (Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε).trans_eq
    (Finset.mul_expect _ _ _).symm
  have hnonneg : ∀ ε : Fin Nr → ℤˣ,
      0 ≤ sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ ⟪w, Z i⟫ - c)) '' rowSpace 𝒞) :=
    fun ε ↦ (show (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ ⟪(0 : SpaceTimeVec d), Z i⟫ - c)) = 0 by
      simp [hφ0]).symm.le.trans
      (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ φ ⟪w, z⟫ - c)
        (bdd_sub_const (f := fun w z ↦ φ ⟪w, z⟫) hbd_phi c) ε).1 (mem_image_of_mem _ h0_rs))
  have hlem5 := expect_sSup_abs_rademacher_le_unshifted hS_ne Z (fun w z ↦ φ ⟪w, z⟫) c
    hbd_phi hnonneg
  have htal := expect_sSup_rademacher_comp_lipschitz_le hS_ne Z (fun w z ↦ ⟪w, z⟫)
    hbd_lin hLφ_nn φ hφ
  let R_lin := 𝔼 ε : Fin Nr → ℤˣ,
    sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)
  calc (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr,
          ((ε i : ℤ) : ℝ) * ⟪f W, hiddenAct φ W (Z i)⟫) '' 𝒞))
      ≤ (B / (Nr : ℝ)) * (2 * (Lφ * R_lin) + |c| * √(Nr : ℝ)) :=
        hexp_pt.trans (mul_le_mul_of_nonneg_left (by change _ ≤ Lφ * R_lin at htal; linarith)
          (div_nonneg hB_nn hNr_pos.le))
    _ = (2 * B * Lφ / (Nr : ℝ)) * R_lin + B * |c| / √(Nr : ℝ) := by
        rw [mul_add, div_mul_sqrt_eq hNr_pos]; ring

/-! ### 4. Convective Bilinear Rademacher Contraction (`lem:dcontract2`) & One-Sided Disproof -/

private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : |max (-M) (min M s)| ≤ M :=
  abs_le.mpr ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M s)⟩

private lemma abs_clamp_sub_le (M a b : ℝ) :
    |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
  have hmin : |min M a - min M b| ≤ |a - b| := by
    rcases le_total a M with ha | ha <;> rcases le_total b M with hb | hb <;>
      simp only [min_eq_right, min_eq_left, ha, hb]
    · exact le_rfl
    · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
    · simp
  let u := min M a; let v := min M b
  have hmax : |max (-M) u - max (-M) v| ≤ |u - v| := by
    rcases le_total (-M) u with hu | hu <;> rcases le_total (-M) v with hv | hv <;>
      simp only [max_eq_right, max_eq_left, hu, hv]
    · exact le_rfl
    · rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hv), abs_of_nonpos (sub_nonpos.mpr (hu.trans hv))]; linarith
    · simp
  exact hmax.trans hmin

private lemma clamp_sq_quarter_lipschitz {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) :
    |(1 / 4 : ℝ) * (max (-M) (min M a)) ^ 2 - (1 / 4 : ℝ) * (max (-M) (min M b)) ^ 2| ≤
      (M / 2) * |a - b| := by
  let ca := max (-M) (min M a); let cb := max (-M) (min M b)
  have hsum : |ca + cb| ≤ 2 * M :=
    (abs_add_le ca cb).trans (by linarith [abs_clamp_le hM a, abs_clamp_le hM b])
  have hdiff : |ca - cb| ≤ |a - b| := abs_clamp_sub_le M a b
  calc |(1 / 4 : ℝ) * ca ^ 2 - (1 / 4 : ℝ) * cb ^ 2|
      = (1 / 4 : ℝ) * (|ca + cb| * |ca - cb|) := by
        rw [show (1 / 4 : ℝ) * ca ^ 2 - (1 / 4 : ℝ) * cb ^ 2 =
          (1 / 4 : ℝ) * ((ca + cb) * (ca - cb)) by ring, abs_mul, abs_mul]; norm_num
    _ ≤ (1 / 4 : ℝ) * ((2 * M) * |a - b|) := by gcongr
    _ = (M / 2) * |a - b| := by ring

private lemma polarization_opt_bound {Bφ₁ Bφ₂ Lφ₁ Lφ₂ : ℝ}
    (hB₁ : 0 < Bφ₁) (hB₂ : 0 < Bφ₂) (hL₁ : 0 < Lφ₁) (hL₂ : 0 < Lφ₂) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = 1 ∧
      (a * Bφ₁ + b * Bφ₂) * (a * Lφ₁ + b * Lφ₂) ≤ 2 * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) := by
  let X := √(Bφ₁ * Lφ₁); let Y := √(Bφ₂ * Lφ₂)
  have hX : 0 < X := Real.sqrt_pos.mpr (mul_pos hB₁ hL₁)
  have hY : 0 < Y := Real.sqrt_pos.mpr (mul_pos hB₂ hL₂)
  have hsX : 0 < √X := Real.sqrt_pos.mpr hX
  have hsY : 0 < √Y := Real.sqrt_pos.mpr hY
  let a := √Y / √X; let b := √X / √Y
  have hab : a * b = 1 := by dsimp only [a, b]; have := hsX.ne'; have := hsY.ne'; field_simp
  refine ⟨a, b, div_pos hsY hsX, div_pos hsX hsY, hab, ?_⟩
  have hX2 : Bφ₁ * Lφ₁ = X ^ 2 := (Real.sq_sqrt (mul_pos hB₁ hL₁).le).symm
  have hY2 : Bφ₂ * Lφ₂ = Y ^ 2 := (Real.sq_sqrt (mul_pos hB₂ hL₂).le).symm
  have ha2 : a ^ 2 * (Bφ₁ * Lφ₁) = X * Y := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt hY.le, Real.sq_sqrt hX.le, hX2]
    have := hX.ne'; field_simp
  have hb2 : b ^ 2 * (Bφ₂ * Lφ₂) = X * Y := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hY.le, hY2]
    have := hY.ne'; field_simp
  have hexpand : (a * Bφ₁ + b * Bφ₂) * (a * Lφ₁ + b * Lφ₂) =
      (a ^ 2 * (Bφ₁ * Lφ₁) + b ^ 2 * (Bφ₂ * Lφ₂)) + (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) := by
    calc (a * Bφ₁ + b * Bφ₂) * (a * Lφ₁ + b * Lφ₂)
        = a ^ 2 * (Bφ₁ * Lφ₁) + b ^ 2 * (Bφ₂ * Lφ₂) + (a * b) * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) := by ring
      _ = _ := by rw [hab, one_mul]
  have hXY_eq : X * Y = √(Bφ₁ * Lφ₂) * √(Bφ₂ * Lφ₁) := by
    dsimp only [X, Y]; rw [← Real.sqrt_mul (mul_pos hB₁ hL₁).le,
      ← Real.sqrt_mul (mul_pos hB₁ hL₂).le]; congr 1; ring
  have hamgm : 2 * (X * Y) ≤ Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁ := by
    rw [hXY_eq]
    nlinarith [Real.sq_sqrt (mul_pos hB₁ hL₂).le, Real.sq_sqrt (mul_pos hB₂ hL₁).le,
      sq_nonneg (√(Bφ₁ * Lφ₂) - √(Bφ₂ * Lφ₁))]
  linarith [hexpand, ha2, hb2, hamgm]

private lemma bilinear_rademacher_contraction_pos {d Nr : ℕ} {S : Set (SpaceTimeVec d)}
    (h0_rs : (0 : SpaceTimeVec d) ∈ S) {Bw : ℝ} (hw : ∀ w ∈ S, ‖w‖ ≤ Bw)
    (Z : Fin Nr → SpaceTimeVec d) (φ₁ φ₂ : ℝ → ℝ) {Lφ₁ Lφ₂ Bφ₁ Bφ₂ : ℝ}
    (hB₁_pos : 0 < Bφ₁) (hB₂_pos : 0 < Bφ₂) (hL₁_pos : 0 < Lφ₁) (hL₂_pos : 0 < Lφ₂)
    (hφ₁ : ∀ x y, |φ₁ x - φ₁ y| ≤ Lφ₁ * |x - y|)
    (hφ₂ : ∀ x y, |φ₂ x - φ₂ y| ≤ Lφ₂ * |x - y|)
    (hBφ₁ : ∀ x, |φ₁ x| ≤ Bφ₁) (hBφ₂ : ∀ x, |φ₂ x| ≤ Bφ₂) :
    (𝔼 ε : Fin Nr → ℤˣ,
      sSup ((fun p : SpaceTimeVec d × SpaceTimeVec d ↦
        ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ₁ ⟪p.1, Z i⟫ * φ₂ ⟪p.2, Z i⟫)) '' (S ×ˢ S))) ≤
      2 * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) *
        (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S)) := by
  have hS_ne : S.Nonempty := ⟨0, h0_rs⟩
  have hSS_ne : (S ×ˢ S).Nonempty := hS_ne.prod hS_ne
  have hbd_lin : ∀ i : Fin Nr, ∃ M, ∀ w ∈ S, |⟪w, Z i⟫| ≤ M := fun i ↦
    ⟨Bw * ‖Z i‖, fun w hws ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hw w hws) (norm_nonneg _))⟩
  let R_lin : ℝ :=
    𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S)
  have hR_nn : 0 ≤ R_lin := Finset.expect_nonneg fun ε _ ↦
    (show (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪(0 : SpaceTimeVec d), Z i⟫) = 0 by simp).symm.le.trans
      (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ ⟪w, z⟫) hbd_lin ε).1
        (mem_image_of_mem _ h0_rs))
  obtain ⟨α, β, hα, hβ, hαβ, hopt⟩ := polarization_opt_bound hB₁_pos hB₂_pos hL₁_pos hL₂_pos
  let M : ℝ := α * Bφ₁ + β * Bφ₂
  have hM_nn : 0 ≤ M := by positivity
  let sqC (s : ℝ) : ℝ := (1 / 4 : ℝ) * (max (-M) (min M s)) ^ 2
  let gSgn (sgn : ℝ) (p : SpaceTimeVec d × SpaceTimeVec d) (z : SpaceTimeVec d) : ℝ :=
    α * φ₁ ⟪p.1, z⟫ + sgn * (β * φ₂ ⟪p.2, z⟫)
  have hgSgn_le : ∀ {sgn : ℝ}, |sgn| = 1 → ∀ p z, |gSgn sgn p z| ≤ M := fun hsgn p z ↦ by
    dsimp only [gSgn, M]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ]
    exact add_le_add (mul_le_mul_of_nonneg_left (hBφ₁ _) hα.le)
      (mul_le_mul_of_nonneg_left (hBφ₂ _) hβ.le)
  have hclamp_eq : ∀ {s : ℝ}, |s| ≤ M → max (-M) (min M s) = s := fun hs ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp hs; rw [min_eq_right h2, max_eq_right h1]
  have hpol : ∀ p z, φ₁ ⟪p.1, z⟫ * φ₂ ⟪p.2, z⟫ = sqC (gSgn 1 p z) - sqC (gSgn (-1) p z) :=
    fun p z ↦ by
      dsimp only [sqC]
      rw [hclamp_eq (hgSgn_le (by norm_num) p z), hclamp_eq (hgSgn_le (by norm_num) p z)]
      dsimp only [gSgn]
      calc φ₁ ⟪p.1, z⟫ * φ₂ ⟪p.2, z⟫
          = (α * β) * (φ₁ ⟪p.1, z⟫ * φ₂ ⟪p.2, z⟫) := by rw [hαβ, one_mul]
        _ = _ := by ring
  have hsqC_bd : ∀ s, |sqC s| ≤ (1 / 4 : ℝ) * M ^ 2 := fun s ↦ by
    dsimp only [sqC]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_sq, ← sq_abs (max _ _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le hM_nn s) 2) (by norm_num)
  have hsplit_sup : ∀ ε : Fin Nr → ℤˣ,
      sSup ((fun p : SpaceTimeVec d × SpaceTimeVec d ↦
          ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ₁ ⟪p.1, Z i⟫ * φ₂ ⟪p.2, Z i⟫)) '' (S ×ˢ S)) ≤
        sSup ((fun p ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * sqC (gSgn 1 p (Z i))) '' (S ×ˢ S)) +
          sSup ((fun p ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (-sqC (gSgn (-1) p (Z i)))) ''
            (S ×ˢ S)) := fun ε ↦ by
    refine csSup_le (hSS_ne.image _) ?_
    rintro _ ⟨p, hp_mem, rfl⟩; dsimp only
    rw [show (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ₁ ⟪p.1, Z i⟫ * φ₂ ⟪p.2, Z i⟫)) =
        (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * sqC (gSgn 1 p (Z i))) +
          ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (-sqC (gSgn (-1) p (Z i))) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpol p (Z i)]; ring]
    exact add_le_add
      (le_csSup (bddAbove_rademacher_image Z (fun p z ↦ sqC (gSgn 1 p z))
        (fun _ ↦ ⟨(1 / 4 : ℝ) * M ^ 2, fun _ _ ↦ hsqC_bd _⟩) ε).1 (mem_image_of_mem _ hp_mem))
      (le_csSup (bddAbove_rademacher_image Z (fun p z ↦ -sqC (gSgn (-1) p z))
        (fun _ ↦ ⟨(1 / 4 : ℝ) * M ^ 2, fun _ _ ↦ (abs_neg _).trans_le (hsqC_bd _)⟩) ε).1
        (mem_image_of_mem _ hp_mem))
  have hcontr_plus := expect_sSup_rademacher_comp_lipschitz_le hSS_ne Z (gSgn 1)
    (fun i ↦ ⟨M, fun p _ ↦ hgSgn_le (by norm_num) p (Z i)⟩) (div_nonneg hM_nn zero_le_two) sqC
    (clamp_sq_quarter_lipschitz hM_nn)
  have hcontr_minus := expect_sSup_rademacher_comp_lipschitz_le hSS_ne Z (gSgn (-1))
    (fun i ↦ ⟨M, fun p _ ↦ hgSgn_le (by norm_num) p (Z i)⟩) (div_nonneg hM_nn zero_le_two)
    (fun s ↦ -sqC s)
    (fun a b ↦ by rw [neg_sub_neg, abs_sub_comm]; exact clamp_sq_quarter_lipschitz hM_nn a b)
  have hsgn_le : ∀ {sgn : ℝ}, |sgn| = 1 → (𝔼 ε : Fin Nr → ℤˣ,
      sSup ((fun p ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * gSgn sgn p (Z i)) '' (S ×ˢ S))) ≤
      (α * Lφ₁ + β * Lφ₂) * R_lin := fun {sgn} hsgn ↦ by
    have hpt_prod : ∀ ε : Fin Nr → ℤˣ,
        sSup ((fun p ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * gSgn sgn p (Z i)) '' (S ×ˢ S)) ≤
          sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (α * φ₁ ⟪w, Z i⟫)) '' S) +
            sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (sgn * (β * φ₂ ⟪w, Z i⟫))) '' S) :=
      fun ε ↦ by
        refine csSup_le (hSS_ne.image _) ?_
        rintro _ ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩; dsimp only [gSgn]
        simp_rw [mul_add, Finset.sum_add_distrib]
        exact add_le_add
          (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ α * φ₁ ⟪w, z⟫)
            (fun _ ↦ ⟨α * Bφ₁, fun _ _ ↦ by
              rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left (hBφ₁ _) hα.le⟩) ε).1
            (mem_image_of_mem _ hw₁))
          (le_csSup (bddAbove_rademacher_image Z (fun w z ↦ sgn * (β * φ₂ ⟪w, z⟫))
            (fun _ ↦ ⟨β * Bφ₂, fun _ _ ↦ by
              rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hβ]
              exact mul_le_mul_of_nonneg_left (hBφ₂ _) hβ.le⟩) ε).1 (mem_image_of_mem _ hw₂))
    have hc₁ := expect_sSup_rademacher_comp_lipschitz_le hS_ne Z (fun w z ↦ ⟪w, z⟫) hbd_lin
      (mul_nonneg hα.le hL₁_pos.le) (fun x ↦ α * φ₁ x) fun a b ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos hα, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hφ₁ a b) hα.le
    have hc₂ := expect_sSup_rademacher_comp_lipschitz_le hS_ne Z (fun w z ↦ ⟪w, z⟫) hbd_lin
      (mul_nonneg hβ.le hL₂_pos.le) (fun x ↦ sgn * (β * φ₂ x)) fun a b ↦ by
        rw [show sgn * (β * φ₂ a) - sgn * (β * φ₂ b) = sgn * (β * (φ₂ a - φ₂ b)) by ring,
          abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hβ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hφ₂ a b) hβ.le
    have hexp := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt_prod ε
    rw [Finset.expect_add_distrib] at hexp
    change _ ≤ (α * Lφ₁) * R_lin at hc₁; change _ ≤ (β * Lφ₂) * R_lin at hc₂; linarith
  have hexp_split := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hsplit_sup ε
  rw [Finset.expect_add_distrib] at hexp_split
  have hcomb : (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun p : SpaceTimeVec d × SpaceTimeVec d ↦
      ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ₁ ⟪p.1, Z i⟫ * φ₂ ⟪p.2, Z i⟫)) '' (S ×ˢ S))) ≤
      M * (α * Lφ₁ + β * Lφ₂) * R_lin := by
    have h1 := mul_le_mul_of_nonneg_left (hsgn_le (sgn := 1) (by norm_num))
      (div_nonneg hM_nn zero_le_two)
    have h2 := mul_le_mul_of_nonneg_left (hsgn_le (sgn := -1) (by norm_num))
      (div_nonneg hM_nn zero_le_two)
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hopt hR_nn)

private lemma bilinear_rademacher_contraction_le {d Nr : ℕ} {S : Set (SpaceTimeVec d)}
    (h0_rs : (0 : SpaceTimeVec d) ∈ S) {Bw : ℝ} (hw : ∀ w ∈ S, ‖w‖ ≤ Bw)
    (Z : Fin Nr → SpaceTimeVec d) (φ₁ φ₂ : ℝ → ℝ) {Lφ₁ Lφ₂ Bφ₁ Bφ₂ : ℝ}
    (hφ₁ : ∀ x y, |φ₁ x - φ₁ y| ≤ Lφ₁ * |x - y|) (hφ₂ : ∀ x y, |φ₂ x - φ₂ y| ≤ Lφ₂ * |x - y|)
    (hBφ₁ : ∀ x, |φ₁ x| ≤ Bφ₁) (hBφ₂ : ∀ x, |φ₂ x| ≤ Bφ₂) :
    (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun p : SpaceTimeVec d × SpaceTimeVec d ↦
      ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ₁ ⟪p.1, Z i⟫ * φ₂ ⟪p.2, Z i⟫)) '' (S ×ˢ S))) ≤
      2 * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) *
        (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S)) := by
  have hB₁_nn : 0 ≤ Bφ₁ := (abs_nonneg _).trans (hBφ₁ 0)
  have hB₂_nn : 0 ≤ Bφ₂ := (abs_nonneg _).trans (hBφ₂ 0)
  have hL₁_nn : 0 ≤ Lφ₁ := lipschitz_const_nonneg hφ₁
  have hL₂_nn : 0 ≤ Lφ₂ := lipschitz_const_nonneg hφ₂
  let seq (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let R_lin := 𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S)
  have hstep : ∀ k : ℕ, (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun p : SpaceTimeVec d × SpaceTimeVec d ↦
        ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (φ₁ ⟪p.1, Z i⟫ * φ₂ ⟪p.2, Z i⟫)) '' (S ×ˢ S))) ≤
      2 * ((Bφ₁ + seq k) * (Lφ₂ + seq k) + (Bφ₂ + seq k) * (Lφ₁ + seq k)) * R_lin := fun k ↦ by
    have hk_pos : 0 < seq k := by dsimp only [seq]; positivity
    exact bilinear_rademacher_contraction_pos h0_rs hw Z φ₁ φ₂
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun x y ↦ (hφ₁ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
      (fun x y ↦ (hφ₂ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
      (fun x ↦ (hBφ₁ x).trans (by linarith)) (fun x ↦ (hBφ₂ x).trans (by linarith))
  have h0_add : ∀ c : ℝ, Tendsto (fun k ↦ c + seq k) atTop (𝓝 c) :=
    fun c ↦ by simpa using tendsto_const_nhds.add hseq_tend
  exact ge_of_tendsto ((tendsto_const_nhds.mul (((h0_add Bφ₁).mul (h0_add Lφ₂)).add
    ((h0_add Bφ₂).mul (h0_add Lφ₁)))).mul tendsto_const_nhds) (Eventually.of_forall hstep)

/-- Symmetric polarization bilinear Rademacher contraction for the nonlinear convective
Navier–Stokes component (`\label{lem:dcontract2}`), avoiding any asymmetric origin slack term
beyond $B |k| / \sqrt{N_r}$. -/
theorem pinn_convective_contraction_sharp_le {p d m_dim Nr : ℕ} (hp : 0 < p) (hNr : 0 < Nr)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)} (h0 : (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ 𝒞)
    (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw)
    (Z : Fin Nr → SpaceTimeVec d) (φ₁ φ₂ : ℝ → ℝ) {Lφ₁ Lφ₂ Bφ₁ Bφ₂ k B : ℝ}
    (hφ₁ : ∀ x y, |φ₁ x - φ₁ y| ≤ Lφ₁ * |x - y|) (hφ₂ : ∀ x y, |φ₂ x - φ₂ y| ≤ Lφ₂ * |x - y|)
    (hk : φ₁ 0 * φ₂ 0 = k) (hBφ₁ : ∀ x, |φ₁ x| ≤ Bφ₁) (hBφ₂ : ∀ x, |φ₂ x| ≤ Bφ₂)
    (f : Fin m_dim → Matrix (Fin p) (Fin (d + 1)) ℝ → HiddenVec p) (a : Fin m_dim → HiddenVec p)
    (hf : ∀ W ∈ 𝒞, (∑ m : Fin m_dim, ∑ q₁ : Fin p, ∑ q₂ : Fin p, |f m W q₁| * |a m q₂|) ≤ B) :
    (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr, ∑ m : Fin m_dim,
      ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) '' 𝒞)) ≤
      (4 * B * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) / (Nr : ℝ)) *
        (𝔼 ε : Fin Nr → ℤˣ,
          sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)) +
        B * |k| / √(Nr : ℝ) := by
  obtain ⟨Bw, hBw⟩ := hrow; let S := rowSpace 𝒞
  have h0_rs : (0 : SpaceTimeVec d) ∈ S := zero_mem_rowSpace hp h0
  have hSS_ne : (S ×ˢ S).Nonempty := ⟨(0, 0), ⟨h0_rs, h0_rs⟩⟩
  have hB_nn : 0 ≤ B :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hf 0 h0)
  have hB₁_nn : 0 ≤ Bφ₁ := (abs_nonneg _).trans (hBφ₁ 0)
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  let ψ (r : SpaceTimeVec d × SpaceTimeVec d) (z : SpaceTimeVec d) : ℝ := φ₁ ⟪r.1, z⟫ * φ₂ ⟪r.2, z⟫
  have hbd_psi : ∀ i : Fin Nr, ∃ M, ∀ r ∈ S ×ˢ S, |ψ r (Z i)| ≤ M := fun _ ↦
    ⟨Bφ₁ * Bφ₂, fun _ _ ↦ by
      dsimp only [ψ]; rw [abs_mul]; exact mul_le_mul (hBφ₁ _) (hBφ₂ _) (abs_nonneg _) hB₁_nn⟩
  have hpt : ∀ ε : Fin Nr → ℤˣ, sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr, ∑ m : Fin m_dim,
        ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) '' 𝒞) ≤
      (B / (Nr : ℝ)) *
        sSup ((fun r ↦ |∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ψ r (Z i)|) '' (S ×ˢ S)) := fun ε ↦ by
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨W, hW, rfl⟩; dsimp only
    let S_abs := sSup ((fun r ↦ |∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ψ r (Z i)|) '' (S ×ˢ S))
    have hS_abs_nn : 0 ≤ S_abs := (abs_nonneg _).trans
      (le_csSup (bddAbove_rademacher_image Z ψ hbd_psi ε).2
        (mem_image_of_mem _ (⟨h0_rs, h0_rs⟩ : (0, 0) ∈ S ×ˢ S)))
    have hswap : (∑ i : Fin Nr, ∑ m : Fin m_dim,
          ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) =
        ∑ m : Fin m_dim, ∑ q₁ : Fin p, ∑ q₂ : Fin p, (f m W q₁ * a m q₂) *
          ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ψ (rowVec W q₁, rowVec W q₂) (Z i) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : ∀ i : Fin Nr,
          ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫ =
            ∑ q₁ : Fin p, ∑ q₂ : Fin p, (f m W q₁ * a m q₂) *
              (((ε i : ℤ) : ℝ) * ψ (rowVec W q₁, rowVec W q₂) (Z i)) := fun i ↦ by
        rw [inner_hiddenAct (f m W), inner_hiddenAct (a m), mul_assoc, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q₂ _ ↦ by dsimp only [ψ]; ring
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₂ _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum_le : (∑ i : Fin Nr, ∑ m : Fin m_dim,
          ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) ≤
        B * S_abs := by
      rw [hswap]
      calc ∑ m : Fin m_dim, ∑ q₁ : Fin p, ∑ q₂ : Fin p, (f m W q₁ * a m q₂) *
              ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ψ (rowVec W q₁, rowVec W q₂) (Z i)
          ≤ ∑ m : Fin m_dim, ∑ q₁ : Fin p, ∑ q₂ : Fin p, (|f m W q₁| * |a m q₂|) * S_abs :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun q₁ _ ↦
              Finset.sum_le_sum fun q₂ _ ↦ by
                refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (le_csSup (bddAbove_rademacher_image Z ψ hbd_psi ε).2
                    (mem_image_of_mem _ ⟨rowVec_mem_rowSpace hW q₁, rowVec_mem_rowSpace hW q₂⟩))
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (∑ m : Fin m_dim, ∑ q₁ : Fin p, ∑ q₂ : Fin p, |f m W q₁| * |a m q₂|) * S_abs := by
              simp_rw [← Finset.sum_mul]
        _ ≤ B * S_abs := mul_le_mul_of_nonneg_right (hf W hW) hS_abs_nn
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNr_pos.le)).trans_eq
      (by rw [div_eq_inv_mul, mul_assoc])
  have hexp_pt := (Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε).trans_eq
    (Finset.mul_expect _ _ _).symm
  have hnonneg : ∀ ε : Fin Nr → ℤˣ,
      0 ≤ sSup ((fun r ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (ψ r (Z i) - k)) '' (S ×ˢ S)) :=
    fun ε ↦ (show (∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * (ψ (0, 0) (Z i) - k)) = 0 by
      simp [ψ, hk]).symm.le.trans
      (le_csSup (bddAbove_rademacher_image Z (fun r z ↦ ψ r z - k)
        (bdd_sub_const hbd_psi k) ε).1 (mem_image_of_mem _ (⟨h0_rs, h0_rs⟩ : (0, 0) ∈ S ×ˢ S)))
  have hlem5 := expect_sSup_abs_rademacher_le_unshifted hSS_ne Z ψ k hbd_psi hnonneg
  have hbilin := bilinear_rademacher_contraction_le h0_rs
    (by rintro w ⟨W, hW, q, rfl⟩; exact hBw W hW q) Z φ₁ φ₂ hφ₁ hφ₂ hBφ₁ hBφ₂
  let R_lin := 𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S)
  calc (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr, ∑ m : Fin m_dim,
          ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) '' 𝒞))
      ≤ (B / (Nr : ℝ)) * (2 * (2 * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) * R_lin) + |k| * √(Nr : ℝ)) :=
        hexp_pt.trans (mul_le_mul_of_nonneg_left
          (by change _ ≤ 2 * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) * R_lin at hbilin; linarith)
          (div_nonneg hB_nn hNr_pos.le))
    _ = (4 * B * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) / (Nr : ℝ)) * R_lin + B * |k| / √(Nr : ℝ) := by
        rw [mul_add, div_mul_sqrt_eq hNr_pos]; ring

/-- Repaired bilinear Rademacher contraction for the nonlinear convective Navier–Stokes component
(`\label{lem:dcontract2}`) under two-sided uniform bounds $|\phi_1(x)| \le B_{\phi_1}$ and
$|\phi_2(x)| \le B_{\phi_2}$. -/
theorem pinn_convective_contraction_le {p d m_dim Nr : ℕ} (hp : 0 < p) (hNr : 0 < Nr)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)} (h0 : (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ 𝒞)
    (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw)
    (Z : Fin Nr → SpaceTimeVec d) (φ₁ φ₂ : ℝ → ℝ) {Lφ₁ Lφ₂ Bφ₁ Bφ₂ k B : ℝ}
    (hφ₁ : ∀ x y, |φ₁ x - φ₁ y| ≤ Lφ₁ * |x - y|) (hφ₂ : ∀ x y, |φ₂ x - φ₂ y| ≤ Lφ₂ * |x - y|)
    (hk : φ₁ 0 * φ₂ 0 = k) (hBφ₁ : ∀ x, |φ₁ x| ≤ Bφ₁) (hBφ₂ : ∀ x, |φ₂ x| ≤ Bφ₂)
    (f : Fin m_dim → Matrix (Fin p) (Fin (d + 1)) ℝ → HiddenVec p) (a : Fin m_dim → HiddenVec p)
    (hf : ∀ W ∈ 𝒞, (∑ m : Fin m_dim, ∑ q₁ : Fin p, ∑ q₂ : Fin p, |f m W q₁| * |a m q₂|) ≤ B) :
    (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun W ↦ (Nr : ℝ)⁻¹ * ∑ i : Fin Nr, ∑ m : Fin m_dim,
      ((ε i : ℤ) : ℝ) * ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) '' 𝒞)) ≤
      (4 * B * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) / (Nr : ℝ)) *
        (𝔼 ε : Fin Nr → ℤˣ,
          sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)) +
        B * (2 * Bφ₂ * |φ₁ 0| + |k|) / √(Nr : ℝ) := by
  have hB_nn : 0 ≤ B :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hf 0 h0)
  have hB₂_nn : 0 ≤ Bφ₂ := (abs_nonneg _).trans (hBφ₂ 0)
  have hextra : 0 ≤ B * (2 * Bφ₂ * |φ₁ 0|) / √(Nr : ℝ) := by positivity
  refine (pinn_convective_contraction_sharp_le hp hNr h0 hrow Z φ₁ φ₂ hφ₁ hφ₂ hk hBφ₁ hBφ₂ f a
    hf).trans ?_
  have : B * (2 * Bφ₂ * |φ₁ 0| + |k|) / √(Nr : ℝ) =
      B * (2 * Bφ₂ * |φ₁ 0|) / √(Nr : ℝ) + B * |k| / √(Nr : ℝ) := by ring
  linarith

/-- Genuine-carrier counterexample on `weightClass` ($d = 1, p = 1, N_r = 1$) refuting the
literal one-sided upper-bound hypothesis $\phi_1 \le B_{\phi_1}, \phi_2 \le B_{\phi_2}$ in
`\label{lem:dcontract2}`: with $\phi_1 = \tanh$ ($B_{\phi_1} = 1, L_{\phi_1} = 1$) and
$\phi_2 \equiv -100$ ($B_{\phi_2} = 0, L_{\phi_2} = 0$), every literal hypothesis holds (with rows
bounded by $\sqrt{2}$), yet the right-hand side equals $0$ while the left-hand side is strictly
positive. -/
theorem counterexample_dcontract2_oneSided :
    ∃ (A₁ : Matrix (Fin 1) (Fin 1) ℝ) (a₂ : HiddenVec 1) (Z : Fin 1 → SpaceTimeVec 1)
      (φ₁ φ₂ : ℝ → ℝ) (Lφ₁ Lφ₂ Bφ₁ Bφ₂ k : ℝ),
      (0 : Matrix (Fin 1) (Fin (1 + 1)) ℝ) ∈ weightClass A₁ a₂ 1 1 0 1 1 ∧
      (∀ W ∈ weightClass A₁ a₂ 1 1 0 1 1, ∀ q : Fin 1, ‖rowVec W q‖ ≤ √2) ∧
      (∀ x y, |φ₁ x - φ₁ y| ≤ Lφ₁ * |x - y|) ∧ (∀ x y, |φ₂ x - φ₂ y| ≤ Lφ₂ * |x - y|) ∧
      φ₁ 0 * φ₂ 0 = k ∧ 0 ≤ Bφ₁ ∧ (∀ x, φ₁ x ≤ Bφ₁) ∧ (∀ x, |φ₁ x| ≤ Bφ₁) ∧
      0 ≤ Bφ₂ ∧ (∀ x, φ₂ x ≤ Bφ₂) ∧
      (∀ W ∈ weightClass A₁ a₂ 1 1 0 1 1,
        (∑ m : Fin 1, ∑ q₁ : Fin 1, ∑ q₂ : Fin 1, |weightFun2 A₁ W m q₁| * |velRow A₁ m q₂|) ≤ 1) ∧
      (4 * 1 * (Bφ₁ * Lφ₂ + Bφ₂ * Lφ₁) / (1 : ℝ)) *
          (𝔼 ε : Fin 1 → ℤˣ, sSup ((fun w ↦ ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) ''
            rowSpace (weightClass A₁ a₂ 1 1 0 1 1))) +
        1 * (2 * Bφ₂ * |φ₁ 0| + |k|) / √(1 : ℝ) = 0 ∧
      0 < (𝔼 ε : Fin 1 → ℤˣ, sSup ((fun W ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, ∑ m : Fin 1,
        ((ε i : ℤ) : ℝ) * ⟪weightFun2 A₁ W m, hiddenAct φ₁ W (Z i)⟫ *
          ⟪velRow A₁ m, hiddenAct φ₂ W (Z i)⟫) '' weightClass A₁ a₂ 1 1 0 1 1)) := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let a₂ : HiddenVec 1 := 0
  let x₁ : SpacePoint 1 := WithLp.toLp 2 ![1]
  let Z : Fin 1 → SpaceTimeVec 1 := fun _ ↦ toSpaceTime x₁ 0
  let φ₁ : ℝ → ℝ := Real.tanh; let φ₂ : ℝ → ℝ := fun _ ↦ -100
  let 𝒞 := weightClass A₁ a₂ 1 1 0 1 1
  have hw1 : ∀ W : Matrix (Fin 1) (Fin 2) ℝ,
      weightFun1 A₁ W = hadamard (velRowSum A₁) (timeWeightCol W) := fun _ ↦ rfl
  have hw2 : ∀ (W : Matrix (Fin 1) (Fin 2) ℝ) m,
      weightFun2 A₁ W m = hadamard (velRowSum A₁) (spatialWeightCol W m) := fun _ _ ↦ rfl
  have hw3 : ∀ W : Matrix (Fin 1) (Fin 2) ℝ,
      weightFun3 a₂ W = hadamard a₂ (spatialWeightSum W) := fun _ ↦ rfl
  have hw4 : ∀ W : Matrix (Fin 1) (Fin 2) ℝ, weightFun4 A₁ W =
      ∑ m : Fin 1, hadamard (hadamard (velRowSum A₁) (spatialWeightCol W m))
        (spatialWeightCol W m) := fun _ ↦ rfl
  have hw5 : ∀ W : Matrix (Fin 1) (Fin 2) ℝ,
      weightFun5 A₁ W = ∑ m : Fin 1, hadamard (velRow A₁ m) (spatialWeightCol W m) := fun _ ↦ rfl
  have h0_mem : (0 : Matrix (Fin 1) (Fin 2) ℝ) ∈ 𝒞 :=
    zero_mem_weightClass A₁ a₂ zero_le_one zero_le_one le_rfl zero_le_one zero_le_one
  have hW_coords : ∀ W ∈ 𝒞, |W 0 0| ≤ 1 ∧ |W 0 1| ≤ 1 := fun W hW ↦ by
    obtain ⟨hf1, _, _, _, hf5⟩ := mem_weightClass_iff.mp hW
    rw [hw1] at hf1; rw [hw5] at hf5
    exact ⟨by simpa [l1NormHidden_def, A₁] using hf5,
      by simpa [l1NormHidden_def, A₁, Fin.last] using hf1⟩
  have hrow_le : ∀ W ∈ 𝒞, ∀ q : Fin 1, ‖rowVec W q‖ ≤ √2 := fun W hW q ↦ by
    rw [Fin.eq_zero q]; obtain ⟨hx, ht⟩ := hW_coords W hW; refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [rowVec_apply, Real.norm_eq_abs, sq_abs]
    have hx2 : W 0 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (W 0 0)]
    have ht2 : W 0 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (W 0 1)]
    linarith
  have hphi1_zero : φ₁ 0 = 0 := by simp [φ₁]
  refine ⟨A₁, a₂, Z, φ₁, φ₂, 1, 0, 1, 0, 0, h0_mem, hrow_le,
    abs_tanh_sub_le, fun _ _ ↦ by simp [φ₂], by simp [hphi1_zero],
    zero_le_one, fun x ↦ (le_abs_self _).trans (abs_tanh_le_one x), abs_tanh_le_one,
    le_rfl, fun _ ↦ by norm_num [φ₂],
    fun W hW ↦ by simpa [velRow_apply] using (mem_weightClass_iff.mp hW).2.1,
    by simp [hphi1_zero], ?_⟩
  let W₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hW₁_mem : W₁ ∈ 𝒞 := by
    rw [mem_weightClass_iff, hw1, hw3, hw4, hw5]; simp_rw [hw2]
    simp [W₁, A₁, a₂, l1NormHidden_def, Fin.last]
  let term (ε : Fin 1 → ℤˣ) (W : Matrix (Fin 1) (Fin 2) ℝ) : ℝ :=
    (1 : ℝ)⁻¹ * ∑ i : Fin 1, ∑ m : Fin 1,
      ((ε i : ℤ) : ℝ) * ⟪weightFun2 A₁ W m, hiddenAct φ₁ W (Z i)⟫ *
        ⟪velRow A₁ m, hiddenAct φ₂ W (Z i)⟫
  have hterm_simp : ∀ (ε : Fin 1 → ℤˣ) (W : Matrix (Fin 1) (Fin 2) ℝ),
      term ε W = ((ε 0 : ℤ) : ℝ) * (-100 * W 0 0 * Real.tanh (W 0 0)) := fun ε W ↦ by
    have hz : ⟪rowVec W 0, Z 0⟫ = W 0 0 := by simp [Z, x₁, inner_toSpaceTime]
    dsimp only [term]; simp_rw [inner_hiddenAct, hw2]
    simp only [Fin.sum_univ_one, inv_one, one_mul, hz, velRowSum_apply, hadamard_apply,
      velRow_apply, spatialWeightCol_apply, Fin.castSucc_zero, A₁, Matrix.one_apply_eq, φ₁, φ₂]
    ring
  have hbd : ∀ ε : Fin 1 → ℤˣ, BddAbove (term ε '' 𝒞) := fun ε ↦ ⟨100, by
    rintro _ ⟨W, hW, rfl⟩; rw [hterm_simp]; refine (le_abs_self _).trans ?_
    have hx := (hW_coords W hW).1; have htanh := abs_tanh_le_one (W 0 0)
    rw [abs_mul, abs_zunit, one_mul, show |-100 * W 0 0 * Real.tanh (W 0 0)| =
      100 * |W 0 0| * |Real.tanh (W 0 0)| by rw [abs_mul, abs_mul]; norm_num]
    nlinarith [abs_nonneg (W 0 0), abs_nonneg (Real.tanh (W 0 0))]⟩
  let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
  rw [← Fintype.expect_equiv e (fun u ↦ sSup (term (e u) '' 𝒞)) _ (fun _ ↦ rfl),
    Fintype.expect_eq_sum_div_card, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide), show Fintype.card ℤˣ = 2 by decide]
  have hsup_pos : 0 ≤ sSup (term (e 1) '' 𝒞) :=
    (show term (e 1) 0 = 0 by simp [hterm_simp]).symm.le.trans
      (le_csSup (hbd (e 1)) (mem_image_of_mem _ h0_mem))
  have hsup_neg : 100 * Real.tanh 1 ≤ sSup (term (e (-1)) '' 𝒞) :=
    (show term (e (-1)) W₁ = 100 * Real.tanh 1 by
      rw [hterm_simp, show (e (-1)) 0 = -1 from rfl]; simp [W₁]).symm.le.trans
      (le_csSup (hbd (e (-1))) (mem_image_of_mem _ hW₁_mem))
  have ht1 := tanh_one_pos; push_cast; linarith

/-! ### 5. Linear Rademacher Complexity Bounds (`Sections/NSMainProof.tex:216–223, 259–266`) -/

private lemma expect_norm_sum_rademacher_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (Z : Fin n → E) :
    (𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • Z i‖) ≤ √(∑ i : Fin n, ‖Z i‖ ^ 2) := by
  refine (expect_le_sqrt_expect_sq
    (fun ε : Fin n → ℤˣ ↦ ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • Z i‖)).trans_eq ?_
  congr 1
  have hnorm_sq : ∀ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • Z i‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪Z i, Z j⟫ := fun ε ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hnorm_sq]; rw [Finset.expect_sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.expect_sum_comm]; simp_rw [← Finset.expect_mul, expect_mul_rademacher_signs]; simp

/-- Empirical Rademacher complexity bound for Euclidean linear predictors (`NSMainProof.tex:218`,
`261`): for nonempty $S \subseteq \mathbb{R}^{d+1}$ bounded in $L^2$ norm by $B_{\bm{w}} \ge 0$,
$\mathbb{E}_{\boldsymbol{\epsilon}}[\sup_{\bm{w} \in S} \sum_{i=1}^n \epsilon_i \langle \bm{w},
\bm{Z}_i \rangle] \le B_{\bm{w}} \sqrt{\sum_{i=1}^n \|\bm{Z}_i\|_2^2}$. -/
theorem expect_sSup_linear_rademacher_le {d n : ℕ} {S : Set (SpaceTimeVec d)}
    (hS : S.Nonempty) {Bw : ℝ} (hBw : 0 ≤ Bw) (hw : ∀ w ∈ S, ‖w‖ ≤ Bw)
    (Z : Fin n → SpaceTimeVec d) :
    (𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S)) ≤
      Bw * √(∑ i : Fin n, ‖Z i‖ ^ 2) := by
  have hpt : ∀ ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S) ≤
      Bw * ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • Z i‖ := fun ε ↦ by
    refine csSup_le (hS.image _) ?_; rintro _ ⟨w, hws, rfl⟩; dsimp only
    rw [show (∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) =
        ⟪w, ∑ i : Fin n, ((ε i : ℤ) : ℝ) • Z i⟫ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw w hws) (norm_nonneg _))
  refine ((Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_left (expect_norm_sum_rademacher_le Z) hBw)
  rw [← Finset.mul_expect]

private lemma measurable_expect_sSup_linear_rademacher {α : Type*} [MeasurableSpace α]
    {d n : ℕ} {S : Set (SpaceTimeVec d)} {Bw : ℝ} (hw : ∀ w ∈ S, ‖w‖ ≤ Bw)
    (ψ : α → SpaceTimeVec d) (hψ : Measurable ψ) :
    Measurable (fun x : Fin n → α ↦ 𝔼 ε : Fin n → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, ψ (x i)⟫) '' S)) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  let S₀ : Set (SpaceTimeVec d) := Subtype.val '' D
  have hS₀_sub : S₀ ⊆ S := by rintro _ ⟨⟨_, hs⟩, _, rfl⟩; exact hs
  have heq : ∀ (x : Fin n → α) (ε : Fin n → ℤˣ),
      sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, ψ (x i)⟫) '' S) =
        sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, ψ (x i)⟫) '' S₀) := fun x ε ↦ by
    refine sSup_eq_of_approx hS₀_sub _
      (bddAbove_rademacher_image (fun i ↦ ψ (x i)) (fun w z ↦ ⟪w, z⟫)
        (fun i ↦ ⟨Bw * ‖ψ (x i)‖, fun w hws ↦ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hw w hws) (norm_nonneg _))⟩) ε).1 fun w hws ↦ ?_
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨w, hws⟩)
    have hw_lim := continuous_subtype_val.continuousAt.tendsto.comp hu_tend
    exact ⟨fun k ↦ (u k).1, fun k ↦ mem_image_of_mem _ (hu_mem k),
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul
        ((continuous_id.inner continuous_const).continuousAt.tendsto.comp hw_lim)⟩
  simp_rw [heq, Fintype.expect_eq_sum_div_card]
  refine (Finset.measurable_sum Finset.univ fun ε _ ↦
    Measurable.sSup (hD_cnt.image _) fun w _ ↦ ?_).div_const _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp
      (hψ.comp (measurable_pi_apply i)))

private lemma expect_sSup_linear_rademacher_nonneg {d n : ℕ} {S : Set (SpaceTimeVec d)}
    (hS : S.Nonempty) {Bw : ℝ} (hw : ∀ w ∈ S, ‖w‖ ≤ Bw) (Z : Fin n → SpaceTimeVec d) :
    0 ≤ 𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' S) := by
  obtain ⟨w₀, hw₀⟩ := hS
  have hbd : ∀ i : Fin n, ∃ M, ∀ w ∈ S, |⟪w, Z i⟫| ≤ M := fun i ↦
    ⟨Bw * ‖Z i‖, fun w hws ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hw w hws) (norm_nonneg _))⟩
  rw [← expect_sum_rademacher_zero (fun i ↦ ⟪w₀, Z i⟫)]
  exact Finset.expect_le_expect fun ε _ ↦
    le_csSup (bddAbove_rademacher_image Z (fun w z ↦ ⟪w, z⟫) hbd ε).1 (mem_image_of_mem _ hw₀)

private lemma integrable_and_integral_linear_rademacher_of_moment {α : Type*} [MeasurableSpace α]
    {d n : ℕ} {S : Set (SpaceTimeVec d)} (hS : S.Nonempty) {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw : ∀ w ∈ S, ‖w‖ ≤ Bw) (P : Measure α) [IsProbabilityMeasure P]
    (ψ : α → SpaceTimeVec d) (hψ : Measurable ψ) {C : ℝ} (hC : 0 ≤ C)
    (hint : Integrable (fun a ↦ ‖ψ a‖ ^ 2) P) (hmom : (∫ a, ‖ψ a‖ ^ 2 ∂P) ≤ C ^ 2) :
    Integrable (fun x : Fin n → α ↦ 𝔼 ε : Fin n → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, ψ (x i)⟫) '' S))
      (Measure.pi fun _ : Fin n ↦ P) ∧
    (∫ x : Fin n → α, (𝔼 ε : Fin n → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, ψ (x i)⟫) '' S))
      ∂Measure.pi (fun _ : Fin n ↦ P)) ≤ Bw * C * √(n : ℝ) := by
  let μ := Measure.pi fun _ : Fin n ↦ P; let Q (x : Fin n → α) : ℝ := ∑ i : Fin n, ‖ψ (x i)‖ ^ 2
  let G (x : Fin n → α) : ℝ := √(Q x)
  let F (x : Fin n → α) : ℝ :=
    𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪w, ψ (x i)⟫) '' S)
  have hQ_meas : Measurable Q := Finset.measurable_sum Finset.univ fun i _ ↦
    ((continuous_pow 2).measurable.comp continuous_norm.measurable).comp
      (hψ.comp (measurable_pi_apply i))
  have hQ_int : Integrable Q μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ P) hint
  have hG_int : Integrable G μ := by
    refine (show Integrable (fun x ↦ 1 + Q x) μ from (integrable_const 1).add hQ_int).mono'
      (Real.continuous_sqrt.measurable.comp hQ_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [sq_nonneg (√(Q x) - 1),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ Q x)]
  have hF_int : Integrable F μ :=
    (hG_int.const_mul Bw).mono'
      (measurable_expect_sSup_linear_rademacher hw ψ hψ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (expect_sSup_linear_rademacher_nonneg hS hw _)]
        exact expect_sSup_linear_rademacher_le hS hBw hw (fun i ↦ ψ (x i)))
  refine ⟨hF_int, ?_⟩
  have hQ_integral : ∫ x, Q x ∂μ ≤ (n : ℝ) * C ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [Q]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hQ_eq : Q = fun x ↦ (n : ℝ) * empiricalExpectation x (fun a ↦ ‖ψ a‖ ^ 2) :=
      funext fun x ↦ by simp [Q, empiricalExpectation_def, hn_ne]
    rw [hQ_eq, integral_const_mul, integral_empiricalExpectation_pi hint]
    exact mul_le_mul_of_nonneg_left hmom (Nat.cast_nonneg n)
  let R : ℝ := C * √(n : ℝ); have hR_nn : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (n : ℝ) * C ^ 2 := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
  have hG_integral : ∫ x, G x ∂μ ≤ R := by
    rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
    · have hQ_le0 : ∫ x, Q x ∂μ ≤ 0 := by rw [← hR0] at hR_sq; linarith [hQ_integral, hR_sq]
      have hQ_nn : ∀ x, 0 ≤ Q x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hQ_ae0 : Q =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hQ_nn hQ_int).mp
        (le_antisymm hQ_le0 (integral_nonneg hQ_nn))
      rw [integral_congr_ae (hQ_ae0.mono fun x hx ↦ by simp [G, hx] : G =ᵐ[μ] fun _ ↦ (0 : ℝ)),
        integral_const, smul_zero, ← hR0]
    · calc ∫ x, G x ∂μ
          ≤ ∫ x, (Q x + R ^ 2) / (2 * R) ∂μ :=
            integral_mono hG_int ((hQ_int.add (integrable_const _)).div_const _) fun x ↦ by
              rw [le_div_iff₀ (by positivity)]
              nlinarith [sq_nonneg (G x - R),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ Q x)]
        _ = ((∫ x, Q x ∂μ) + R ^ 2) / (2 * R) := by
              rw [integral_div, integral_add hQ_int (integrable_const _), integral_const,
                probReal_univ, one_smul]
        _ ≤ (R ^ 2 + R ^ 2) / (2 * R) := by gcongr; linarith [hQ_integral, hR_sq]
        _ = R := by have := hR_pos.ne'; field_simp; ring
  calc ∫ x, F x ∂μ
      ≤ ∫ x, Bw * G x ∂μ := integral_mono hF_int (hG_int.const_mul Bw) fun x ↦
          expect_sSup_linear_rademacher_le hS hBw hw (fun i ↦ ψ (x i))
    _ = Bw * ∫ x, G x ∂μ := integral_const_mul Bw G
    _ ≤ Bw * R := mul_le_mul_of_nonneg_left hG_integral hBw
    _ = Bw * C * √(n : ℝ) := by dsimp only [R]; ring

/-- Product integrability of the interior linear empirical Rademacher complexity under
`HasInteriorMomentBound D₁ Cz`. -/
theorem integrable_expect_sSup_linear_rademacher_interior {d Nr : ℕ}
    {S : Set (SpaceTimeVec d)} (hS : S.Nonempty) {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw : ∀ w ∈ S, ‖w‖ ≤ Bw) (D₁ : Measure (SpacePoint d × ℝ))
    [IsProbabilityMeasure D₁] {Cz : ℝ} (hD₁ : HasInteriorMomentBound D₁ Cz) :
    Integrable (fun Sr : Fin Nr → SpacePoint d × ℝ ↦ 𝔼 ε : Fin Nr → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, toSpaceTime (Sr i).1 (Sr i).2⟫) '' S))
      (Measure.pi fun _ : Fin Nr ↦ D₁) := by
  obtain ⟨hCz, hint, hmom⟩ := hasInteriorMomentBound_iff.mp hD₁
  exact (integrable_and_integral_linear_rademacher_of_moment hS hBw hw D₁
    (fun xt ↦ toSpaceTime xt.1 xt.2) measurable_toSpaceTime hCz hint hmom).1

/-- Interior collocation-averaged linear Rademacher bound (`Sections/NSMainProof.tex:220–223`):
under `HasInteriorMomentBound D₁ Cz`, the data expectation of the empirical linear Rademacher
supremum over $N_r$ interior points is at most $B_{\bm{w}} C_{\bm{z}} \sqrt{N_r}$. -/
theorem integral_expect_sSup_linear_rademacher_interior_le {d Nr : ℕ}
    {S : Set (SpaceTimeVec d)} (hS : S.Nonempty) {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw : ∀ w ∈ S, ‖w‖ ≤ Bw) (D₁ : Measure (SpacePoint d × ℝ))
    [IsProbabilityMeasure D₁] {Cz : ℝ} (hD₁ : HasInteriorMomentBound D₁ Cz) :
    (∫ Sr : Fin Nr → SpacePoint d × ℝ, (𝔼 ε : Fin Nr → ℤˣ,
      sSup ((fun w ↦ ∑ i : Fin Nr, ((ε i : ℤ) : ℝ) * ⟪w, toSpaceTime (Sr i).1 (Sr i).2⟫) '' S))
      ∂Measure.pi (fun _ : Fin Nr ↦ D₁)) ≤ Bw * Cz * √(Nr : ℝ) := by
  obtain ⟨hCz, hint, hmom⟩ := hasInteriorMomentBound_iff.mp hD₁
  exact (integrable_and_integral_linear_rademacher_of_moment hS hBw hw D₁
    (fun xt ↦ toSpaceTime xt.1 xt.2) measurable_toSpaceTime hCz hint hmom).2

/-- Product integrability of the initial-condition linear empirical Rademacher complexity under
`HasInitialMomentBound D₂ Cz0`. -/
theorem integrable_expect_sSup_linear_rademacher_initial {d N0 : ℕ}
    {S : Set (SpaceTimeVec d)} (hS : S.Nonempty) {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw : ∀ w ∈ S, ‖w‖ ≤ Bw) (D₂ : Measure (SpacePoint d))
    [IsProbabilityMeasure D₂] {Cz0 : ℝ} (hD₂ : HasInitialMomentBound D₂ Cz0) :
    Integrable (fun S0 : Fin N0 → SpacePoint d ↦ 𝔼 ε : Fin N0 → ℤˣ,
      sSup ((fun w ↦ ∑ j : Fin N0, ((ε j : ℤ) : ℝ) * ⟪w, toSpaceTime (S0 j) 0⟫) '' S))
      (Measure.pi fun _ : Fin N0 ↦ D₂) := by
  obtain ⟨hCz0, hint, hmom⟩ := hasInitialMomentBound_iff.mp hD₂
  exact (integrable_and_integral_linear_rademacher_of_moment hS hBw hw D₂
    (fun x₀ ↦ toSpaceTime x₀ 0)
    (measurable_toSpaceTime.comp (measurable_id.prodMk measurable_const)) hCz0 hint hmom).1

/-- Initial collocation-averaged linear Rademacher bound (`Sections/NSMainProof.tex:263–266`):
under `HasInitialMomentBound D₂ Cz0`, the data expectation of the empirical linear Rademacher
supremum over $N_0$ initial spatial points is at most $B_{\bm{w}} C_{\bm{z}_0} \sqrt{N_0}$. -/
theorem integral_expect_sSup_linear_rademacher_initial_le {d N0 : ℕ}
    {S : Set (SpaceTimeVec d)} (hS : S.Nonempty) {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hw : ∀ w ∈ S, ‖w‖ ≤ Bw) (D₂ : Measure (SpacePoint d))
    [IsProbabilityMeasure D₂] {Cz0 : ℝ} (hD₂ : HasInitialMomentBound D₂ Cz0) :
    (∫ S0 : Fin N0 → SpacePoint d, (𝔼 ε : Fin N0 → ℤˣ,
      sSup ((fun w ↦ ∑ j : Fin N0, ((ε j : ℤ) : ℝ) * ⟪w, toSpaceTime (S0 j) 0⟫) '' S))
      ∂Measure.pi (fun _ : Fin N0 ↦ D₂)) ≤ Bw * Cz0 * √(N0 : ℝ) := by
  obtain ⟨hCz0, hint, hmom⟩ := hasInitialMomentBound_iff.mp hD₂
  exact (integrable_and_integral_linear_rademacher_of_moment hS hBw hw D₂
    (fun x₀ ↦ toSpaceTime x₀ 0)
    (measurable_toSpaceTime.comp (measurable_id.prodMk measurable_const)) hCz0 hint hmom).2

end Papers.arxiv_2603_23072
