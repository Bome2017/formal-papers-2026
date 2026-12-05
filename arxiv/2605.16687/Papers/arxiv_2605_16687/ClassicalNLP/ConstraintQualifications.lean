module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2605_16687.Defs.Optimization

/-!
# Classical NLP Constraint Qualifications, KKT Necessity, and Penalty Subgradients

Formalizes Sections 2.2–2.3 of `arXiv:2605.16687`:
- Characterization of the polar linearized cone $L_\Omega(x^*)^\circ$ (`main.tex:575-579`);
- Classical constraint qualification implications $\text{MFCQ} \implies \text{pseudonormality}$ and
  $\text{MFCQ} \implies \text{Abadie CQ}$ (`main.tex:609`);
- First-order KKT necessity under MFCQ (Lemma 2.1, `main.tex:616-620`);
- Unconstrained local-minimum subgradient optimality $0 \in \partial_P F_\tau(x)$ for the
  exact $\ell_1$ penalty function.

## Main declarations

- `polarCone_linearizedCone_eq`: `Optimization.polarCone (linearizedCone g h x) =
  polarLinearizedCone g h x`.
- `HasClassicalMFCQ.toNonlinearProgram_hasMFCQ`, `HasClassicalMFCQ.isClassicalPseudonormal`,
  `HasClassicalMFCQ.hasAbadieCQ`: MFCQ bridge and CQ implications.
- `exists_kkt_of_isLocalMinOn_hasClassicalMFCQ`,
  `neg_grad_mem_polarLinearizedCone_of_isLocalMinOn_hasClassicalMFCQ`: Lemma 2.1.
- `exists_isPenaltySubgrad_zero_of_isLocalMin`: necessary penalty subgradient optimality
  $0 \in \partial_P F_\tau(x)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 2.2
(`main.tex:571-580`) and Section 2.3 (`main.tex:581-621`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Polar Cone of the Linearized Cone and Classical CQs -/

section ClassicalConstraintQualifications

private lemma gradient_neg_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ -g y) x = -(∇ g x) := by
  change ∇ (-g) x = -(∇ g x)
  rw [gradient, fderiv_neg, map_neg]
  rfl

/-- Characterization of the polar linearized cone $L_\Omega(x^*)^\circ$ (`main.tex:575-579`)
via Farkas' lemma: `Optimization.polarCone (linearizedCone g h x) = polarLinearizedCone g h x`. -/
theorem polarCone_linearizedCone_eq {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.polarCone (linearizedCone g h x) = polarLinearizedCone g h x := by
  classical
  ext v
  rw [Optimization.mem_polarCone_iff, mem_polarLinearizedCone_iff]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let κ := Fin m ⊕ (Fin p ⊕ Fin p)
    let L : κ → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      Sum.elim
        (fun i ↦ if i ∈ activeIneqSet g x then innerSL ℝ (-∇ (g i) x) else 0)
        (Sum.elim (fun j ↦ innerSL ℝ (∇ (h j) x)) (fun j ↦ innerSL ℝ (-∇ (h j) x)))
    let ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ (-v)
    obtain ⟨c, hc_nonneg, hcsum⟩ :=
      Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg L ψ fun d hd ↦ by
        have hd_mem : d ∈ linearizedCone g h x := by
          rw [mem_linearizedCone_iff]
          refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
          · have h1 := hd (Sum.inl i)
            simp only [L, Sum.elim_inl, hi, ↓reduceIte, innerSL_apply_apply,
              inner_neg_left, Left.nonneg_neg_iff] at h1
            exact h1
          · have hpos := hd (Sum.inr (Sum.inl j))
            have hneg := hd (Sum.inr (Sum.inr j))
            simp only [L, Sum.elim_inr, Sum.elim_inl, Sum.elim_inr, innerSL_apply_apply,
              inner_neg_left, Left.nonneg_neg_iff] at hpos hneg
            exact le_antisymm hneg hpos
        have hv_d : ⟪v, d⟫_ℝ ≤ 0 := hv d hd_mem
        change 0 ≤ ⟪-v, d⟫_ℝ
        rw [inner_neg_left, Left.nonneg_neg_iff]
        exact hv_d
    let lam : Fin m → ℝ := fun i ↦ if i ∈ activeIneqSet g x then c (Sum.inl i) else 0
    let mu : Fin p → ℝ := fun j ↦ c (Sum.inr (Sum.inr j)) - c (Sum.inr (Sum.inl j))
    refine ⟨lam, mu, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · dsimp only [lam]; split_ifs
      · exact hc_nonneg _
      · exact le_rfl
    · simp only [lam, hi, ↓reduceIte]
    · apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      ext w
      have heval := congr_arg (fun Λ ↦ Λ w) hcsum
      dsimp only [κ] at heval
      simp only [add_apply, sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, L, Sum.elim_inl, Sum.elim_inr, ψ, innerSL_apply_apply,
        inner_neg_left] at heval
      have heq_w : ⟪v, w⟫_ℝ =
          ⟪∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x, w⟫_ℝ := by
        simp only [inner_add_left, sum_inner, real_inner_smul_left]
        have hg_sum : ∑ i : Fin m, lam i * ⟪∇ (g i) x, w⟫_ℝ =
            -(∑ i : Fin m, c (Sum.inl i) *
              ((if i ∈ activeIneqSet g x then innerSL ℝ (-∇ (g i) x) else 0) w)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [lam]
          split_ifs with hi
          · simp [innerSL_apply_apply]
          · simp
        have hh_sum : ∑ j : Fin p, mu j * ⟪∇ (h j) x, w⟫_ℝ =
            -(∑ j : Fin p, c (Sum.inr (Sum.inl j)) * ⟪∇ (h j) x, w⟫_ℝ +
              ∑ j : Fin p, c (Sum.inr (Sum.inr j)) * (-⟪∇ (h j) x, w⟫_ℝ)) := by
          simp only [mu, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
          ring
        rw [hg_sum, hh_sum]
        linarith
      simpa only [InnerProductSpace.toDual_apply_apply] using heq_w
  · rintro ⟨lam, mu, hlam_nonneg, hlam_compl, rfl⟩ d hd
    rw [mem_linearizedCone_iff] at hd
    simp only [inner_add_left, sum_inner, real_inner_smul_left]
    have hg_nonpos : ∑ i : Fin m, lam i * ⟪∇ (g i) x, d⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by
        by_cases hi : i ∈ activeIneqSet g x
        · exact mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hd.1 i hi)
        · rw [hlam_compl i hi, zero_mul]
    have hh_zero : ∑ j : Fin p, mu j * ⟪∇ (h j) x, d⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hd.2 j, mul_zero]
    linarith

/-- Bridge from `HasClassicalMFCQ g h xStar` to `Optimization.NonlinearProgram.HasMFCQ`
on `toNonlinearProgram f g h`. -/
theorem HasClassicalMFCQ.toNonlinearProgram_hasMFCQ {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasClassicalMFCQ g h xStar) :
    (toNonlinearProgram f g h).HasMFCQ xStar := by
  rw [Optimization.NonlinearProgram.hasMFCQ_iff_gradient]
  rw [hasClassicalMFCQ_iff] at hmfcq
  obtain ⟨hli, d, hd_ineq, hd_eq⟩ := hmfcq
  simp only [toNonlinearProgram_def]
  refine ⟨hli, d, hd_eq, fun i hi ↦ ?_⟩
  rw [Optimization.NonlinearProgram.mem_activeSet_iff, neg_eq_zero] at hi
  have hi_act : i ∈ activeIneqSet g xStar := mem_activeIneqSet_iff.mpr hi
  change 0 < ⟪∇ (fun y ↦ -g i y) xStar, d⟫_ℝ
  rw [gradient_neg_apply, inner_neg_left, Left.neg_pos_iff]
  exact hd_ineq i hi_act

/-- Classical MFCQ implies classical pseudonormality (`main.tex:609`). -/
theorem HasClassicalMFCQ.isClassicalPseudonormal {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : HasClassicalMFCQ g h xStar) :
    IsClassicalPseudonormal g h xStar := by
  rw [isClassicalPseudonormal_def]
  rintro ⟨lam, mu, seq, hstat, hlam_nonneg, hlam_compl, _, hpos⟩
  rw [hasClassicalMFCQ_iff] at hmfcq
  obtain ⟨hli, d, hd_ineq, hd_eq⟩ := hmfcq
  have hv_zero : ∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar = 0 :=
    neg_eq_zero.mp hstat
  have hinner_zero :
      ∑ i : Fin m, lam i * ⟪∇ (g i) xStar, d⟫_ℝ + ∑ j : Fin p, mu j * ⟪∇ (h j) xStar, d⟫_ℝ = 0 := by
    have h0 :
        ⟪∑ i : Fin m, lam i • ∇ (g i) xStar + ∑ j : Fin p, mu j • ∇ (h j) xStar, d⟫_ℝ = 0 := by
      rw [hv_zero, inner_zero_left]
    simpa only [inner_add_left, sum_inner, real_inner_smul_left] using h0
  have heq_sum_zero : ∑ j : Fin p, mu j * ⟪∇ (h j) xStar, d⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hd_eq j, mul_zero]
  rw [heq_sum_zero, add_zero] at hinner_zero
  have hterm_nonpos : ∀ i ∈ (Finset.univ : Finset (Fin m)), lam i * ⟪∇ (g i) xStar, d⟫_ℝ ≤ 0 := by
    intro i _
    by_cases hi : i ∈ activeIneqSet g xStar
    · exact mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hd_ineq i hi).le
    · rw [hlam_compl i hi, zero_mul]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp hinner_zero
  have hlam_all_zero : ∀ i : Fin m, lam i = 0 := fun i ↦ by
    by_cases hi : i ∈ activeIneqSet g xStar
    · exact (mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i))).resolve_right
        (ne_of_lt (hd_ineq i hi))
    · exact hlam_compl i hi
  have hmu_sum_zero : ∑ j : Fin p, mu j • ∇ (h j) xStar = 0 := by
    simpa [hlam_all_zero] using hv_zero
  have hmu_all_zero : ∀ j : Fin p, mu j = 0 :=
    fun j ↦ (Fintype.linearIndependent_iff.mp hli mu hmu_sum_zero) j
  have h0 := hpos 0
  simp [hlam_all_zero, hmu_all_zero] at h0

private lemma linearizedFeasibleCone_toNonlinearProgram {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (toNonlinearProgram f g h).linearizedFeasibleCone xStar = linearizedCone g h xStar := by
  ext d
  rw [Optimization.NonlinearProgram.mem_linearizedFeasibleCone_iff, mem_linearizedCone_iff]
  simp only [toNonlinearProgram_def, Optimization.NonlinearProgram.mem_activeSet_iff, neg_eq_zero,
    ← mem_activeIneqSet_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hineq, heq⟩ ↦ ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have h1 := hineq i hi
    change 0 ≤ (fderiv ℝ (-g i) xStar) d at h1
    rw [fderiv_neg, neg_apply, Left.nonneg_neg_iff] at h1
    simpa using h1
  · simpa using heq j
  · simpa using heq j
  · have h1 : ⟪∇ (g i) xStar, d⟫_ℝ ≤ 0 := hineq i hi
    change 0 ≤ (fderiv ℝ (-g i) xStar) d
    rw [fderiv_neg, neg_apply, Left.nonneg_neg_iff]
    simpa using h1

/-- Classical MFCQ implies the Abadie constraint qualification (`main.tex:609`). -/
theorem HasClassicalMFCQ.hasAbadieCQ {n m p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram (fun _ ↦ 0) g h).feasibleSet)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hmfcq : HasClassicalMFCQ g h xStar) :
    HasAbadieCQ g h xStar := by
  have heqCon_eq : ∀ j, (toNonlinearProgram (fun _ ↦ 0) g h).eqCon j = h j := fun j ↦ by
    rw [toNonlinearProgram_def]
  have hineqCon_eq : ∀ i, (toNonlinearProgram (fun _ ↦ 0) g h).ineqCon i = fun y ↦ -g i y :=
    fun i ↦ by rw [toNonlinearProgram_def]
  have htan :=
    Optimization.NonlinearProgram.tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ
      (toNonlinearProgram (fun _ ↦ 0) g h) hx
      (fun j ↦ (heqCon_eq j).symm ▸ (hh j).hasStrictFDerivAt_fderiv one_ne_zero)
      (fun i ↦ (hineqCon_eq i).symm ▸ ((hg i).neg).differentiableAt one_ne_zero)
      (hmfcq.toNonlinearProgram_hasMFCQ (fun _ ↦ 0))
  rw [hasAbadieCQ_def, htan, linearizedFeasibleCone_toNonlinearProgram]

/-- First-order KKT necessity under classical MFCQ (`main.tex:616-620`). -/
theorem exists_kkt_of_isLocalMinOn_hasClassicalMFCQ {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hmin : IsLocalMinOn f (toNonlinearProgram f g h).feasibleSet xStar)
    (hf : ContDiffAt ℝ 1 f xStar)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hmfcq : HasClassicalMFCQ g h xStar) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i xStar = 0) ∧
        -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, mu j • ∇ (h j) xStar = 0 := by
  have hobj_eq : (toNonlinearProgram f g h).obj = f := by rw [toNonlinearProgram_def]
  have heqCon_eq : ∀ j, (toNonlinearProgram f g h).eqCon j = h j := fun j ↦ by
    rw [toNonlinearProgram_def]
  have hineqCon_eq : ∀ i, (toNonlinearProgram f g h).ineqCon i = fun y ↦ -g i y :=
    fun i ↦ by rw [toNonlinearProgram_def]
  obtain ⟨mu, lam, hkkt⟩ :=
    (toNonlinearProgram f g h).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ hx
      (hobj_eq.symm ▸ hmin)
      (hobj_eq.symm ▸ hf.differentiableAt one_ne_zero)
      (fun j ↦ (heqCon_eq j).symm ▸ hh j)
      (fun i ↦ (hineqCon_eq i).symm ▸ (hg i).neg)
      (hmfcq.toNonlinearProgram_hasMFCQ f)
  rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient] at hkkt
  obtain ⟨_, hlam_nonneg, hcomp, hstat⟩ := hkkt
  refine ⟨lam, -mu, hlam_nonneg, fun i ↦ ?_, ?_⟩
  · have hci := hcomp i
    simp only [toNonlinearProgram_def, mul_neg, neg_eq_zero] at hci
    exact hci
  · simp only [toNonlinearProgram_def, gradient_neg_apply, smul_neg, Finset.sum_neg_distrib,
      sub_neg_eq_add] at hstat
    have hneg := congr_arg Neg.neg hstat
    rw [neg_add, neg_sub, neg_zero] at hneg
    calc -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
          ∑ j : Fin p, (-mu j) • ∇ (h j) xStar
        = ∑ j : Fin p, mu j • ∇ (h j) xStar - ∇ f xStar +
            -∑ i : Fin m, lam i • ∇ (g i) xStar := by
          simp only [neg_smul, Finset.sum_neg_distrib]; abel
      _ = 0 := hneg

/-- Literal Lemma 2.1 (`main.tex:616-620`): under classical MFCQ at a local minimizer
$x^* \in \Omega$, $-\nabla f(x^*) \in L_\Omega(x^*)^\circ$ (`polarLinearizedCone g h xStar`). -/
theorem neg_grad_mem_polarLinearizedCone_of_isLocalMinOn_hasClassicalMFCQ {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hmin : IsLocalMinOn f (toNonlinearProgram f g h).feasibleSet xStar)
    (hf : ContDiffAt ℝ 1 f xStar)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hmfcq : HasClassicalMFCQ g h xStar) :
    -∇ f xStar ∈ polarLinearizedCone g h xStar := by
  obtain ⟨lam, mu, hlam_nonneg, hcomp, hstat⟩ :=
    exists_kkt_of_isLocalMinOn_hasClassicalMFCQ hx hmin hf hg hh hmfcq
  rw [mem_polarLinearizedCone_iff]
  refine ⟨lam, mu, hlam_nonneg, fun i hi ↦ ?_, ?_⟩
  · rw [mem_activeIneqSet_iff] at hi
    exact (mul_eq_zero.mp (hcomp i)).resolve_right hi
  · have hsum_zero : -∇ f xStar - (∑ i : Fin m, lam i • ∇ (g i) xStar +
        ∑ j : Fin p, mu j • ∇ (h j) xStar) = 0 := by
      calc -∇ f xStar - (∑ i : Fin m, lam i • ∇ (g i) xStar +
            ∑ j : Fin p, mu j • ∇ (h j) xStar)
          = -∇ f xStar - ∑ i : Fin m, lam i • ∇ (g i) xStar -
              ∑ j : Fin p, mu j • ∇ (h j) xStar := by abel
        _ = 0 := hstat
    exact sub_eq_zero.mp hsum_zero

theorem neg_grad_mem_polarCone_linearizedCone_of_isLocalMinOn_hasClassicalMFCQ {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ (toNonlinearProgram f g h).feasibleSet)
    (hmin : IsLocalMinOn f (toNonlinearProgram f g h).feasibleSet xStar)
    (hf : ContDiffAt ℝ 1 f xStar)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) xStar)
    (hmfcq : HasClassicalMFCQ g h xStar) :
    -∇ f xStar ∈ Optimization.polarCone (linearizedCone g h xStar) := by
  rw [polarCone_linearizedCone_eq]
  exact neg_grad_mem_polarLinearizedCone_of_isLocalMinOn_hasClassicalMFCQ hx hmin hf hg hh hmfcq

end ClassicalConstraintQualifications

/-! ### 2. Necessary Optimality Condition for the $\ell_1$ Penalty Function -/

section PenaltySubgradientOptimality

private noncomputable def mkPenaltyDual {n m p : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin p → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ⟪u, w.1⟫_ℝ + (∑ i, a i * w.2.1 i) + (∑ j, b j * w.2.2 j)
      map_add' := fun w₁ w₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]; ring
      map_smul' := fun r w ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_add, Finset.mul_sum]; ring }

private lemma mkPenaltyDual_apply {n m p : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (b : Fin p → ℝ)
    (w : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin p → ℝ)) :
    mkPenaltyDual u a b w = ⟪u, w.1⟫_ℝ + (∑ i, a i * w.2.1 i) + (∑ j, b j * w.2.2 j) := rfl

private lemma tendsto_slope_of_differentiableAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x)
    (d : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x + t • d) - φ x)) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪∇ φ x, d⟫_ℝ) := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • d) := by simpa using hφ.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ φ (x + t • d)) ⟪∇ φ x, d⟫_ℝ 0 := by
    simpa [Function.comp_def] using hφ0.comp_hasDerivAt (0 : ℝ) hcurve
  have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_gt ht
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left (nhdsWithin_mono 0 hsub)
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (_ : 0 < t)
  rw [slope_def_field, div_eq_inv_mul]
  simp

/-- First-order necessary subgradient optimality condition `0 ∈ ∂_P F_τ(x)` at an unconstrained
local minimizer of the exact $\ell_1$ penalty function `exactPenaltyObj f g h tau`. -/
theorem exists_isPenaltySubgrad_zero_of_isLocalMin {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {tau : ℝ} (htau : 0 < tau) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, DifferentiableAt ℝ (h j) x)
    (hmin : IsLocalMin (exactPenaltyObj f g h tau) x) :
    IsPenaltySubgrad f g h tau x 0 := by
  classical
  rw [isPenaltySubgrad_def]
  have hcurve_cont : ∀ d : EuclideanSpace ℝ (Fin n),
      Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 0) (𝓝 x) := fun d ↦ by
    have h0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • d)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rwa [zero_smul, add_zero] at h0
  have hdir : ∀ d : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪∇ f x, d⟫_ℝ + tau *
        ((∑ i : Fin m, if 0 < g i x then ⟪∇ (g i) x, d⟫_ℝ
          else if g i x = 0 then max 0 ⟪∇ (g i) x, d⟫_ℝ else 0) +
         (∑ j : Fin p, if 0 < h j x then ⟪∇ (h j) x, d⟫_ℝ
          else if h j x < 0 then -⟪∇ (h j) x, d⟫_ℝ else |⟪∇ (h j) x, d⟫_ℝ|)) := by
    intro d
    have hf_sl := tendsto_slope_of_differentiableAt hf d
    have hg_sl : ∀ i : Fin m,
        Tendsto (fun t : ℝ ↦ t⁻¹ * (max 0 (g i (x + t • d)) - max 0 (g i x)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (if 0 < g i x then ⟪∇ (g i) x, d⟫_ℝ
            else if g i x = 0 then max 0 ⟪∇ (g i) x, d⟫_ℝ else 0)) := fun i ↦ by
      have hcomp : Tendsto (fun t : ℝ ↦ g i (x + t • d)) (𝓝 0) (𝓝 (g i x)) :=
        (hg i).continuousAt.tendsto.comp (hcurve_cont d)
      split_ifs with hpos heq0
      · refine (tendsto_slope_of_differentiableAt (hg i) d).congr' ?_
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g i (x + t • d) :=
          (hcomp.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)
        filter_upwards [hev] with t ht
        rw [max_eq_right ht.le, max_eq_right hpos.le]
      · refine ((continuous_const.max continuous_id).continuousAt.tendsto.comp
          (tendsto_slope_of_differentiableAt (hg i) d)).congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
        simp only [Function.comp_apply, id_eq, heq0, max_self, sub_zero]
        rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le), mul_zero]
      · have hneg : g i x < 0 := lt_of_le_of_ne (not_lt.mp hpos) heq0
        refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g i (x + t • d) < 0 :=
          (hcomp.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hneg)
        filter_upwards [hev] with t ht
        simp [max_eq_left ht.le, max_eq_left hneg.le]
    have hh_sl : ∀ j : Fin p,
        Tendsto (fun t : ℝ ↦ t⁻¹ * (|h j (x + t • d)| - |h j x|))
          (𝓝[>] (0 : ℝ))
          (𝓝 (if 0 < h j x then ⟪∇ (h j) x, d⟫_ℝ
            else if h j x < 0 then -⟪∇ (h j) x, d⟫_ℝ else |⟪∇ (h j) x, d⟫_ℝ|)) := fun j ↦ by
      have hcomp : Tendsto (fun t : ℝ ↦ h j (x + t • d)) (𝓝 0) (𝓝 (h j x)) :=
        (hh j).continuousAt.tendsto.comp (hcurve_cont d)
      split_ifs with hpos hneg
      · refine (tendsto_slope_of_differentiableAt (hh j) d).congr' ?_
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h j (x + t • d) :=
          (hcomp.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)
        filter_upwards [hev] with t ht
        rw [abs_of_pos ht, abs_of_pos hpos]
      · refine (tendsto_slope_of_differentiableAt (hh j) d).neg.congr' ?_
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, h j (x + t • d) < 0 :=
          (hcomp.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hneg)
        filter_upwards [hev] with t ht
        rw [abs_of_neg ht, abs_of_neg hneg]; ring
      · have heq0 : h j x = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        refine (continuous_abs.continuousAt.tendsto.comp
          (tendsto_slope_of_differentiableAt (hh j) d)).congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
        simp only [Function.comp_apply, heq0, abs_zero, sub_zero, abs_mul,
          abs_of_pos (inv_pos.mpr ht)]
    have htot := hf_sl.add
      (((tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hg_sl i).add
        (tendsto_finset_sum_nhds Finset.univ fun j _ ↦ hh_sl j)).const_mul tau)
    have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ t⁻¹ * (f (x + t • d) - f x) + tau *
          ((∑ i : Fin m, t⁻¹ * (max 0 (g i (x + t • d)) - max 0 (g i x))) +
           (∑ j : Fin p, t⁻¹ * (|h j (x + t • d)| - |h j x|))) := by
      filter_upwards [((hcurve_cont d).mono_left nhdsWithin_le_nhds).eventually hmin,
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_min (ht : 0 < t)
      have hmul_nonneg := mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr ht_min)
      have halg : t⁻¹ * (exactPenaltyObj f g h tau (x + t • d) - exactPenaltyObj f g h tau x) =
          t⁻¹ * (f (x + t • d) - f x) + tau *
            ((∑ i : Fin m, t⁻¹ * (max 0 (g i (x + t • d)) - max 0 (g i x))) +
             (∑ j : Fin p, t⁻¹ * (|h j (x + t • d)| - |h j x|))) := by
        rw [exactPenaltyObj_def, exactPenaltyObj_def, constraintViolation_def,
          constraintViolation_def, ← Finset.mul_sum, ← Finset.mul_sum]
        have hg_sub : (∑ i : Fin m, max 0 (g i (x + t • d))) - (∑ i : Fin m, max 0 (g i x)) =
            ∑ i : Fin m, (max 0 (g i (x + t • d)) - max 0 (g i x)) := by
          rw [Finset.sum_sub_distrib]
        have hh_sub : (∑ j : Fin p, |h j (x + t • d)|) - (∑ j : Fin p, |h j x|) =
            ∑ j : Fin p, (|h j (x + t • d)| - |h j x|) := by
          rw [Finset.sum_sub_distrib]
        linear_combination t⁻¹ * tau * (hg_sub + hh_sub)
      rwa [halg] at hmul_nonneg
    exact ge_of_tendsto htot hev_nonneg
  let κ := (Fin m ⊕ Fin m) ⊕ (Fin p ⊕ Fin p)
  let L : κ → StrongDual ℝ (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin p → ℝ)) :=
    Sum.elim
      (Sum.elim
        (fun i ↦ if g i x = 0 then mkPenaltyDual 0 (Pi.single i 1) 0 else 0)
        (fun i ↦ if g i x = 0 then mkPenaltyDual (-∇ (g i) x) (Pi.single i 1) 0 else 0))
      (Sum.elim
        (fun j ↦ if h j x = 0 then mkPenaltyDual (-∇ (h j) x) 0 (Pi.single j 1) else 0)
        (fun j ↦ if h j x = 0 then mkPenaltyDual (∇ (h j) x) 0 (Pi.single j 1) else 0))
  have hL_apply : ∀ (k : κ) (w : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin p → ℝ)),
      (L k) w = match k with
        | Sum.inl (Sum.inl i) => if g i x = 0 then w.2.1 i else 0
        | Sum.inl (Sum.inr i) => if g i x = 0 then w.2.1 i - ⟪∇ (g i) x, w.1⟫_ℝ else 0
        | Sum.inr (Sum.inl j) => if h j x = 0 then w.2.2 j - ⟪∇ (h j) x, w.1⟫_ℝ else 0
        | Sum.inr (Sum.inr j) => if h j x = 0 then w.2.2 j + ⟪∇ (h j) x, w.1⟫_ℝ else 0 := by
    rintro ((i | i) | (j | j)) w
    · dsimp only [L, Sum.elim_inl]; split_ifs with h0
      · simp [mkPenaltyDual_apply, Pi.single_apply]
      · rfl
    · dsimp only [L, Sum.elim_inl, Sum.elim_inr]; split_ifs with h0
      · simp [mkPenaltyDual_apply, inner_neg_left, Pi.single_apply, sub_eq_add_neg]; ring
      · rfl
    · dsimp only [L, Sum.elim_inr, Sum.elim_inl]; split_ifs with h0
      · simp [mkPenaltyDual_apply, inner_neg_left, Pi.single_apply, sub_eq_add_neg]; ring
      · rfl
    · dsimp only [L, Sum.elim_inr]; split_ifs with h0
      · simp [mkPenaltyDual_apply, Pi.single_apply]; ring
      · rfl
  let ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin p → ℝ)) :=
    mkPenaltyDual
      (∇ f x + tau •
        ((∑ i : Fin m, if 0 < g i x then ∇ (g i) x else 0) +
         (∑ j : Fin p, if 0 < h j x then ∇ (h j) x else if h j x < 0 then -∇ (h j) x else 0)))
      (fun i ↦ if g i x = 0 then tau else 0)
      (fun j ↦ if h j x = 0 then tau else 0)
  obtain ⟨c, hc_nonneg, hcsum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg L ψ fun w hw ↦ by
      have hg_bound : ∀ i : Fin m,
          (if 0 < g i x then ⟪∇ (g i) x, w.1⟫_ℝ
            else if g i x = 0 then max 0 ⟪∇ (g i) x, w.1⟫_ℝ else 0) ≤
          (if 0 < g i x then ⟪∇ (g i) x, w.1⟫_ℝ else if g i x = 0 then w.2.1 i else 0) :=
        fun i ↦ by
          split_ifs with hpos heq0
          · exact le_rfl
          · rw [max_le_iff]
            have h1 := hw (Sum.inl (Sum.inl i))
            have h2 := hw (Sum.inl (Sum.inr i))
            simp only [hL_apply, heq0, ↓reduceIte] at h1 h2
            exact ⟨h1, by linarith⟩
          · exact le_rfl
      have hh_bound : ∀ j : Fin p,
          (if 0 < h j x then ⟪∇ (h j) x, w.1⟫_ℝ
            else if h j x < 0 then -⟪∇ (h j) x, w.1⟫_ℝ else |⟪∇ (h j) x, w.1⟫_ℝ|) ≤
          (if 0 < h j x then ⟪∇ (h j) x, w.1⟫_ℝ
            else if h j x < 0 then -⟪∇ (h j) x, w.1⟫_ℝ else w.2.2 j) :=
        fun j ↦ by
          split_ifs with hpos hneg
          · exact le_rfl
          · exact le_rfl
          · rw [abs_le]
            have heq0 : h j x = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
            have h1 := hw (Sum.inr (Sum.inl j))
            have h2 := hw (Sum.inr (Sum.inr j))
            simp only [hL_apply, heq0, ↓reduceIte] at h1 h2
            exact ⟨by linarith, by linarith⟩
      have hψ_eq : ψ w = ⟪∇ f x, w.1⟫_ℝ + tau *
          ((∑ i : Fin m, if 0 < g i x then ⟪∇ (g i) x, w.1⟫_ℝ
            else if g i x = 0 then w.2.1 i else 0) +
           (∑ j : Fin p, if 0 < h j x then ⟪∇ (h j) x, w.1⟫_ℝ
            else if h j x < 0 then -⟪∇ (h j) x, w.1⟫_ℝ else w.2.2 j)) := by
        simp only [ψ, mkPenaltyDual_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          sum_inner, mul_add, Finset.mul_sum]
        have hg_sum : (∑ i : Fin m, tau * ⟪if 0 < g i x then ∇ (g i) x else 0, w.1⟫_ℝ) +
            (∑ i : Fin m, (if g i x = 0 then tau else 0) * w.2.1 i) =
            ∑ i : Fin m, tau * if 0 < g i x then ⟪∇ (g i) x, w.1⟫_ℝ
              else if g i x = 0 then w.2.1 i else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hpos : 0 < g i x
          · have hne : g i x ≠ 0 := ne_of_gt hpos
            simp [hpos, hne]
          · by_cases heq0 : g i x = 0
            · simp [heq0]
            · simp [hpos, heq0]
        have hh_sum : (∑ j : Fin p,
            tau * ⟪if 0 < h j x then ∇ (h j) x else if h j x < 0 then -∇ (h j) x else 0, w.1⟫_ℝ) +
            (∑ j : Fin p, (if h j x = 0 then tau else 0) * w.2.2 j) =
            ∑ j : Fin p, tau * if 0 < h j x then ⟪∇ (h j) x, w.1⟫_ℝ
              else if h j x < 0 then -⟪∇ (h j) x, w.1⟫_ℝ else w.2.2 j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hpos : 0 < h j x
          · have hne : h j x ≠ 0 := ne_of_gt hpos
            simp [hpos, hne]
          · by_cases hneg : h j x < 0
            · have hne : h j x ≠ 0 := ne_of_lt hneg
              simp [hpos, hneg, hne, inner_neg_left]
            · have heq0 : h j x = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
              simp [heq0]
        linear_combination hg_sum + hh_sum
      rw [hψ_eq]
      have h1 := hdir w.1
      have hsum_le := mul_le_mul_of_nonneg_left
        (add_le_add (Finset.univ.sum_le_sum fun i _ ↦ hg_bound i)
          (Finset.univ.sum_le_sum fun j _ ↦ hh_bound j)) htau.le
      linarith
  have hc_g_eq : ∀ i : Fin m, g i x = 0 →
      c (Sum.inl (Sum.inl i)) + c (Sum.inl (Sum.inr i)) = tau := fun i heq0 ↦ by
    have heval := congr_arg (fun Λ ↦ Λ (0, Pi.single i 1, 0)) hcsum
    dsimp only [κ] at heval
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Fintype.sum_sum_type, hL_apply, ψ,
      mkPenaltyDual_apply, inner_zero_right, zero_add, Pi.zero_apply, sub_zero, add_zero,
      mul_ite, mul_zero, ite_mul, zero_mul, ite_self, Finset.sum_const_zero] at heval
    have h1 : (∑ i' : Fin m,
        if g i' x = 0 then c (Sum.inl (Sum.inl i')) * (Pi.single i (1 : ℝ) : Fin m → ℝ) i'
        else 0) = c (Sum.inl (Sum.inl i)) := by
      rw [Finset.sum_eq_single i]
      · simp [heq0]
      · intro i' _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ i' : Fin m,
        if g i' x = 0 then c (Sum.inl (Sum.inr i')) * (Pi.single i (1 : ℝ) : Fin m → ℝ) i'
        else 0) = c (Sum.inl (Sum.inr i)) := by
      rw [Finset.sum_eq_single i]
      · simp [heq0]
      · intro i' _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h3 : (∑ i' : Fin m,
        if g i' x = 0 then tau * (Pi.single i (1 : ℝ) : Fin m → ℝ) i' else 0) = tau := by
      rw [Finset.sum_eq_single i]
      · simp [heq0]
      · intro i' _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2, h3] at heval
    exact heval
  have hc_h_eq : ∀ j : Fin p, h j x = 0 →
      c (Sum.inr (Sum.inl j)) + c (Sum.inr (Sum.inr j)) = tau := fun j heq0 ↦ by
    have heval := congr_arg (fun Λ ↦ Λ (0, 0, Pi.single j 1)) hcsum
    dsimp only [κ] at heval
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Fintype.sum_sum_type, hL_apply, ψ,
      mkPenaltyDual_apply, inner_zero_right, zero_add, Pi.zero_apply, sub_zero, add_zero,
      mul_ite, mul_zero, ite_mul, zero_mul, ite_self, Finset.sum_const_zero] at heval
    have h1 : (∑ j' : Fin p,
        if h j' x = 0 then c (Sum.inr (Sum.inl j')) * (Pi.single j (1 : ℝ) : Fin p → ℝ) j'
        else 0) = c (Sum.inr (Sum.inl j)) := by
      rw [Finset.sum_eq_single j]
      · simp [heq0]
      · intro j' _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h2 : (∑ j' : Fin p,
        if h j' x = 0 then c (Sum.inr (Sum.inr j')) * (Pi.single j (1 : ℝ) : Fin p → ℝ) j'
        else 0) = c (Sum.inr (Sum.inr j)) := by
      rw [Finset.sum_eq_single j]
      · simp [heq0]
      · intro j' _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h3 : (∑ j' : Fin p,
        if h j' x = 0 then tau * (Pi.single j (1 : ℝ) : Fin p → ℝ) j' else 0) = tau := by
      rw [Finset.sum_eq_single j]
      · simp [heq0]
      · intro j' _ hne; simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, h3] at heval
    exact heval
  let lam : Fin m → ℝ := fun i ↦
    if 0 < g i x then 1 else if g i x = 0 then c (Sum.inl (Sum.inr i)) / tau else 0
  let mu : Fin p → ℝ := fun j ↦
    if 0 < h j x then 1 else if h j x < 0 then -1
    else (c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j))) / tau
  refine ⟨lam, mu, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · dsimp only [lam]
    split_ifs with hpos heq0
    · exact ⟨zero_le_one, le_rfl, fun _ ↦ rfl, fun hneg ↦ by linarith⟩
    · have hsum := hc_g_eq i heq0
      exact ⟨div_nonneg (hc_nonneg _) htau.le,
        (div_le_one htau).mpr (by linarith [hc_nonneg (Sum.inl (Sum.inl i))]),
        fun hp ↦ absurd hp hpos, fun hn ↦ absurd heq0 (ne_of_lt hn)⟩
    · exact ⟨le_rfl, zero_le_one, fun hp ↦ absurd hp hpos, fun _ ↦ rfl⟩
  · dsimp only [mu]
    split_ifs with hpos hneg
    · exact ⟨by norm_num, le_rfl, fun _ ↦ rfl, fun hn ↦ by linarith⟩
    · exact ⟨le_rfl, by norm_num, fun hp ↦ by linarith, fun _ ↦ rfl⟩
    · have heq0 : h j x = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hsum := hc_h_eq j heq0
      have h1 := hc_nonneg (Sum.inr (Sum.inl j))
      have h2 := hc_nonneg (Sum.inr (Sum.inr j))
      exact ⟨(le_div_iff₀ htau).mpr (by linarith), (div_le_iff₀ htau).mpr (by linarith),
        fun hp ↦ absurd hp hpos, fun hn ↦ absurd hn hneg⟩
  · set v := ∇ f x + tau • (∑ i : Fin m, lam i • ∇ (g i) x + ∑ j : Fin p, mu j • ∇ (h j) x)
    suffices hvv : ⟪v, v⟫_ℝ = 0 by exact (inner_self_eq_zero.mp hvv).symm
    have heval := congr_arg (fun Λ ↦ Λ (v, 0, 0)) hcsum
    dsimp only [κ] at heval
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, Fintype.sum_sum_type, hL_apply, ψ,
      mkPenaltyDual_apply, Pi.zero_apply, zero_sub, zero_add, ite_self, mul_zero,
      Finset.sum_const_zero, add_zero] at heval
    have hψ_v : ⟪∇ f x + tau • ((∑ i : Fin m, if 0 < g i x then ∇ (g i) x else 0) +
          (∑ j : Fin p, if 0 < h j x then ∇ (h j) x else if h j x < 0 then -∇ (h j) x else 0)),
          v⟫_ℝ =
        ⟪∇ f x, v⟫_ℝ + (∑ i : Fin m, tau * (if 0 < g i x then ⟪∇ (g i) x, v⟫_ℝ else 0)) +
          (∑ j : Fin p, tau * (if 0 < h j x then ⟪∇ (h j) x, v⟫_ℝ
            else if h j x < 0 then -⟪∇ (h j) x, v⟫_ℝ else 0)) := by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, sum_inner, mul_add,
        Finset.mul_sum]
      have hg_eq : ∑ i : Fin m, tau * ⟪if 0 < g i x then ∇ (g i) x else 0, v⟫_ℝ =
          ∑ i : Fin m, tau * (if 0 < g i x then ⟪∇ (g i) x, v⟫_ℝ else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      have hh_eq : ∑ j : Fin p,
          tau * ⟪if 0 < h j x then ∇ (h j) x else if h j x < 0 then -∇ (h j) x else 0, v⟫_ℝ =
          ∑ j : Fin p, tau * (if 0 < h j x then ⟪∇ (h j) x, v⟫_ℝ
            else if h j x < 0 then -⟪∇ (h j) x, v⟫_ℝ else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [inner_neg_left]
      simp only [hg_eq, hh_eq]; ring
    rw [hψ_v] at heval
    have hg_term : ∀ i : Fin m,
        tau * (lam i * ⟪∇ (g i) x, v⟫_ℝ) =
          -(c (Sum.inl (Sum.inr i)) * (if g i x = 0 then -⟪∇ (g i) x, v⟫_ℝ else 0)) +
            tau * (if 0 < g i x then ⟪∇ (g i) x, v⟫_ℝ else 0) := fun i ↦ by
      dsimp only [lam]
      rcases lt_trichotomy (g i x) 0 with hneg | heq0 | hpos
      · have h1 : ¬0 < g i x := not_lt.mpr hneg.le
        have h2 : g i x ≠ 0 := ne_of_lt hneg
        simp only [h1, h2, ↓reduceIte]; ring
      · simp only [heq0, lt_irrefl, ↓reduceIte]; field_simp [htau.ne']; ring
      · have h2 : g i x ≠ 0 := ne_of_gt hpos
        simp only [hpos, h2, ↓reduceIte]; ring
    have hh_term : ∀ j : Fin p,
        tau * (mu j * ⟪∇ (h j) x, v⟫_ℝ) =
          -(c (Sum.inr (Sum.inl j)) * (if h j x = 0 then -⟪∇ (h j) x, v⟫_ℝ else 0) +
            c (Sum.inr (Sum.inr j)) * (if h j x = 0 then ⟪∇ (h j) x, v⟫_ℝ else 0)) +
            tau * (if 0 < h j x then ⟪∇ (h j) x, v⟫_ℝ
              else if h j x < 0 then -⟪∇ (h j) x, v⟫_ℝ else 0) :=
      fun j ↦ by
        dsimp only [mu]
        rcases lt_trichotomy (h j x) 0 with hneg | heq0 | hpos
        · have h1 : ¬0 < h j x := not_lt.mpr hneg.le
          have h2 : h j x ≠ 0 := ne_of_lt hneg
          simp only [h1, hneg, h2, ↓reduceIte]; ring
        · simp only [heq0, lt_irrefl, ↓reduceIte]; field_simp [htau.ne']; ring
        · have h2 : h j x ≠ 0 := ne_of_gt hpos
          simp only [hpos, h2, ↓reduceIte]; ring
    have hv_expand : ⟪v, v⟫_ℝ = ⟪∇ f x, v⟫_ℝ +
        ((∑ i : Fin m, tau * (lam i * ⟪∇ (g i) x, v⟫_ℝ)) +
         (∑ j : Fin p, tau * (mu j * ⟪∇ (h j) x, v⟫_ℝ))) := by
      dsimp only [v]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, sum_inner, mul_add,
        Finset.mul_sum]
    rw [hv_expand]
    simp only [hg_term, hh_term, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith [heval]

end PenaltySubgradientOptimality

end Papers.arxiv_2605_16687
