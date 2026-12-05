module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.DistGamma2WorstCase
public import Papers.arxiv_2610_06835.StateConversion

/-!
# Bounding Quantum Query Complexity via the Distributional Filtered $\gamma_2$ Norm

This module formalizes Section 4.2 of arXiv:2610.06835:
- `queryAdvSet` ($\mathcal{L}$) and `equiv_avg_gamma2_query` (`lem:equiv-avg-gamma2-query`):
  compactness and convexity of $\mathcal{L}$, attainment and joint continuity of
  `(B, μ) ↦ distGamma2 μ B (disagreeMat inp)`, and the homogeneous quotient formulation.
- `gamma2_disagreeMat_le_one`: $\gamma_2(\Delta_i) \le 1$.
- `hybrid_gamma2_alg` and `hybrid_gamma2` (`prop:hybrid-gamma2`):
  $\mathsf{Q}(\Psi) \ge \bar{\gamma}_2^\mu(J - \Psi \mid \{\Delta_i\}) / 2$.
- `distalg_from_avggamma2` (`prop:distalg-from-avggamma2`): distributional state-conversion upper
  bound $\mathsf{Q}(\Phi \to \widetilde{\Psi}) \le \frac{2}{1 - \alpha} \bar{\gamma}_2^\mu(\Phi -
  \Psi \mid \{\Delta_i\})$ with $\mathcal{F}(\widetilde{\Psi} \circ |\mu\rangle\langle\mu|,
  \Psi \circ |\mu\rangle\langle\mu|) \ge \alpha$.
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Query-filter adversary set and equivalent formulations (`lem:equiv-avg-gamma2-query`) -/

section QueryFilters

variable {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]

/-- The compact convex set `\mathcal{L}` of zero-diagonal Hermitian query-adversary matrices
`Γ` with `‖Γ ⊙ Δ_i‖ ≤ 1` for every coordinate `i : ι`. -/
@[expose] def queryAdvSet (inp : Dom → ι → Bool) : Set (Matrix Dom Dom ℂ) :=
  {Γ | Γ.IsHermitian ∧ (∀ x : Dom, Γ x x = 0) ∧ ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1}

lemma zero_mem_queryAdvSet (inp : Dom → ι → Bool) : (0 : Matrix Dom Dom ℂ) ∈ queryAdvSet inp :=
  ⟨isHermitian_zero, fun _ => rfl, fun _ => by simp⟩

omit [Fintype Dom] [DecidableEq Dom] in
lemma filtersCover_disagreeMat_of_zeroDiag {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {B : Matrix Dom Dom ℂ} (hdiag : ∀ x : Dom, B x x = 0) :
    FiltersCover B (disagreeMat inp) := by
  intro x y hB
  have hxy : x ≠ y := by
    rintro rfl
    exact hB (hdiag x)
  have hne : inp x ≠ inp y := fun h => hxy (hinj h)
  have hex : ∃ i : ι, inp x i ≠ inp y i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, by simp [disagreeMat_apply, hi]⟩

lemma convex_queryAdvSet (inp : Dom → ι → Bool) : Convex ℝ (queryAdvSet inp) := by
  rintro Γ₁ ⟨hH₁, hD₁, hN₁⟩ Γ₂ ⟨hH₂, hD₂, hN₂⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    have h1 := congrFun (congrFun hH₁.eq x) y
    have h2 := congrFun (congrFun hH₂.eq x) y
    simp only [conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at h1 h2 ⊢
    rw [h1, h2]
  · intro x
    simp [hD₁ x, hD₂ x]
  · intro i
    have heq : (a • Γ₁ + b • Γ₂) ⊙ disagreeMat inp i =
        ((a : ℂ) • (Γ₁ ⊙ disagreeMat inp i)) + ((b : ℂ) • (Γ₂ ⊙ disagreeMat inp i)) := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      ring
    rw [heq]
    calc opNorm (((a : ℂ) • (Γ₁ ⊙ disagreeMat inp i)) + ((b : ℂ) • (Γ₂ ⊙ disagreeMat inp i)))
        ≤ opNorm ((a : ℂ) • (Γ₁ ⊙ disagreeMat inp i)) +
          opNorm ((b : ℂ) • (Γ₂ ⊙ disagreeMat inp i)) := opNorm_add_le _ _
      _ = a * opNorm (Γ₁ ⊙ disagreeMat inp i) + b * opNorm (Γ₂ ⊙ disagreeMat inp i) := by
          rw [opNorm_smul, opNorm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hN₁ i) ha)
          (mul_le_mul_of_nonneg_left (hN₂ i) hb)
      _ = 1 := by linarith

lemma isClosed_queryAdvSet (inp : Dom → ι → Bool) : IsClosed (queryAdvSet inp) := by
  have h1 : IsClosed {Γ : Matrix Dom Dom ℂ | Γ.IsHermitian} := by
    have : {Γ : Matrix Dom Dom ℂ | Γ.IsHermitian} =
        ⋂ x : Dom, ⋂ y : Dom, {Γ : Matrix Dom Dom ℂ | star (Γ y x) = Γ x y} := by
      ext Γ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
      constructor
      · intro h x y
        simpa [conjTranspose_apply] using congrFun (congrFun h x) y
      · intro h
        ext x y; simpa [conjTranspose_apply] using h x y
    rw [this]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq
      (continuous_star.comp ((continuous_apply x).comp (continuous_apply y)))
      ((continuous_apply y).comp (continuous_apply x))
  have h2 : IsClosed {Γ : Matrix Dom Dom ℂ | ∀ x : Dom, Γ x x = 0} := by
    have : {Γ : Matrix Dom Dom ℂ | ∀ x : Dom, Γ x x = 0} =
        ⋂ x : Dom, {Γ : Matrix Dom Dom ℂ | Γ x x = 0} := by
      ext Γ; simp
    rw [this]
    refine isClosed_iInter fun x => isClosed_eq ((continuous_apply x).comp (continuous_apply x))
      continuous_const
  have h3 : IsClosed {Γ : Matrix Dom Dom ℂ | ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1} := by
    have : {Γ : Matrix Dom Dom ℂ | ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1} =
        ⋂ i : ι, {Γ : Matrix Dom Dom ℂ | opNorm (Γ ⊙ disagreeMat inp i) ≤ 1} := by
      ext Γ; simp
    rw [this]
    refine isClosed_iInter fun i => ?_
    have hcont : Continuous (fun Γ : Matrix Dom Dom ℂ => opNorm (Γ ⊙ disagreeMat inp i)) := by
      rw [continuous_iff_continuousAt]
      intro Γ
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let g : Matrix Dom Dom ℂ → ℝ := fun Γ' =>
        ∑ x : Dom, ∑ y : Dom, ‖((Γ' - Γ) ⊙ disagreeMat inp i) x y‖
      have hg_cont : Continuous g := by
        have : g = fun Γ' =>
            ∑ x : Dom, ∑ y : Dom, ‖(Γ' x y - Γ x y) * disagreeMat inp i x y‖ := by
          ext Γ'; rfl
        rw [this]; fun_prop
      have hg0 : g Γ = 0 := by simp [g]
      have hnhds : {Γ' : Matrix Dom Dom ℂ | g Γ' < ε} ∈ nhds Γ :=
        (isOpen_lt hg_cont continuous_const).mem_nhds (by simpa [hg0] using hε)
      filter_upwards [hnhds] with Γ' hΓ'
      rw [Real.dist_eq]
      have hdiff : |opNorm (Γ' ⊙ disagreeMat inp i) - opNorm (Γ ⊙ disagreeMat inp i)| ≤
          opNorm ((Γ' - Γ) ⊙ disagreeMat inp i) := by
        have h1' : opNorm (Γ' ⊙ disagreeMat inp i) - opNorm (Γ ⊙ disagreeMat inp i) ≤
            opNorm ((Γ' - Γ) ⊙ disagreeMat inp i) := by
          have := opNorm_add_le (Γ ⊙ disagreeMat inp i) ((Γ' - Γ) ⊙ disagreeMat inp i)
          have heq : Γ ⊙ disagreeMat inp i + (Γ' - Γ) ⊙ disagreeMat inp i =
              Γ' ⊙ disagreeMat inp i := by
            ext x y; simp [Matrix.hadamard_apply]; ring
          rw [heq] at this; linarith
        have h2' : opNorm (Γ ⊙ disagreeMat inp i) - opNorm (Γ' ⊙ disagreeMat inp i) ≤
            opNorm ((Γ' - Γ) ⊙ disagreeMat inp i) := by
          have := opNorm_add_le (Γ' ⊙ disagreeMat inp i) (-((Γ' - Γ) ⊙ disagreeMat inp i))
          have heq : Γ' ⊙ disagreeMat inp i + -((Γ' - Γ) ⊙ disagreeMat inp i) =
              Γ ⊙ disagreeMat inp i := by
            ext x y; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.hadamard_apply,
              Matrix.sub_apply]; ring
          rw [heq, opNorm_neg] at this; linarith
        exact abs_le.mpr ⟨by linarith, h1'⟩
      exact lt_of_le_of_lt (hdiff.trans (opNorm_le_sum_abs _)) hΓ'
    exact isClosed_le hcont continuous_const
  have hEq : queryAdvSet inp =
      ({Γ : Matrix Dom Dom ℂ | Γ.IsHermitian} ∩ {Γ : Matrix Dom Dom ℂ | ∀ x : Dom, Γ x x = 0}) ∩
      {Γ : Matrix Dom Dom ℂ | ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1} := by
    ext Γ; simp [queryAdvSet, and_assoc]
  rw [hEq]
  exact (h1.inter h2).inter h3

lemma isCompact_queryAdvSet {inp : Dom → ι → Bool} (hinj : Function.Injective inp) :
    IsCompact (queryAdvSet inp) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Dom =>
      Set.univ.pi fun _ : Dom => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : queryAdvSet inp ⊆
      Set.univ.pi fun _ : Dom => Set.univ.pi fun _ : Dom => Metric.closedBall (0 : ℂ) 1 := by
    intro Γ ⟨_, hD, hN⟩ x _ y _
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hxy : x = y
    · subst hxy; simp [hD x]
    · have hne : inp x ≠ inp y := fun h => hxy (hinj h)
      have hex : ∃ i : ι, inp x i ≠ inp y i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h1 := (opNorm_entry_le (Γ ⊙ disagreeMat inp i) x y).trans (hN i)
      simpa [Matrix.hadamard_apply, disagreeMat_apply, hi] using h1
  exact hbox.of_isClosed_subset (isClosed_queryAdvSet inp) hsub

/-- Lemma 4.5 (`lem:equiv-avg-gamma2-query`): for injective `inp : Dom → ι → Bool` (i.e.
`Σ ⊆ {0,1}^n`), the query adversary set `ℒ = queryAdvSet inp` is compact and convex; for any
zero-diagonal Hermitian `B` and distribution `μ`, `distGamma2 μ B (disagreeMat inp)` equals the
attained maximum of `hsInnerRe Γ (B ⊙ distProj μ)` over `Γ ∈ ℒ`; `(B, μ) ↦ distGamma2 μ B Δ` is
jointly continuous; and when `Nonempty ι` and `|Dom| ≥ 2`, the homogeneous quotient form holds and
is attained. -/
theorem equiv_avg_gamma2_query {inp : Dom → ι → Bool} (hinj : Function.Injective inp) :
    IsCompact (queryAdvSet inp) ∧ Convex ℝ (queryAdvSet inp) ∧
    (∀ (μ : Dom → ℝ), IsProbDist μ → ∀ (B : Matrix Dom Dom ℂ),
      B.IsHermitian → (∀ x : Dom, B x x = 0) →
      distGamma2 μ B (disagreeMat inp) =
        sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hsInnerRe Γ (B ⊙ distProj μ)} ∧
      ∃ Γ ∈ queryAdvSet inp, hsInnerRe Γ (B ⊙ distProj μ) = distGamma2 μ B (disagreeMat inp)) ∧
    ContinuousOn
      (fun p : Matrix Dom Dom ℂ × (Dom → ℝ) => distGamma2 p.2 p.1 (disagreeMat inp))
      ({B : Matrix Dom Dom ℂ | B.IsHermitian ∧ ∀ x : Dom, B x x = 0} ×ˢ
        {μ : Dom → ℝ | IsProbDist μ}) := by
  have hcomp : IsCompact (queryAdvSet inp) := isCompact_queryAdvSet hinj
  have hconv : Convex ℝ (queryAdvSet inp) := convex_queryAdvSet inp
  have heq_att : ∀ (μ : Dom → ℝ), IsProbDist μ → ∀ (B : Matrix Dom Dom ℂ),
      B.IsHermitian → (∀ x : Dom, B x x = 0) →
      distGamma2 μ B (disagreeMat inp) =
        sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hsInnerRe Γ (B ⊙ distProj μ)} ∧
      ∃ Γ ∈ queryAdvSet inp, hsInnerRe Γ (B ⊙ distProj μ) = distGamma2 μ B (disagreeMat inp) := by
    intro μ hμ B hB hBdiag
    have hcov : FiltersCoverSupport μ B (disagreeMat inp) := fun x y _ _ hBxy =>
      filtersCover_disagreeMat_of_zeroDiag hinj hBdiag x y hBxy
    have hZ_herm : ∀ i : ι, (disagreeMat inp i).IsHermitian := disagreeMat_isHermitian inp
    have hHerm := distGamma2_eq_hermitian_sSup hμ hB hZ_herm hcov
    have hcont : Continuous (fun Γ : Matrix Dom Dom ℂ => hsInnerRe Γ (B ⊙ distProj μ)) := by
      have : (fun Γ : Matrix Dom Dom ℂ => hsInnerRe Γ (B ⊙ distProj μ)) =
          fun Γ => ∑ x : Dom, ∑ y : Dom,
            (star (Γ x y) * (B ⊙ distProj μ) x y).re := by
        ext Γ; rw [hsInnerRe_def]; rw [hsInner_eq_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => Complex.re_sum _ _
      rw [this]
      fun_prop
    obtain ⟨Γopt, hΓopt_mem, hΓopt_max⟩ :=
      hcomp.exists_isMaxOn ⟨0, zero_mem_queryAdvSet inp⟩ hcont.continuousOn
    have hbdd_L : BddAbove {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hsInnerRe Γ (B ⊙ distProj μ)} :=
      ⟨hsInnerRe Γopt (B ⊙ distProj μ), by rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓopt_max hΓ⟩
    have hsup_eq : sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hsInnerRe Γ (B ⊙ distProj μ)} =
        hsInnerRe Γopt (B ⊙ distProj μ) :=
      le_antisymm
        (csSup_le ⟨_, 0, zero_mem_queryAdvSet inp, rfl⟩ fun _ ⟨Γ, hΓ, h⟩ => h ▸ hΓopt_max hΓ)
        (le_csSup hbdd_L ⟨Γopt, hΓopt_mem, rfl⟩)
    have hdg_eq : distGamma2 μ B (disagreeMat inp) =
        sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hsInnerRe Γ (B ⊙ distProj μ)} := by
      rw [hHerm]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, 0, isHermitian_zero, fun _ => by simp, by simp [hsInnerRe_def,
        hsInner_def]⟩ ?_
        rintro _ ⟨Γ, hΓ_h, hΓ_f, rfl⟩
        let Γ' : Matrix Dom Dom ℂ := Matrix.of fun x y => if x = y then 0 else Γ x y
        have hΓ'_mem : Γ' ∈ queryAdvSet inp := by
          refine ⟨?_, fun x => by simp [Γ'], fun i => ?_⟩
          · ext x y
            have hxy := congrFun (congrFun hΓ_h.eq x) y
            simp only [conjTranspose_apply, Γ', Matrix.of_apply] at hxy ⊢
            by_cases h : x = y
            · subst h; simp
            · have h' : y ≠ x := Ne.symm h
              simp [h, h', hxy]
          · have heq : Γ' ⊙ disagreeMat inp i = Γ ⊙ disagreeMat inp i := by
              ext x y
              simp only [Matrix.hadamard_apply, Γ', Matrix.of_apply]
              by_cases h : x = y
              · subst h; simp [disagreeMat_diag]
              · simp [h]
            rw [heq]; exact hΓ_f i
        have hobj : hsInnerRe Γ' (B ⊙ distProj μ) = hsInnerRe Γ (B ⊙ distProj μ) := by
          rw [hsInnerRe_def]; congr 1
          rw [hsInner_eq_sum, hsInner_eq_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h : x = y
          · subst h; simp [Matrix.hadamard_apply, hBdiag x]
          · simp [Γ', h]
        rw [← hobj]
        exact le_csSup hbdd_L ⟨Γ', hΓ'_mem, rfl⟩
      · refine csSup_le ⟨_, 0, zero_mem_queryAdvSet inp, rfl⟩ ?_
        rintro _ ⟨Γ, ⟨hΓ_h, _, hΓ_f⟩, rfl⟩
        have hbdd_H : BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
            (∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1) ∧
            v = hsInnerRe Γ (B ⊙ distProj μ)} := by
          refine ⟨distGamma2 μ B (disagreeMat inp), ?_⟩
          rintro _ ⟨Δ, _, hΔ_f, rfl⟩
          exact (Complex.re_le_norm _).trans
            (le_csSup (distGamma2_bddAbove hμ hcov) ⟨Δ, hΔ_f, rfl⟩)
        exact le_csSup hbdd_H ⟨Γ, hΓ_h, hΓ_f, rfl⟩
    exact ⟨hdg_eq, Γopt, hΓopt_mem, (hdg_eq.trans hsup_eq).symm⟩
  refine ⟨hcomp, hconv, heq_att, ?_⟩
  -- Joint continuity on {B | B = Bᴴ ∧ B ⊙ I = 0} × {μ | IsProbDist μ}
  let S_dom : Set (Matrix Dom Dom ℂ × (Dom → ℝ)) :=
    {B : Matrix Dom Dom ℂ | B.IsHermitian ∧ ∀ x : Dom, B x x = 0} ×ˢ {μ : Dom → ℝ | IsProbDist μ}
  let val : Matrix Dom Dom ℂ × (Dom → ℝ) → ℝ := fun p => distGamma2 p.2 p.1 (disagreeMat inp)
  have hval_diff : ∀ p₁ ∈ S_dom, ∀ p₂ ∈ S_dom,
      |val p₁ - val p₂| ≤
        ∑ x : Dom, ∑ y : Dom, ‖(p₁.1 ⊙ distProj p₁.2 - p₂.1 ⊙ distProj p₂.2) x y‖ := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨h1_eq, Γ₁, hΓ₁, hΓ₁_val⟩ := heq_att p₁.2 hp₁.2 p₁.1 hp₁.1.1 hp₁.1.2
    obtain ⟨h2_eq, Γ₂, hΓ₂, hΓ₂_val⟩ := heq_att p₂.2 hp₂.2 p₂.1 hp₂.1.1 hp₂.1.2
    have hΓ_bound : ∀ Γ ∈ queryAdvSet inp, ∀ x y : Dom, ‖Γ x y‖ ≤ 1 := by
      intro Γ ⟨_, hD, hN⟩ x y
      by_cases hxy : x = y
      · subst hxy; simp [hD x]
      · have hex : ∃ i : ι, inp x i ≠ inp y i := by
          by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
        obtain ⟨i, hi⟩ := hex
        simpa [Matrix.hadamard_apply, disagreeMat_apply, hi] using
          (opNorm_entry_le (Γ ⊙ disagreeMat inp i) x y).trans (hN i)
    have hstep : ∀ (Γ : Matrix Dom Dom ℂ), Γ ∈ queryAdvSet inp →
        ∀ (M₁ M₂ : Matrix Dom Dom ℂ),
          |hsInnerRe Γ M₁ - hsInnerRe Γ M₂| ≤
            ∑ x : Dom, ∑ y : Dom, ‖(M₁ - M₂) x y‖ := fun Γ hΓ M₁ M₂ => by
      have hsub : hsInnerRe Γ M₁ - hsInnerRe Γ M₂ = hsInnerRe Γ (M₁ - M₂) := by
        simp only [hsInnerRe_def]
        rw [← Complex.sub_re, ← hsInner_sub_right]
      rw [hsub]
      calc |hsInnerRe Γ (M₁ - M₂)|
          ≤ ‖hsInner Γ (M₁ - M₂)‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ x : Dom, ∑ y : Dom, ‖star (Γ x y) * (M₁ - M₂) x y‖ := by
            rw [hsInner_eq_sum]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
        _ ≤ ∑ x : Dom, ∑ y : Dom, ‖(M₁ - M₂) x y‖ := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul, norm_star]
            calc ‖Γ x y‖ * ‖(M₁ - M₂) x y‖ ≤ 1 * ‖(M₁ - M₂) x y‖ :=
                  mul_le_mul_of_nonneg_right (hΓ_bound Γ hΓ x y) (norm_nonneg _)
              _ = ‖(M₁ - M₂) x y‖ := one_mul _
    have h12 : val p₁ - val p₂ ≤
        ∑ x : Dom, ∑ y : Dom, ‖(p₁.1 ⊙ distProj p₁.2 - p₂.1 ⊙ distProj p₂.2) x y‖ := by
      have hle2 : hsInnerRe Γ₁ (p₂.1 ⊙ distProj p₂.2) ≤ val p₂ := by
        dsimp only [val]
        rw [h2_eq]
        refine le_csSup ?_ ⟨Γ₁, hΓ₁, rfl⟩
        refine ⟨val p₂, ?_⟩
        rintro _ ⟨Γ, hΓ, rfl⟩
        have hle := le_csSup (distGamma2_bddAbove hp₂.2
          (fun x y _ _ h => filtersCover_disagreeMat_of_zeroDiag hinj hp₂.1.2 x y h))
          ⟨Γ, hΓ.2.2, rfl⟩
        exact (Complex.re_le_norm _).trans hle
      have h1e : val p₁ = hsInnerRe Γ₁ (p₁.1 ⊙ distProj p₁.2) := hΓ₁_val.symm
      have habs := hstep Γ₁ hΓ₁ (p₁.1 ⊙ distProj p₁.2) (p₂.1 ⊙ distProj p₂.2)
      linarith [(abs_le.mp habs).2]
    have h21 : val p₂ - val p₁ ≤
        ∑ x : Dom, ∑ y : Dom, ‖(p₁.1 ⊙ distProj p₁.2 - p₂.1 ⊙ distProj p₂.2) x y‖ := by
      have hle1 : hsInnerRe Γ₂ (p₁.1 ⊙ distProj p₁.2) ≤ val p₁ := by
        dsimp only [val]
        rw [h1_eq]
        refine le_csSup ?_ ⟨Γ₂, hΓ₂, rfl⟩
        refine ⟨val p₁, ?_⟩
        rintro _ ⟨Γ, hΓ, rfl⟩
        have hle := le_csSup (distGamma2_bddAbove hp₁.2
          (fun x y _ _ h => filtersCover_disagreeMat_of_zeroDiag hinj hp₁.1.2 x y h))
          ⟨Γ, hΓ.2.2, rfl⟩
        exact (Complex.re_le_norm _).trans hle
      have h2e : val p₂ = hsInnerRe Γ₂ (p₂.1 ⊙ distProj p₂.2) := hΓ₂_val.symm
      have habs := hstep Γ₂ hΓ₂ (p₁.1 ⊙ distProj p₁.2) (p₂.1 ⊙ distProj p₂.2)
      linarith [(abs_le.mp habs).1]
    exact abs_le.mpr ⟨by linarith, h12⟩
  intro p₁ hp₁
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let g : Matrix Dom Dom ℂ × (Dom → ℝ) → ℝ := fun p₂ =>
    ∑ x : Dom, ∑ y : Dom, ‖(p₂.1 ⊙ distProj p₂.2 - p₁.1 ⊙ distProj p₁.2) x y‖
  have hmap_cont : Continuous (fun p : Matrix Dom Dom ℂ × (Dom → ℝ) => p.1 ⊙ distProj p.2) := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    have h1 : Continuous (fun p : Matrix Dom Dom ℂ × (Dom → ℝ) => p.1 x y) :=
      ((continuous_apply y).comp ((continuous_apply x).comp continuous_fst))
    have h2 : Continuous (fun p : Matrix Dom Dom ℂ × (Dom → ℝ) => distProj p.2 x y) :=
      ((continuous_apply y).comp ((continuous_apply x).comp
        (continuous_distProj.comp continuous_snd)))
    exact h1.mul h2
  have hg_cont : Continuous g := by
    have : g = fun p₂ =>
        ∑ x : Dom, ∑ y : Dom, ‖(p₂.1 ⊙ distProj p₂.2) x y - (p₁.1 ⊙ distProj p₁.2) x y‖ := by
      ext p₂; rfl
    rw [this]
    have hterm : ∀ x y : Dom, Continuous (fun p₂ : Matrix Dom Dom ℂ × (Dom → ℝ) =>
        ‖(p₂.1 ⊙ distProj p₂.2) x y - (p₁.1 ⊙ distProj p₁.2) x y‖) := fun x y =>
      (((continuous_apply y).comp ((continuous_apply x).comp hmap_cont)).sub continuous_const).norm
    fun_prop
  have hg0 : g p₁ = 0 := by simp [g]
  have hnhds : {p₂ : Matrix Dom Dom ℂ × (Dom → ℝ) | g p₂ < ε} ∈ nhds p₁ :=
    (isOpen_lt hg_cont continuous_const).mem_nhds (by simpa [hg0] using hε)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with p₂ hp₂_lt hp₂_mem
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hval_diff p₂ hp₂_mem p₁ hp₁) hp₂_lt

/-- Homogeneous quotient formulation in `lem:equiv-avg-gamma2-query`: for `|Dom| ≥ 2` and nonempty
`ι`, maximizing `hsInnerRe Γ (B ⊙ distProj μ) / max_i ‖Γ ⊙ Δ_i‖` over nonzero zero-diagonal
Hermitian `Γ` equals `distGamma2 μ B (disagreeMat inp)` and is attained. -/
theorem equiv_avg_gamma2_query_quotient [Fintype ι] [Nonempty ι]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (hcard : ∃ x y : Dom, x ≠ y)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {B : Matrix Dom Dom ℂ} (hB : B.IsHermitian) (hBdiag : ∀ x : Dom, B x x = 0) :
    let maxNorm : Matrix Dom Dom ℂ → ℝ := fun Γ =>
      Finset.univ.sup' Finset.univ_nonempty fun i : ι => opNorm (Γ ⊙ disagreeMat inp i)
    (∀ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 → (∀ x : Dom, Γ x x = 0) → 0 < maxNorm Γ) ∧
    distGamma2 μ B (disagreeMat inp) =
      sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 ∧ Γ.IsHermitian ∧ (∀ x : Dom, Γ x x = 0) ∧
        v = hsInnerRe Γ (B ⊙ distProj μ) / maxNorm Γ} ∧
    ∃ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 ∧ Γ.IsHermitian ∧ (∀ x : Dom, Γ x x = 0) ∧
      hsInnerRe Γ (B ⊙ distProj μ) / maxNorm Γ = distGamma2 μ B (disagreeMat inp) := by
  intro maxNorm
  have hmax_pos : ∀ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 → (∀ x : Dom, Γ x x = 0) → 0 < maxNorm Γ := by
    intro Γ hne hD
    have hex : ∃ x y : Dom, Γ x y ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by ext x y; exact hall x y)
    obtain ⟨x, y, hxy_ne⟩ := hex
    have hxy : x ≠ y := by rintro rfl; exact hxy_ne (hD x)
    have hex_i : ∃ i : ι, inp x i ≠ inp y i := by
      by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
    obtain ⟨i, hi⟩ := hex_i
    have hpos : 0 < opNorm (Γ ⊙ disagreeMat inp i) := by
      have h1 : 0 < ‖Γ x y‖ := norm_pos_iff.mpr hxy_ne
      have h2 := opNorm_entry_le (Γ ⊙ disagreeMat inp i) x y
      have hent : (Γ ⊙ disagreeMat inp i) x y = Γ x y := by
        simp [Matrix.hadamard_apply, disagreeMat_apply, hi]
      rw [hent] at h2
      linarith
    exact lt_of_lt_of_le hpos (Finset.le_sup' (fun j => opNorm (Γ ⊙ disagreeMat inp j))
      (Finset.mem_univ i))
  have hcov : FiltersCoverSupport μ B (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hBdiag x y h
  obtain ⟨_, _, hL_all, _⟩ := equiv_avg_gamma2_query hinj
  obtain ⟨hL_eq, Γopt, hΓopt_mem, hΓopt_val⟩ := hL_all μ hμ B hB hBdiag
  -- Nonzero witness Γ_wit attaining distGamma2 μ B Δ
  obtain ⟨x₀, y₀, hxy₀⟩ := hcard
  have hex_wit : ∃ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 ∧ Γ.IsHermitian ∧ (∀ x : Dom, Γ x x = 0) ∧
      hsInnerRe Γ (B ⊙ distProj μ) / maxNorm Γ = distGamma2 μ B (disagreeMat inp) := by
    by_cases hzero : distGamma2 μ B (disagreeMat inp) = 0
    · let E : Matrix Dom Dom ℂ := Matrix.of fun a b =>
        if (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀) then (1 : ℂ) else 0
      have hE_ne : E ≠ 0 := by
        intro h0
        have := congrFun (congrFun h0 x₀) y₀
        simp [E] at this
      have hE_herm : E.IsHermitian := by
        ext a b
        simp only [conjTranspose_apply, E, Matrix.of_apply]
        by_cases h1 : (b = x₀ ∧ a = y₀) ∨ (b = y₀ ∧ a = x₀)
        · have h2 : (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀) := by tauto
          simp [h1, h2]
        · have h2 : ¬((a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀)) := by tauto
          simp [h1, h2]
      have hE_diag : ∀ x : Dom, E x x = 0 := fun x => by
        simp only [E, Matrix.of_apply]
        have : ¬((x = x₀ ∧ x = y₀) ∨ (x = y₀ ∧ x = x₀)) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact hxy₀ h
          · exact hxy₀ h.symm
        simp [this]
      have hMpos : 0 < maxNorm E := hmax_pos E hE_ne hE_diag
      have hval0 : hsInnerRe E (B ⊙ distProj μ) = 0 := by
        have hEn : (((maxNorm E)⁻¹ : ℝ) : ℂ) • E ∈ queryAdvSet inp := by
          refine ⟨?_, fun x => by simp [hE_diag x], fun i => ?_⟩
          · ext a b
            have hab := congrFun (congrFun hE_herm.eq a) b
            simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal] at hab ⊢
            rw [hab]
          · have heq : ((((maxNorm E)⁻¹ : ℝ) : ℂ) • E) ⊙ disagreeMat inp i =
                (((maxNorm E)⁻¹ : ℝ) : ℂ) • (E ⊙ disagreeMat inp i) := by
              ext a b; simp [Matrix.hadamard_apply, mul_assoc]
            rw [heq, opNorm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hMpos))]
            have hle := Finset.le_sup' (fun j => opNorm (E ⊙ disagreeMat inp j)) (Finset.mem_univ i)
            calc (maxNorm E)⁻¹ * opNorm (E ⊙ disagreeMat inp i)
                ≤ (maxNorm E)⁻¹ * maxNorm E :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hMpos))
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hMpos)
        have hle1 : hsInnerRe ((((maxNorm E)⁻¹ : ℝ) : ℂ) • E) (B ⊙ distProj μ) ≤ 0 := by
          rw [← hzero]
          exact (Complex.re_le_norm _).trans
            (le_csSup (distGamma2_bddAbove hμ hcov) ⟨_, hEn.2.2, rfl⟩)
        have hEn_neg : (((maxNorm E)⁻¹ : ℝ) : ℂ) • (-E) ∈ queryAdvSet inp := by
          refine ⟨?_, fun x => by simp [hE_diag x], fun i => ?_⟩
          · ext a b
            have hab := congrFun (congrFun hE_herm.neg.eq a) b
            simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal] at hab ⊢
            rw [hab]
          · have heq : ((((maxNorm E)⁻¹ : ℝ) : ℂ) • (-E)) ⊙ disagreeMat inp i =
                -(((((maxNorm E)⁻¹ : ℝ) : ℂ) • E) ⊙ disagreeMat inp i) := by
              ext a b; simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.neg_apply,
                smul_eq_mul]; ring
            rw [heq, opNorm_neg]
            exact hEn.2.2 i
        have hle2 : hsInnerRe ((((maxNorm E)⁻¹ : ℝ) : ℂ) • (-E)) (B ⊙ distProj μ) ≤ 0 := by
          rw [← hzero]
          exact (Complex.re_le_norm _).trans
            (le_csSup (distGamma2_bddAbove hμ hcov) ⟨_, hEn_neg.2.2, rfl⟩)
        have hs1 : hsInnerRe ((((maxNorm E)⁻¹ : ℝ) : ℂ) • E) (B ⊙ distProj μ) =
            (maxNorm E)⁻¹ * hsInnerRe E (B ⊙ distProj μ) := by
          simp only [hsInnerRe_def]
          rw [hsInner_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hs2 : hsInnerRe ((((maxNorm E)⁻¹ : ℝ) : ℂ) • (-E)) (B ⊙ distProj μ) =
            -((maxNorm E)⁻¹ * hsInnerRe E (B ⊙ distProj μ)) := by
          simp only [hsInnerRe_def]
          have hneg : hsInner (-E) (B ⊙ distProj μ) = -hsInner E (B ⊙ distProj μ) := by
            simp [hsInner_def]
          rw [hsInner_smul_left, hneg, Complex.star_def, Complex.conj_ofReal,
            mul_neg, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        have hinv_pos : 0 < (maxNorm E)⁻¹ := inv_pos.mpr hMpos
        nlinarith
      exact ⟨E, hE_ne, hE_herm, hE_diag, by simp [hval0, hzero]⟩
    · have hpos : 0 < distGamma2 μ B (disagreeMat inp) :=
        lt_of_le_of_ne (distGamma2_nonneg hμ hcov) (Ne.symm hzero)
      have hΓopt_ne : Γopt ≠ 0 := by
        intro h0
        rw [h0] at hΓopt_val
        simp [hsInnerRe_def, hsInner_def] at hΓopt_val
        linarith
      have hMpos : 0 < maxNorm Γopt := hmax_pos Γopt hΓopt_ne hΓopt_mem.2.1
      have hMle1 : maxNorm Γopt ≤ 1 := Finset.sup'_le _ _ fun i _ => hΓopt_mem.2.2 i
      have hle_dg : hsInnerRe Γopt (B ⊙ distProj μ) / maxNorm Γopt ≤
          distGamma2 μ B (disagreeMat inp) := by
        let Γ' : Matrix Dom Dom ℂ := (((maxNorm Γopt)⁻¹ : ℝ) : ℂ) • Γopt
        have hΓ'_feas : ∀ i : ι, opNorm (Γ' ⊙ disagreeMat inp i) ≤ 1 := fun i => by
          have heq : Γ' ⊙ disagreeMat inp i =
              (((maxNorm Γopt)⁻¹ : ℝ) : ℂ) • (Γopt ⊙ disagreeMat inp i) := by
            ext a b; simp [Γ', Matrix.hadamard_apply, mul_assoc]
          rw [heq, opNorm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hMpos))]
          have hle := Finset.le_sup' (fun j => opNorm (Γopt ⊙ disagreeMat inp j))
            (Finset.mem_univ i)
          calc (maxNorm Γopt)⁻¹ * opNorm (Γopt ⊙ disagreeMat inp i)
              ≤ (maxNorm Γopt)⁻¹ * maxNorm Γopt :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hMpos))
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hMpos)
        have hobj : hsInnerRe Γ' (B ⊙ distProj μ) =
            hsInnerRe Γopt (B ⊙ distProj μ) / maxNorm Γopt := by
          simp only [hsInnerRe_def]
          rw [hsInner_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
        rw [← hobj]
        exact (Complex.re_le_norm _).trans
          (le_csSup (distGamma2_bddAbove hμ hcov) ⟨Γ', hΓ'_feas, rfl⟩)
      have hge_dg : distGamma2 μ B (disagreeMat inp) ≤
          hsInnerRe Γopt (B ⊙ distProj μ) / maxNorm Γopt := by
        rw [← hΓopt_val, le_div_iff₀ hMpos]
        exact mul_le_of_le_one_right (by linarith) hMle1
      exact ⟨Γopt, hΓopt_ne, hΓopt_mem.1, hΓopt_mem.2.1, le_antisymm hle_dg hge_dg⟩
  obtain ⟨Γw, hΓw_ne, hΓw_h, hΓw_d, hΓw_val⟩ := hex_wit
  have hle_Q : ∀ v ∈ {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 ∧ Γ.IsHermitian ∧
      (∀ x : Dom, Γ x x = 0) ∧ v = hsInnerRe Γ (B ⊙ distProj μ) / maxNorm Γ},
      v ≤ distGamma2 μ B (disagreeMat inp) := by
    rintro _ ⟨Γ, hne, _, hD, rfl⟩
    have hMpos : 0 < maxNorm Γ := hmax_pos Γ hne hD
    let Γ' : Matrix Dom Dom ℂ := (((maxNorm Γ)⁻¹ : ℝ) : ℂ) • Γ
    have hΓ'_feas : ∀ i : ι, opNorm (Γ' ⊙ disagreeMat inp i) ≤ 1 := fun i => by
      have heq : Γ' ⊙ disagreeMat inp i =
          (((maxNorm Γ)⁻¹ : ℝ) : ℂ) • (Γ ⊙ disagreeMat inp i) := by
        ext a b; simp [Γ', Matrix.hadamard_apply, mul_assoc]
      rw [heq, opNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hMpos))]
      have hle := Finset.le_sup' (fun j => opNorm (Γ ⊙ disagreeMat inp j)) (Finset.mem_univ i)
      calc (maxNorm Γ)⁻¹ * opNorm (Γ ⊙ disagreeMat inp i)
          ≤ (maxNorm Γ)⁻¹ * maxNorm Γ :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hMpos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hMpos)
    have hobj : hsInnerRe Γ' (B ⊙ distProj μ) = hsInnerRe Γ (B ⊙ distProj μ) / maxNorm Γ := by
      simp only [hsInnerRe_def]
      rw [hsInner_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
    rw [← hobj]
    exact (Complex.re_le_norm _).trans (le_csSup (distGamma2_bddAbove hμ hcov) ⟨Γ', hΓ'_feas, rfl⟩)
  have hbdd_Q : BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ ≠ 0 ∧ Γ.IsHermitian ∧
      (∀ x : Dom, Γ x x = 0) ∧ v = hsInnerRe Γ (B ⊙ distProj μ) / maxNorm Γ} :=
    ⟨distGamma2 μ B (disagreeMat inp), hle_Q⟩
  refine ⟨hmax_pos, ?_, Γw, hΓw_ne, hΓw_h, hΓw_d, hΓw_val⟩
  refine le_antisymm ?_ ?_
  · rw [← hΓw_val]
    exact le_csSup hbdd_Q ⟨Γw, hΓw_ne, hΓw_h, hΓw_d, rfl⟩
  · exact csSup_le ⟨_, Γw, hΓw_ne, hΓw_h, hΓw_d, rfl⟩ hle_Q

end QueryFilters

/-! ### Hybrid lower bound (`prop:hybrid-gamma2`) -/

section HybridLowerBound

variable {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Hybrid lower bound for a concrete `T`-query algorithm (`prop:hybrid-gamma2`):
`distGamma2 μ (allOnes Dom - alg.gramMat) (disagreeMat inp) / 2 ≤ T`. -/
theorem hybrid_gamma2_alg [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {T d : ℕ} (alg : QueryAlgorithm inp T d)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) :
    distGamma2 μ (allOnes Dom - alg.gramMat) (disagreeMat inp) / 2 ≤ (T : ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  have hstep : ∀ (t : ℕ) (ht : t < T),
      ‖hsInner Γ ((alg.gramMatAt t (Nat.le_of_lt ht) - alg.gramMatAt (t + 1) ht) ⊙
        distProj μ)‖ ≤ 2 := fun t ht => by
    obtain ⟨Z, hZpsd, hZsum, hZdiff⟩ := one_query_decomposition alg t ht
    rw [hZdiff]
    have hhad : ((2 : ℂ) • ∑ i : ι, disagreeMat inp i ⊙ Z (some i)) ⊙ distProj μ =
        (2 : ℂ) • ∑ i : ι, disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ) := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_r : hsInner Γ (∑ i : ι, disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ)) =
        ∑ i : ι, hsInner Γ (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ)) := by
      simp only [hsInner_eq_sum, Matrix.sum_apply, Finset.mul_sum]
      calc ∑ x : Dom, ∑ y : Dom, ∑ i : ι,
              star (Γ x y) * (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ)) x y
          = ∑ x : Dom, ∑ i : ι, ∑ y : Dom,
              star (Γ x y) * (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ)) x y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ x : Dom, ∑ y : Dom,
              star (Γ x y) * (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ)) x y :=
            Finset.sum_comm
    rw [hhad, hsInner_smul_right, hsum_r, norm_mul]
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2norm]
    have hsum_le : ‖∑ i : ι, hsInner Γ (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ))‖ ≤ 1 := by
      calc ‖∑ i : ι, hsInner Γ (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ))‖
          ≤ ∑ i : ι, ‖hsInner Γ (disagreeMat inp i ⊙ (Z (some i) ⊙ distProj μ))‖ :=
            norm_sum_le _ _
        _ = ∑ i : ι, ‖hsInner (Γ ⊙ disagreeMat inp i) (Z (some i) ⊙ distProj μ)‖ := by
            refine Finset.sum_congr rfl fun i _ => congrArg norm ?_
            rw [hsInner_eq_sum, hsInner_eq_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hreal : star (disagreeMat inp i x y) = disagreeMat inp i x y := by
              simp only [disagreeMat_apply]; split_ifs <;> simp
            simp only [Matrix.hadamard_apply, star_mul', hreal]; ring
        _ ≤ ∑ i : ι, opNorm (Γ ⊙ disagreeMat inp i) * (Z (some i) ⊙ distProj μ).traceNorm :=
            Finset.sum_le_sum fun i _ => norm_hsInner_le_opNorm_mul_traceNorm _ _
        _ ≤ ∑ i : ι, 1 * (Z (some i) ⊙ distProj μ).traceNorm :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΓ i)
              (Matrix.traceNorm_nonneg _)
        _ = ∑ i : ι, ((Z (some i) ⊙ distProj μ).trace).re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [one_mul, PosSemidef.traceNorm_eq_trace_re
              ((hZpsd (some i)).hadamard (distProj_posSemidef μ))]
        _ ≤ ∑ k : Option ι, ((Z k ⊙ distProj μ).trace).re := by
            rw [Fintype.sum_option]
            have h0_nn : 0 ≤ ((Z none ⊙ distProj μ).trace).re := by
              rw [← PosSemidef.traceNorm_eq_trace_re
                ((hZpsd none).hadamard (distProj_posSemidef μ))]
              exact Matrix.traceNorm_nonneg _
            linarith
        _ = ((alg.gramMatAt t (Nat.le_of_lt ht) ⊙ distProj μ).trace).re := by
            rw [← hZsum]
            have htr : ((∑ k : Option ι, Z k) ⊙ distProj μ).trace =
                ∑ k : Option ι, (Z k ⊙ distProj μ).trace := by
              simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Matrix.sum_apply,
                Finset.sum_mul]
              exact Finset.sum_comm
            rw [htr, Complex.re_sum]
        _ = 1 := by
            have hdiag : ∀ x : Dom, alg.gramMatAt t (Nat.le_of_lt ht) x x = 1 :=
              (alg.gramMatAt_isGramMatrix t (Nat.le_of_lt ht)).2
            simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, distProj_apply,
              ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _), hdiag, one_mul,
              Complex.re_sum, Complex.ofReal_re, hμ.2]
    linarith
  -- Telescope from t = 0 to t = T
  have htele : ∀ (m : ℕ) (hm : m ≤ T),
      ‖hsInner Γ ((alg.gramMatAt 0 (Nat.zero_le T) - alg.gramMatAt m hm) ⊙ distProj μ)‖ ≤
        (m : ℝ) * 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (alg.gramMatAt 0 (Nat.zero_le T) - alg.gramMatAt 0 (Nat.zero_le T)) ⊙ distProj μ =
          0 := by ext x y; simp
      rw [h0]; simp [hsInner_def]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ T := Nat.le_of_succ_le hk
      have hsplit :
          (alg.gramMatAt 0 (Nat.zero_le T) - alg.gramMatAt (k + 1) hk) ⊙ distProj μ =
          (alg.gramMatAt 0 (Nat.zero_le T) - alg.gramMatAt k hk_le) ⊙ distProj μ +
          (alg.gramMatAt k hk_le - alg.gramMatAt (k + 1) hk) ⊙ distProj μ := by
        ext x y; simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply]; ring
      rw [hsplit, hsInner_add_right]
      calc ‖hsInner Γ ((alg.gramMatAt 0 (Nat.zero_le T) - alg.gramMatAt k hk_le) ⊙ distProj μ) +
            hsInner Γ ((alg.gramMatAt k hk_le - alg.gramMatAt (k + 1) hk) ⊙ distProj μ)‖
          ≤ ‖hsInner Γ ((alg.gramMatAt 0 (Nat.zero_le T) - alg.gramMatAt k hk_le) ⊙ distProj μ)‖ +
            ‖hsInner Γ ((alg.gramMatAt k hk_le - alg.gramMatAt (k + 1) hk) ⊙ distProj μ)‖ :=
            norm_add_le _ _
        _ ≤ (k : ℝ) * 2 + 2 := add_le_add (ih hk_le) (hstep k hk)
        _ = ((k + 1 : ℕ) : ℝ) * 2 := by push_cast; ring
  have hfinal := htele T le_rfl
  rwa [QueryAlgorithm.gramMatAt_zero, show alg.gramMatAt T le_rfl = alg.gramMat from rfl] at hfinal

/-- Proposition 4.7 (`prop:hybrid-gamma2`): for any Gram matrix `Ψ` generatable from `J`,
`distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) / 2 ≤ gramQueryComplexity inp Ψ`. -/
theorem hybrid_gamma2 [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Ψ : Matrix Dom Dom ℂ} (hgen : ∃ T : ℕ, CanConvert inp (allOnes Dom) Ψ T) :
    distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) / 2 ≤
      (gramQueryComplexity inp Ψ : ℝ) := by
  have hmem : CanConvert inp (allOnes Dom) Ψ (gramQueryComplexity inp Ψ) :=
    Nat.sInf_mem (show {T : ℕ | CanConvert inp (allOnes Dom) Ψ T}.Nonempty from hgen)
  obtain ⟨d, alg, halg⟩ := (canConvert_allOnes_iff inp Ψ (gramQueryComplexity inp Ψ)).mp hmem
  have h := hybrid_gamma2_alg alg hμ
  rwa [halg] at h

end HybridLowerBound

/-! ### Support restriction of root fidelity and upper bound (`prop:distalg-from-avggamma2`) -/

section DistAlgUpperBound

variable {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Helper: root fidelity is invariant under reindexing by an equivalence `e : α ≃ β`. -/
private lemma rootFidelity_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {A B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity (A.submatrix e e) (B.submatrix e e) = rootFidelity A B := by
  have hsqrt : ∀ {X : Matrix β β ℂ}, X.PosSemidef →
      CFC.sqrt (X.submatrix e e) = (CFC.sqrt X).submatrix e e := fun {X} hX => by
    have hsq_psd : ((CFC.sqrt X).submatrix e e).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).submatrix e
    apply CFC.sqrt_unique _ hsq_psd.nonneg
    rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self X hX.nonneg]
  unfold rootFidelity
  rw [hsqrt hA, hsqrt hB, Matrix.submatrix_mul_equiv, traceNorm_submatrix_equiv e]

/-- Support restriction for root fidelity: if `S` contains the support of `μ` and `A, B` are PSD,
then `rootFidelity (A ⊙ distProj μ) (B ⊙ distProj μ)` equals the root fidelity of the principal
submatrices restricted to `S`. -/
lemma rootFidelity_support_restriction {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {A B : Matrix Dom Dom ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (S : Set Dom) [Fintype S] [DecidableEq S]
    (hS : ∀ x : Dom, 0 < μ x → x ∈ S) :
    rootFidelity (A ⊙ distProj μ) (B ⊙ distProj μ) =
      rootFidelity ((A.submatrix Subtype.val Subtype.val) ⊙ distProj (fun s : S => μ s.1))
        ((B.submatrix Subtype.val Subtype.val) ⊙ distProj (fun s : S => μ s.1)) := by
  classical
  let e : S ⊕ (Sᶜ : Set Dom) ≃ Dom := Equiv.Set.sumCompl S
  have he_inl : ∀ s : S, e (Sum.inl s) = s.1 := fun _ => rfl
  have he_inr : ∀ sc : (Sᶜ : Set Dom), e (Sum.inr sc) = sc.1 := fun _ => rfl
  have hAμ : (A ⊙ distProj μ).PosSemidef := hA.hadamard (distProj_posSemidef μ)
  have hBμ : (B ⊙ distProj μ).PosSemidef := hB.hadamard (distProj_posSemidef μ)
  let AS : Matrix S S ℂ := (A.submatrix Subtype.val Subtype.val) ⊙ distProj (fun s : S => μ s.1)
  let BS : Matrix S S ℂ := (B.submatrix Subtype.val Subtype.val) ⊙ distProj (fun s : S => μ s.1)
  have hzero_out : ∀ x : Dom, x ∉ S → μ x = 0 := fun x hx =>
    le_antisymm (not_lt.mp fun hp => hx (hS x hp)) (hμ.1 x)
  have hblkA : (A ⊙ distProj μ).submatrix e e =
      Matrix.fromBlocks AS 0 0 (0 : Matrix (Sᶜ : Set Dom) (Sᶜ : Set Dom) ℂ) := by
    ext p q
    rcases p with s | sc <;> rcases q with t | tc
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, he_inl,
        AS, Matrix.hadamard_apply, distProj_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, he_inl, he_inr,
        Matrix.hadamard_apply, distProj_apply, hzero_out tc.1 tc.2, Real.sqrt_zero,
        mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, he_inl, he_inr,
        Matrix.hadamard_apply, distProj_apply, hzero_out sc.1 sc.2, Real.sqrt_zero,
        zero_mul, mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr,
        Matrix.hadamard_apply, distProj_apply, hzero_out sc.1 sc.2, Real.sqrt_zero,
        zero_mul, mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
  have hblkB : (B ⊙ distProj μ).submatrix e e =
      Matrix.fromBlocks BS 0 0 (0 : Matrix (Sᶜ : Set Dom) (Sᶜ : Set Dom) ℂ) := by
    ext p q
    rcases p with s | sc <;> rcases q with t | tc
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, he_inl,
        BS, Matrix.hadamard_apply, distProj_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, he_inl, he_inr,
        Matrix.hadamard_apply, distProj_apply, hzero_out tc.1 tc.2, Real.sqrt_zero,
        mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, he_inl, he_inr,
        Matrix.hadamard_apply, distProj_apply, hzero_out sc.1 sc.2, Real.sqrt_zero,
        zero_mul, mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr,
        Matrix.hadamard_apply, distProj_apply, hzero_out sc.1 sc.2, Real.sqrt_zero,
        zero_mul, mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
  have hAS_psd : AS.PosSemidef :=
    (hA.submatrix Subtype.val).hadamard (distProj_posSemidef (fun s : S => μ s.1))
  have hBS_psd : BS.PosSemidef :=
    (hB.submatrix Subtype.val).hadamard (distProj_posSemidef (fun s : S => μ s.1))
  rw [← rootFidelity_submatrix_equiv e hAμ hBμ, hblkA, hblkB,
    rootFidelity_fromBlocks_zero hAS_psd hBS_psd Matrix.PosSemidef.zero Matrix.PosSemidef.zero]
  have hrf0 : rootFidelity (0 : Matrix (Sᶜ : Set Dom) (Sᶜ : Set Dom) ℂ) 0 = 0 := by
    unfold rootFidelity
    have h0 : CFC.sqrt (0 : Matrix (Sᶜ : Set Dom) (Sᶜ : Set Dom) ℂ) = 0 := by
      apply CFC.sqrt_unique _ Matrix.PosSemidef.zero.nonneg
      simp
    rw [h0, Matrix.mul_zero, Matrix.traceNorm_zero]
  rw [hrf0, add_zero]

/-- Proposition 4.8 (`prop:distalg-from-avggamma2`): for any injective input map
`inp : Dom → ι → Bool`, probability distribution `μ`, Gram matrices `Φ, Ψ`, and fidelity parameter
`α ∈ (0, 1)`, there exists a Gram matrix `Ψ'` such that
`rootFidelity (Ψ' ⊙ distProj μ) (Ψ ⊙ distProj μ) ≥ α` and
`stateConvQueryComplexity inp Φ Ψ' ≤ (2 / (1 - α)) * distGamma2 μ (Φ - Ψ) (disagreeMat inp)`
(witnessed by an explicit `T`-query conversion `CanConvert inp Φ Ψ' T`). -/
theorem distalg_from_avggamma2 [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Φ Ψ : Matrix Dom Dom ℂ} (hΦ : IsGramMatrix Φ) (hΨ : IsGramMatrix Ψ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Ψ' : Matrix Dom Dom ℂ, IsGramMatrix Ψ' ∧
      α ≤ rootFidelity (Ψ' ⊙ distProj μ) (Ψ ⊙ distProj μ) ∧
      ∃ T : ℕ, CanConvert inp Φ Ψ' T ∧
        (T : ℝ) ≤ (2 / (1 - α)) * distGamma2 μ (Φ - Ψ) (disagreeMat inp) ∧
        (stateConvQueryComplexity inp Φ Ψ' : ℝ) ≤
          (2 / (1 - α)) * distGamma2 μ (Φ - Ψ) (disagreeMat inp) := by
  classical
  have h1mα : 0 < 1 - α := by linarith
  have hΦΨ_diag : ∀ x : Dom, (Φ - Ψ) x x = 0 := fun x => by
    simp [hΦ.2 x, hΨ.2 x]
  have hcov : FiltersCoverSupport μ (Φ - Ψ) (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hΦΨ_diag x y h
  set γ : ℝ := distGamma2 μ (Φ - Ψ) (disagreeMat inp)
  have hγ_nn : 0 ≤ γ := distGamma2_nonneg hμ hcov
  by_cases hsmall : γ ≤ 1 - α
  · -- Zero-query case: take Ψ' = Φ, T = 0
    have hCan0 : CanConvert inp Φ Φ 0 := by
      obtain ⟨φ₀, hφ₀⟩ := exists_gram_vectors hΦ.1
      let d : ℕ := Fintype.card Dom
      let eDom : Dom ≃ Fin d := Fintype.equivFin Dom
      let alg0 : QueryAlgorithm inp 0 d :=
        { unitaries := fun _ => 1
          unitary_mem := fun _ => Submonoid.one_mem _ }
      let φ : Dom → EuclideanSpace ℂ (Option ι × Fin (d + 1)) := fun x =>
        WithLp.toLp 2 fun p =>
          match p.1 with
          | none => if hp : p.2.1 < d then (φ₀ x).ofLp (eDom.symm ⟨p.2.1, hp⟩) else 0
          | some _ => 0
      have hφ_gram : ∀ x y : Dom, inner ℂ (φ x) (φ y) = Φ x y := fun x y => by
        rw [← hφ₀ x y, inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left,
          dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_option]
        simp only [Pi.star_apply]
        have hsome : ∑ i : ι, ∑ j : Fin (d + 1),
            star ((φ x).ofLp (some i, j)) * (φ y).ofLp (some i, j) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [φ]
        rw [hsome, add_zero]
        rw [Fin.sum_univ_castSucc]
        have hlast : star ((φ x).ofLp (none, Fin.last d)) * (φ y).ofLp (none, Fin.last d) = 0 := by
          simp [φ]
        rw [hlast, add_zero]
        refine Fintype.sum_equiv eDom.symm _ _ fun j => ?_
        simp [φ]
      refine ⟨d, alg0, φ, hφ_gram, fun x y => ?_⟩
      have htot : ∀ z : Dom, alg0.totalUnitary z = 1 := fun z => rfl
      simp [htot, applyMat_one, hφ_gram]
    have hdmΦ : IsDensityMatrix (Φ ⊙ distProj μ) :=
      ⟨hΦ.1.hadamard (distProj_posSemidef μ), by
        simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, distProj_apply,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _), hΦ.2, one_mul,
          ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]⟩
    have hdmΨ : IsDensityMatrix (Ψ ⊙ distProj μ) :=
      ⟨hΨ.1.hadamard (distProj_posSemidef μ), by
        simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, distProj_apply,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _), hΨ.2, one_mul,
          ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]⟩
    have hFvdG := (fuchs_van_de_graaf_priors hdmΦ hdmΨ
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).1
    have hhalf_tr : (((1 / 2 : ℝ) : ℂ) • (Φ ⊙ distProj μ) -
        ((1 / 2 : ℝ) : ℂ) • (Ψ ⊙ distProj μ)).traceNorm =
        (1 / 2 : ℝ) * ((Φ - Ψ) ⊙ distProj μ).traceNorm := by
      have heq : ((1 / 2 : ℝ) : ℂ) • (Φ ⊙ distProj μ) -
          ((1 / 2 : ℝ) : ℂ) • (Ψ ⊙ distProj μ) =
          ((1 / 2 : ℝ) : ℂ) • ((Φ - Ψ) ⊙ distProj μ) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply,
          smul_eq_mul]; ring
      rw [heq, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hsqrt4 : 2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 := by
      have : (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by norm_num)]; norm_num
    have htr_le : ((Φ - Ψ) ⊙ distProj μ).traceNorm ≤ γ * 1 :=
      traceNorm_le_distGamma2_mul_bound hμ hcov zero_lt_one (gamma2_disagreeMat_le_one inp)
    have hfid : α ≤ rootFidelity (Φ ⊙ distProj μ) (Ψ ⊙ distProj μ) := by
      rw [hhalf_tr, hsqrt4, one_mul] at hFvdG
      linarith
    have hsc0 : stateConvQueryComplexity inp Φ Φ ≤ 0 := Nat.sInf_le hCan0
    refine ⟨Φ, hΦ, hfid, 0, hCan0, ?_, ?_⟩
    · exact Nat.cast_zero (R := ℝ) ▸ mul_nonneg (div_nonneg (by norm_num) (le_of_lt h1mα)) hγ_nn
    · have h0 : stateConvQueryComplexity inp Φ Φ = 0 := Nat.eq_zero_of_le_zero hsc0
      rw [h0]
      exact Nat.cast_zero (R := ℝ) ▸ mul_nonneg (div_nonneg (by norm_num) (le_of_lt h1mα)) hγ_nn
  · -- Main case: 1 - α < γ
    push Not at hsmall
    -- Restrict to support S = {x | 0 < μ x}
    let S : Set Dom := {x : Dom | 0 < μ x}
    let μS : S → ℝ := fun s => μ s.1
    let inpS : S → ι → Bool := fun s => inp s.1
    let ΦS : Matrix S S ℂ := Φ.submatrix Subtype.val Subtype.val
    let ΨS : Matrix S S ℂ := Ψ.submatrix Subtype.val Subtype.val
    have hμS_pos : ∀ s : S, 0 < μS s := fun s => s.2
    have hμS : IsProbDist μS := by
      refine ⟨fun s => le_of_lt s.2, ?_⟩
      have hsub : Finset.univ.image (Subtype.val : S → Dom) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_image (f := μ) (fun _ _ _ _ h => Subtype.ext h)]
      have heq : ∑ x ∈ Finset.univ.image (Subtype.val : S → Dom), μ x = ∑ x : Dom, μ x := by
        refine Finset.sum_subset hsub fun x _ hx => ?_
        by_contra hne
        have hpos : 0 < μ x := lt_of_le_of_ne (hμ.1 x) (Ne.symm hne)
        exact hx (Finset.mem_image.mpr ⟨⟨x, hpos⟩, Finset.mem_univ _, rfl⟩)
      exact heq.trans hμ.2
    have hΦS : IsGramMatrix ΦS := ⟨hΦ.1.submatrix Subtype.val, fun s => hΦ.2 s.1⟩
    have hΨS : IsGramMatrix ΨS := ⟨hΨ.1.submatrix Subtype.val, fun s => hΨ.2 s.1⟩
    have hdg_S : distGamma2 μS (ΦS - ΨS) (disagreeMat inpS) = γ := by
      obtain ⟨h1, h2⟩ := distGamma2_support_restriction hμ hcov S (fun _ hx => hx)
      have hsub_eq : (Φ - Ψ).submatrix Subtype.val Subtype.val = ΦS - ΨS := rfl
      have hdis_eq : (fun i : ι => (disagreeMat inp i).submatrix Subtype.val Subtype.val) =
          disagreeMat inpS := by
        funext i; ext s t; rfl
      rw [hsub_eq, hdis_eq] at h2
      exact (h1.trans h2).symm
    have hcovS : FiltersCoverSupport μS (ΦS - ΨS) (disagreeMat inpS) := by
      intro s t hs ht hne
      exact hcov s.1 t.1 hs ht hne
    have hB_herm : (ΦS - ΨS).IsHermitian := hΦS.1.isHermitian.sub hΨS.1.isHermitian
    have hZ_herm : ∀ i : ι, (disagreeMat inpS i).IsHermitian := disagreeMat_isHermitian inpS
    have hZ_real : ∀ i : ι, IsRealMatrix (disagreeMat inpS i) := fun i s t => by
      simp only [disagreeMat_apply]; split_ifs <;> simp
    obtain ⟨_, _, _, _, ⟨d_vec, u, v, huv_feas, huv_val⟩⟩ :=
      equiv_avg_gamma2 hμS hB_herm hZ_herm hZ_real hcovS
    rw [hdg_S] at huv_val
    -- Build PSD X_i from κ_i(s) = (u_i(s)+v_i(s))/2 ⊕ (-1)^{s_i} (u_i(s)-v_i(s))/2
    let sgn : S → ι → ℂ := fun s i => if inpS s i then (-1 : ℂ) else (1 : ℂ)
    let κvec : ι → S → EuclideanSpace ℂ (Fin d_vec ⊕ Fin d_vec) := fun i s =>
      WithLp.toLp 2 fun k =>
        match k with
        | Sum.inl j => ((u i s).ofLp j + (v i s).ofLp j) / 2
        | Sum.inr j => sgn s i * (((u i s).ofLp j - (v i s).ofLp j) / 2)
    let X : ι → Matrix S S ℂ := fun i => Matrix.of fun s t => inner ℂ (κvec i s) (κvec i t)
    have hXpsd : ∀ i : ι, (X i).PosSemidef := fun i => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext s t; simp [X, conjTranspose_apply, inner_conj_symm], fun z => ?_⟩
      have hsum : star z ⬝ᵥ (X i *ᵥ z) =
          ∑ k : Fin d_vec ⊕ Fin d_vec,
            star (∑ s : S, z s * (κvec i s).ofLp k) * (∑ t : S, z t * (κvec i t).ofLp k) := by
        simp only [dotProduct, Matrix.mulVec, X, Matrix.of_apply, Pi.star_apply,
          inner_eq_star_dotProduct_left, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
        have h1 : ∀ s : S,
            (∑ t : S, ∑ k : Fin d_vec ⊕ Fin d_vec,
              star (z s) * (star ((κvec i s).ofLp k) * (κvec i t).ofLp k * z t)) =
            ∑ k : Fin d_vec ⊕ Fin d_vec, ∑ t : S,
              star (z s) * star ((κvec i s).ofLp k) * (z t * (κvec i t).ofLp k) := fun s => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
        calc ∑ s : S, ∑ t : S, ∑ k : Fin d_vec ⊕ Fin d_vec,
                star (z s) * (star ((κvec i s).ofLp k) * (κvec i t).ofLp k * z t)
            = ∑ s : S, ∑ k : Fin d_vec ⊕ Fin d_vec, ∑ t : S,
                star (z s) * star ((κvec i s).ofLp k) * (z t * (κvec i t).ofLp k) :=
              Finset.sum_congr rfl fun s _ => h1 s
          _ = ∑ k : Fin d_vec ⊕ Fin d_vec, ∑ s : S, ∑ t : S,
                star (z s) * star ((κvec i s).ofLp k) * (z t * (κvec i t).ofLp k) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => by rw [Finset.sum_comm]
      rw [hsum]
      exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _
    have hX_off : ∀ (i : ι) (s t : S), inpS s i ≠ inpS t i →
        X i s t = (inner ℂ (u i s) (v i t) + inner ℂ (v i s) (u i t)) / 2 := fun i s t hne => by
      have hsgn_prod : star (sgn s i) * sgn t i = -1 := by
        simp only [sgn]
        cases hs : inpS s i <;> cases ht : inpS t i
        · exact (hne (hs.trans ht.symm)).elim
        · simp
        · simp
        · exact (hne (hs.trans ht.symm)).elim
      simp only [X, Matrix.of_apply, inner_eq_star_dotProduct_left, dotProduct,
        Fintype.sum_sum_type,
        Pi.star_apply, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change star (((u i s).ofLp j + (v i s).ofLp j) / 2) *
          (((u i t).ofLp j + (v i t).ofLp j) / 2) +
        star (sgn s i * (((u i s).ofLp j - (v i s).ofLp j) / 2)) *
          (sgn t i * (((u i t).ofLp j - (v i t).ofLp j) / 2)) =
        (star ((u i s).ofLp j) * (v i t).ofLp j + star ((v i s).ofLp j) * (u i t).ofLp j) / 2
      have h2 : star (2 : ℂ) = 2 := by simp
      simp only [star_div₀, star_add, star_sub, star_mul', h2]
      have hfactor : star (sgn s i) * ((star ((u i s).ofLp j) - star ((v i s).ofLp j)) / 2) *
          (sgn t i * (((u i t).ofLp j - (v i t).ofLp j) / 2)) =
          (star (sgn s i) * sgn t i) *
            (((star ((u i s).ofLp j) - star ((v i s).ofLp j)) / 2) *
              (((u i t).ofLp j - (v i t).ofLp j) / 2)) := by ring
      rw [hfactor, hsgn_prod]
      ring
    have hX_decomp : ΦS - ΨS = ∑ i : ι, disagreeMat inpS i ⊙ X i := by
      ext s t
      have h1 := huv_feas s t (hμS_pos s) (hμS_pos t)
      have h2 := congrArg star (huv_feas t s (hμS_pos t) (hμS_pos s))
      have hB_st : star ((ΦS - ΨS) t s) = (ΦS - ΨS) s t := by
        simpa [conjTranspose_apply] using congrFun (congrFun hB_herm.eq s) t
      rw [hB_st, star_sum] at h2
      have h2' : (ΦS - ΨS) s t = ∑ i : ι, disagreeMat inpS i s t * inner ℂ (v i s) (u i t) := by
        rw [h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul', Complex.star_def, inner_conj_symm]
        have hd_sym : star (disagreeMat inpS i t s) = disagreeMat inpS i s t := by
          simp only [disagreeMat_apply]
          by_cases h : inpS t i ≠ inpS s i
          · simp [h, Ne.symm h]
          · push Not at h; simp [h]
        rw [← Complex.star_def, hd_sym]
      simp only [Matrix.sum_apply, Matrix.hadamard_apply]
      calc (ΦS - ΨS) s t
          = ((ΦS - ΨS) s t + (ΦS - ΨS) s t) / 2 := by ring
        _ = ((∑ i : ι, disagreeMat inpS i s t * inner ℂ (u i s) (v i t)) +
              (∑ i : ι, disagreeMat inpS i s t * inner ℂ (v i s) (u i t))) / 2 := by
            rw [← h1, ← h2']
        _ = ∑ i : ι, disagreeMat inpS i s t * X i s t := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hne : inpS s i ≠ inpS t i
            · have hdi : disagreeMat inpS i s t = 1 := by simp [disagreeMat_apply, hne]
              rw [hX_off i s t hne, hdi]
              ring
            · push Not at hne
              simp [disagreeMat_apply, hne]
    have hX_diag : ∀ (i : ι) (s : S), (X i s s).re = (‖u i s‖ ^ 2 + ‖v i s‖ ^ 2) / 2 :=
      fun i s => by
      have hss : X i s s = ((‖κvec i s‖ ^ 2 : ℝ) : ℂ) := by
        simp only [X, Matrix.of_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      rw [hss, Complex.ofReal_re, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖((u i s).ofLp j + (v i s).ofLp j) / 2‖ ^ 2 +
        ‖sgn s i * (((u i s).ofLp j - (v i s).ofLp j) / 2)‖ ^ 2 =
        (‖(u i s).ofLp j‖ ^ 2 + ‖(v i s).ofLp j‖ ^ 2) / 2
      have hsgn_norm : ‖sgn s i‖ = 1 := by
        simp only [sgn]; cases inpS s i <;> simp
      rw [norm_mul, hsgn_norm, one_mul, norm_div, norm_div,
        show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow, div_pow, ← add_div]
      have hpar := parallelogram_law_with_norm ℂ ((u i s).ofLp j) ((v i s).ofLp j)
      have hpar' : ‖(u i s).ofLp j + (v i s).ofLp j‖ ^ 2 + ‖(u i s).ofLp j - (v i s).ofLp j‖ ^ 2 =
          2 * ‖(u i s).ofLp j‖ ^ 2 + 2 * ‖(v i s).ofLp j‖ ^ 2 := by
        have h1 : ‖(u i s).ofLp j + (v i s).ofLp j‖ * ‖(u i s).ofLp j + (v i s).ofLp j‖ =
            ‖(u i s).ofLp j + (v i s).ofLp j‖ ^ 2 := (sq _).symm
        have h2 : ‖(u i s).ofLp j - (v i s).ofLp j‖ * ‖(u i s).ofLp j - (v i s).ofLp j‖ =
            ‖(u i s).ofLp j - (v i s).ofLp j‖ ^ 2 := (sq _).symm
        have h3 : ‖(u i s).ofLp j‖ * ‖(u i s).ofLp j‖ = ‖(u i s).ofLp j‖ ^ 2 := (sq _).symm
        have h4 : ‖(v i s).ofLp j‖ * ‖(v i s).ofLp j‖ = ‖(v i s).ofLp j‖ ^ 2 := (sq _).symm
        linarith
      linarith
    have hX_tr : ∑ i : ι, ((X i ⊙ distProj μS).trace).re = γ := by
      rw [← huv_val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, distProj_apply,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hμS.1 _), Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hX_diag i s]; ring
    -- Apply catalyst_state_conversion on S with r = 1 and T = ⌈γ / (1 - α)⌉
    let T : ℕ := Nat.ceil (γ / (1 - α))
    have hratio_gt1 : 1 < γ / (1 - α) := (one_lt_div h1mα).mpr hsmall
    have hT_ge1 : 1 ≤ T := by
      have : (1 : ℝ) < (T : ℝ) := lt_of_lt_of_le hratio_gt1 (Nat.le_ceil _)
      exact_mod_cast le_of_lt this
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
    have hT_le : (T : ℝ) ≤ (2 / (1 - α)) * γ := by
      have hceil : (T : ℝ) < γ / (1 - α) + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2eq : (2 / (1 - α)) * γ = γ / (1 - α) + γ / (1 - α) := by ring
      linarith
    have hdom : ((((1 : ℝ) - 1) / 2 : ℝ) : ℂ) • (∑ i : ι, X i) ≤ ΨS := by
      simp only [sub_self, zero_div, Complex.ofReal_zero, zero_smul]
      exact Matrix.nonneg_iff_posSemidef.mpr hΨS.1
    obtain ⟨Ψ'S, hΨ'S_gram, hCanS, hfidS, _⟩ :=
      catalyst_state_conversion hμS hΦS hΨS hXpsd (le_refl (1 : ℝ)) hX_decomp hdom T hT_ge1
    have hgeom : (∑ j ∈ Finset.range T, (1 : ℝ) ^ j) = (T : ℝ) := by simp
    rw [hgeom, hX_tr] at hfidS
    have hfidS_ge : α ≤ rootFidelity (Ψ'S ⊙ distProj μS) (ΨS ⊙ distProj μS) := by
      have hle_T : γ / (1 - α) ≤ (T : ℝ) := Nat.le_ceil _
      have hdiv : γ / (T : ℝ) ≤ 1 - α := by
        rw [div_le_iff₀ hT_pos]
        have := (div_le_iff₀ h1mα).mp hle_T
        linarith
      linarith
    -- Lift (algS, φS) from S to all of Dom
    obtain ⟨dS, algS, φS, hφS_gram, hψS_gram⟩ := hCanS
    obtain ⟨φ_all0, hφ_all0⟩ := exists_gram_vectors hΦ.1
    let d_all : ℕ := max dS (Fintype.card Dom)
    have hdS_le : dS ≤ d_all := le_max_left _ _
    have hcard_le : Fintype.card Dom ≤ d_all := le_max_right _ _
    let eDom : Dom ≃ Fin (Fintype.card Dom) := Fintype.equivFin Dom
    let alg0 : QueryAlgorithm inp T dS :=
      { unitaries := algS.unitaries
        unitary_mem := algS.unitary_mem }
    let alg : QueryAlgorithm inp T d_all := alg0.pad hdS_le
    let φ_emb_all : Dom → EuclideanSpace ℂ (Option ι × Fin (d_all + 1)) := fun x =>
      WithLp.toLp 2 fun p =>
        match p.1 with
        | none => if hp : p.2.1 < Fintype.card Dom then
            (φ_all0 x).ofLp (eDom.symm ⟨p.2.1, hp⟩) else 0
        | some _ => 0
    have hφ_emb_gram : ∀ x y : Dom, inner ℂ (φ_emb_all x) (φ_emb_all y) = Φ x y := fun x y => by
      rw [← hφ_all0 x y, inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left,
        dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_option]
      simp only [Pi.star_apply]
      have hsome : ∑ i : ι, ∑ j : Fin (d_all + 1),
          star ((φ_emb_all x).ofLp (some i, j)) * (φ_emb_all y).ofLp (some i, j) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [φ_emb_all]
      rw [hsome, add_zero]
      have hsum_d : (∑ j : Fin (d_all + 1),
          star ((φ_emb_all x).ofLp (none, j)) * (φ_emb_all y).ofLp (none, j)) =
          ∑ k : Fin (Fintype.card Dom),
            star ((φ_all0 x).ofLp (eDom.symm k)) * (φ_all0 y).ofLp (eDom.symm k) := by
        let emb : Fin (Fintype.card Dom) → Fin (d_all + 1) := fun k => ⟨k.1, by omega⟩
        have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (Fin.mk.inj h)
        have hsub : (∑ j ∈ Finset.univ.image emb,
            star ((φ_emb_all x).ofLp (none, j)) * (φ_emb_all y).ofLp (none, j)) =
            ∑ j : Fin (d_all + 1),
              star ((φ_emb_all x).ofLp (none, j)) * (φ_emb_all y).ofLp (none, j) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : ¬(j.1 < Fintype.card Dom) := fun hlt =>
            hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [φ_emb_all, hnot]
        rw [← hsub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun k _ => by simp [φ_emb_all, emb, k.2]
      rw [hsum_d]
      exact Fintype.sum_equiv eDom.symm _ _ fun k => rfl
    -- Align φ_emb_all|_S with QueryAlgorithm.embedVec hdS_le (φS ·) via a unitary V
    have hsame_S : ∀ s t : S,
        inner ℂ (φ_emb_all s.1) (φ_emb_all t.1) =
          inner ℂ (QueryAlgorithm.embedVec hdS_le (φS s))
            (QueryAlgorithm.embedVec hdS_le (φS t)) := fun s t => by
      rw [QueryAlgorithm.inner_embedVec hdS_le, hφ_emb_gram s.1 t.1, hφS_gram s t]
      rfl
    obtain ⟨V, hV, hVmap⟩ := exists_unitary_of_same_gram
      (fun s : S => φ_emb_all s.1) (fun s : S => QueryAlgorithm.embedVec hdS_le (φS s)) hsame_S
    let φ : Dom → EuclideanSpace ℂ (Option ι × Fin (d_all + 1)) := fun x =>
      applyMat V (φ_emb_all x)
    have hφ_gram : ∀ x y : Dom, inner ℂ (φ x) (φ y) = Φ x y := fun x y => by
      rw [inner_applyMat_unitary hV, hφ_emb_gram x y]
    let Ψ' : Matrix Dom Dom ℂ := Matrix.of fun x y =>
      inner ℂ (applyMat (alg.totalUnitary x) (φ x)) (applyMat (alg.totalUnitary y) (φ y))
    have hΨ'_gram : IsGramMatrix Ψ' := by
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext x y; simp [Ψ', conjTranspose_apply, inner_conj_symm], fun z => ?_⟩
        have hsum : star z ⬝ᵥ (Ψ' *ᵥ z) =
            ∑ p : Option ι × Fin (d_all + 1),
              star (∑ x : Dom, z x * (applyMat (alg.totalUnitary x) (φ x)).ofLp p) *
                (∑ y : Dom, z y * (applyMat (alg.totalUnitary y) (φ y)).ofLp p) := by
          simp only [dotProduct, Matrix.mulVec, Ψ', Matrix.of_apply, Pi.star_apply,
            inner_eq_star_dotProduct_left, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
          have h1 : ∀ x : Dom,
              (∑ y : Dom, ∑ p : Option ι × Fin (d_all + 1),
                star (z x) * (star ((applyMat (alg.totalUnitary x) (φ x)).ofLp p) *
                  (applyMat (alg.totalUnitary y) (φ y)).ofLp p * z y)) =
              ∑ p : Option ι × Fin (d_all + 1), ∑ y : Dom,
                star (z x) * star ((applyMat (alg.totalUnitary x) (φ x)).ofLp p) *
                  (z y * (applyMat (alg.totalUnitary y) (φ y)).ofLp p) := fun x => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => by ring
          calc ∑ x : Dom, ∑ y : Dom, ∑ p : Option ι × Fin (d_all + 1),
                  star (z x) * (star ((applyMat (alg.totalUnitary x) (φ x)).ofLp p) *
                    (applyMat (alg.totalUnitary y) (φ y)).ofLp p * z y)
              = ∑ x : Dom, ∑ p : Option ι × Fin (d_all + 1), ∑ y : Dom,
                  star (z x) * star ((applyMat (alg.totalUnitary x) (φ x)).ofLp p) *
                    (z y * (applyMat (alg.totalUnitary y) (φ y)).ofLp p) :=
                Finset.sum_congr rfl fun x _ => h1 x
            _ = ∑ p : Option ι × Fin (d_all + 1), ∑ x : Dom, ∑ y : Dom,
                  star (z x) * star ((applyMat (alg.totalUnitary x) (φ x)).ofLp p) *
                    (z y * (applyMat (alg.totalUnitary y) (φ y)).ofLp p) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
        rw [hsum]
        exact Finset.sum_nonneg fun p _ => star_mul_self_nonneg _
      · simp only [Ψ', Matrix.of_apply,
          inner_applyMat_unitary (alg.totalUnitary_mem_unitaryGroup x), hφ_gram x x, hΦ.2 x]
    have hΨ'_sub : Ψ'.submatrix Subtype.val Subtype.val = Ψ'S := by
      ext s t
      have htot_eq : ∀ u : S, alg0.totalUnitary u.1 = algS.totalUnitary u := fun u => by
        suffices ∀ (m : ℕ) (hm : m ≤ T),
            QueryAlgorithm.execOn inp alg0.unitaries u.1 m hm =
              QueryAlgorithm.execOn inpS algS.unitaries u m hm from
          this T le_rfl
        intro m
        induction m with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          simp only [QueryAlgorithm.execOn_succ]
          rw [ih (Nat.le_of_succ_le hk)]
          rfl
      simp only [Matrix.submatrix_apply, Ψ', Matrix.of_apply, φ, hVmap s, hVmap t,
        alg, QueryAlgorithm.applyMat_pad_embedVec alg0 hdS_le,
        QueryAlgorithm.inner_embedVec hdS_le, htot_eq s, htot_eq t, hψS_gram s t]
    have hfid : α ≤ rootFidelity (Ψ' ⊙ distProj μ) (Ψ ⊙ distProj μ) := by
      rw [rootFidelity_support_restriction hμ hΨ'_gram.1 hΨ.1 S (fun _ hx => hx), hΨ'_sub]
      exact hfidS_ge
    have hCan : CanConvert inp Φ Ψ' T := ⟨d_all, alg, φ, hφ_gram, fun _ _ => rfl⟩
    have hsc_le : (stateConvQueryComplexity inp Φ Ψ' : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.sInf_le hCan
    exact ⟨Ψ', hΨ'_gram, hfid, T, hCan, hT_le, hsc_le.trans hT_le⟩

end DistAlgUpperBound

end Papers.arxiv_2610_06835
