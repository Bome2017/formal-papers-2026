module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05189.MainTheorems

/-!
# The One-Pole Case and Intended-Domain Benchmarks

This module formalizes the degenerate single-pole asymptotic proposition of `arXiv:2604.05189v1`
(Appendix B) and provides concrete, unconditional intended-domain benchmark instantiations of the
main limit theorems under standard Lean axioms:

- **The one-pole case ($B(z) = z - z_1$)**: when $r = \mathrm{ord}_0(q) < m$, the iterate
  numerator degrees tend to $\infty$, the factorial-shifted logarithmic potentials converge in
  $L^1_{\mathrm{loc}}(\mathbb{C})$ to the constant $-\frac{1}{m - r}\log|c_r|$, and the
  zero-counting measures converge vaguely to $0$ (all mass escapes to infinity), proved both in the
  reduced/proper form (`proposition_one_pole`) and for arbitrary reduced $h = A/(z - z_1)$
  (`proposition_one_pole_general`).
- **Concrete intended-domain benchmarks**: unconditional instantiations on $h(z) = 1/(z^2 - 1)$
  with $P(D) \in \{D^2 + 1, D^2 + D, D^2\}$ and on $h(z) = 1/z$ with $P(D) = D + 1$.

## Main declarations

- `Papers.arxiv_2604_05189.proposition_one_pole`,
  `Papers.arxiv_2604_05189.proposition_one_pole_general`.
- `Papers.arxiv_2604_05189.benchmark_theorem_r_eq_zero_two_poles`,
  `Papers.arxiv_2604_05189.benchmark_theorem_r_pos_two_poles`,
  `Papers.arxiv_2604_05189.benchmark_pure_deriv_iterate_two_poles`,
  `Papers.arxiv_2604_05189.benchmark_proposition_one_pole`.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

- Appendix B, Proposition 22 (`\label{prop:onepole}`): `proposition_one_pole`,
  `proposition_one_pole_general`.

-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2604_05189

/-! ### 1. The Degenerate One-Pole Case ($B(z) = z - z_1$) -/

private lemma separable_X_sub_C_complex (z₁ : ℂ) : (Polynomial.X - Polynomial.C z₁).Separable := by
  change IsCoprime (Polynomial.X - Polynomial.C z₁) (Polynomial.X - Polynomial.C z₁).derivative
  simp [isCoprime_one_right]

/-- One-pole asymptotic proposition ($B(z) = z - z_1$ with $r = \mathrm{ord}_0(q) < m$ and
either $r = 0$ or $\deg A = 0$): the numerator degrees satisfy $d_n = a + n(m - r) \to \infty$,
the factorial-shifted logarithmic potentials converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to the
constant $-\frac{1}{m - r}\log|c_r|$, and the zero-counting measures converge vaguely on
$\mathbb{C}$ to $0$ (all mass escapes to infinity). -/
theorem proposition_one_pole (z₁ : ℂ) {A q : Polynomial ℂ}
    (hcop : IsCoprime A (Polynomial.X - Polynomial.C z₁)) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hr_lt : q.natTrailingDegree < q.natDegree)
    (hcase : q.natTrailingDegree = 0 ∨ A.natDegree = 0) :
    (∀ n, (iterNum q A (Polynomial.X - Polynomial.C z₁) n).natDegree =
        A.natDegree + n * (q.natDegree - q.natTrailingDegree)) ∧
      Tendsto (fun n ↦ (iterNum q A (Polynomial.X - Polynomial.C z₁) n).natDegree) atTop atTop ∧
      TendstoL1Loc (shiftedLogPotential q A (Polynomial.X - Polynomial.C z₁))
        (fun _ ↦ -(((q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
          Real.log ‖q.trailingCoeff‖) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ (iterNum q A (Polynomial.X - Polynomial.C z₁) n).zeroCountingMeasure)
        Filter.atTop 0 := by
  let B : Polynomial ℂ := Polynomial.X - Polynomial.C z₁
  have hB_monic : B.Monic := Polynomial.monic_X_sub_C z₁
  have hB_sep : B.Separable := separable_X_sub_C_complex z₁
  have hB_deg_eq : B.natDegree = 1 := Polynomial.natDegree_X_sub_C z₁
  have hB_deg : 1 ≤ B.natDegree := hB_deg_eq.ge
  have hcase' : q.natTrailingDegree = 0 ∨ A.natDegree < B.natDegree :=
    hcase.imp id fun ha0 ↦ by omega
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree := by
    rw [hB_deg_eq, one_mul]; exact Nat.sub_pos_of_lt hr_lt
  have hcard1 : (poleSet B).card = 1 :=
    (card_poleSet_eq_natDegree hB_monic hB_sep).trans hB_deg_eq
  have hdeg : ∀ n, (iterNum q A B n).natDegree =
      A.natDegree + n * (q.natDegree - q.natTrailingDegree) := fun n ↦ by
    have h := natDegree_iterNum hq.ne_zero hcop hB_monic hB_deg hcase' n
    rw [hB_deg_eq, one_mul] at h
    exact h
  have hdeg_top : Tendsto (fun n ↦ (iterNum q A B n).natDegree) atTop atTop := by
    have hd_pos : 1 ≤ q.natDegree - q.natTrailingDegree := Nat.sub_pos_of_lt hr_lt
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_id
    dsimp only [id_eq]
    rw [hdeg n]
    nlinarith
  have hlim_eq : limitPotential (poleSet B) q =
      fun _ ↦ -(((q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
        Real.log ‖q.trailingCoeff‖ := by
    ext z
    obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.1 hcard1
    rw [limitPotential_def, hcard1, hw₀, bogvadHaggPotential_singleton]
    simp
  have hl1 : TendstoL1Loc (shiftedLogPotential q A B)
      (fun _ ↦ -(((q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
        Real.log ‖q.trailingCoeff‖) := by
    rw [← hlim_eq]
    exact (tendstoL1Loc_shiftedLogPotential hcop hB_monic hB_sep hB_deg hq hm hcase' hbmr).1
  have hv : MeasureTheory.TendstoVaguely
      (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop 0 := by
    have hv' :=
      tendstoVaguely_zeroCountingMeasure_iterNum hcop hB_monic hB_sep hB_deg hq hm hcase' hbmr
    rwa [canonicalLimitMeasure_one_card hcard1] at hv'
  exact ⟨hdeg, hdeg_top, hl1, hv⟩

/-- General one-pole asymptotic proposition ($B(z) = z - z_1$ with $r = \mathrm{ord}_0(q) < m$
for arbitrary reduced $h = A/(z - z_1)$ without degree restriction on $A$). -/
theorem proposition_one_pole_general (z₁ : ℂ) {A q : Polynomial ℂ}
    (hcop : IsCoprime A (Polynomial.X - Polynomial.C z₁)) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hr_lt : q.natTrailingDegree < q.natDegree) :
    Tendsto (fun n ↦ (iterNum q A (Polynomial.X - Polynomial.C z₁) n).natDegree) atTop atTop ∧
      TendstoL1Loc (shiftedLogPotential q A (Polynomial.X - Polynomial.C z₁))
        (fun _ ↦ -(((q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
          Real.log ‖q.trailingCoeff‖) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ (iterNum q A (Polynomial.X - Polynomial.C z₁) n).zeroCountingMeasure)
        Filter.atTop 0 := by
  rcases Nat.eq_zero_or_pos q.natTrailingDegree with hr0 | hr_pos
  · exact (proposition_one_pole z₁ hcop hq hm hr_lt (Or.inl hr0)).2
  · let B : Polynomial ℂ := Polynomial.X - Polynomial.C z₁
    let R : Polynomial ℂ := A %ₘ B
    have hB_monic : B.Monic := Polynomial.monic_X_sub_C z₁
    have hB_deg_eq : B.natDegree = 1 := Polynomial.natDegree_X_sub_C z₁
    have hcopR : IsCoprime R B := isCoprime_modByMonic hcop
    have hR_lt : R.natDegree < B.natDegree := natDegree_modByMonic_lt A hB_monic hB_deg_eq.ge
    have hp := proposition_one_pole z₁ hcopR hq hm hr_lt (Or.inr (by omega : R.natDegree = 0))
    have hev_iter : ∀ᶠ n : ℕ in atTop, iterNum q A B n = iterNum q R B n := by
      filter_upwards [eventually_ge_atTop ((A /ₘ B).natDegree + 1)] with n hn
      exact iterNum_eq_modByMonic hB_monic hq.ne_zero (by nlinarith)
    have htr := transfer_asymptotics_of_eventually_iterNum_eq hev_iter hp.2.2.1 hp.2.2.2
    exact ⟨hp.2.1.congr' (by filter_upwards [hev_iter] with n hn; rw [hn]), htr.1, htr.2.2⟩

/-! ### 2. Concrete Intended-Domain Non-Vacuity Benchmarks -/

private lemma monic_X_sq_sub_one : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).Monic := by
  have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 1) := by
    simp [map_neg]; ring
  rw [hfac]
  exact (Polynomial.monic_X_sub_C (-1)).mul (Polynomial.monic_X_sub_C 1)

private lemma natDegree_X_sq_sub_one : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree = 2 := by
  have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 1) := by
    simp [map_neg]; ring
  rw [hfac, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (-1)).ne_zero
    (Polynomial.monic_X_sub_C 1).ne_zero, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_X_sub_C]

private lemma separable_X_sq_sub_one : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).Separable := by
  change IsCoprime (Polynomial.X ^ 2 - 1 : Polynomial ℂ)
    (Polynomial.X ^ 2 - 1 : Polynomial ℂ).derivative
  have hderiv : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).derivative = 2 * Polynomial.X := by
    simp [Polynomial.derivative_sub]; norm_num
  rw [hderiv]
  refine ⟨-1, Polynomial.C (2⁻¹ : ℂ) * Polynomial.X, ?_⟩
  have h2 : Polynomial.C (2⁻¹ : ℂ) * (2 : Polynomial ℂ) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul]
    norm_num
  calc (-1 : Polynomial ℂ) * (Polynomial.X ^ 2 - 1) +
        Polynomial.C (2⁻¹ : ℂ) * Polynomial.X * (2 * Polynomial.X)
      = -(Polynomial.X ^ 2) + 1 +
          (Polynomial.C (2⁻¹ : ℂ) * (2 : Polynomial ℂ)) * Polynomial.X ^ 2 := by ring
    _ = 1 := by rw [h2]; ring

private lemma poleSet_X_sq_sub_one :
    poleSet (Polynomial.X ^ 2 - 1 : Polynomial ℂ) = ({-1, 1} : Finset ℂ) := by
  ext z
  rw [mem_poleSet_iff monic_X_sq_sub_one.ne_zero]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases mul_eq_zero.1 (by linear_combination hz : (z + 1) * (z - 1) = 0) with h1 | h2
    · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
    · exact Or.inr (sub_eq_zero.1 h2)
  · rintro (rfl | rfl) <;> ring

/-- Unconditional two-pole benchmark for $c_0 \ne 0$: for $h(z) = 1/(z^2 - 1)$ and
$P(D) = D^2 + 1$, the pole set is $\{-1, 1\}$, the zero-counting measures of the iterate
numerators converge vaguely to $\frac{1}{2}\,\mu_{\{-1, 1\}}$ supported on the imaginary axis
$\{z \in \mathbb{C} : \mathrm{Re}(z) = 0\}$, and the factorial-shifted logarithmic potentials
converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to
$z \mapsto \frac{1}{2}\log\max(\lVert z + 1 \rVert, \lVert z - 1 \rVert)$. -/
theorem benchmark_theorem_r_eq_zero_two_poles :
    poleSet (Polynomial.X ^ 2 - 1 : Polynomial ℂ) = ({-1, 1} : Finset ℂ) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦
          (iterNum (Polynomial.X ^ 2 + 1) 1 (Polynomial.X ^ 2 - 1) n).zeroCountingMeasure)
        Filter.atTop
        (ENNReal.ofReal (1 / 2 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)) ∧
      (ENNReal.ofReal (1 / 2 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)).support ⊆
        {z : ℂ | z.re = 0} ∧
      TendstoL1Loc
        (fun n z ↦
          logPotential
              (iterNum (Polynomial.X ^ 2 + 1) 1 (Polynomial.X ^ 2 - 1) n).zeroCountingMeasure z -
            Real.log (((2 * n).factorial : ℝ)) /
              ((iterNum (Polynomial.X ^ 2 + 1) 1 (Polynomial.X ^ 2 - 1) n).natDegree : ℝ))
        (fun z ↦ (1 / 2 : ℝ) * Real.log (max ‖z + 1‖ ‖z - 1‖)) := by
  let B : Polynomial ℂ := Polynomial.X ^ 2 - 1
  let q : Polynomial ℂ := Polynomial.X ^ 2 + 1
  have hdeg_lt : (1 : Polynomial ℂ).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by simp
  have hq_monic : q.Monic := (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hq_deg : q.natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hq_c0 : q.coeff 0 = 1 := by simp [q]
  have hc₀ : q.coeff 0 ≠ 0 := by rw [hq_c0]; exact one_ne_zero
  have hthm := theorem_r_eq_zero (A := 1) (B := B) (q := q) isCoprime_one_left monic_X_sq_sub_one
    separable_X_sq_sub_one natDegree_X_sq_sub_one.ge hq_monic (by omega) hc₀
  have hhalf : (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) = (1 / 2 : ℝ) := by
    change (((Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree : ℝ) - 1) / _ = _
    rw [natDegree_X_sq_sub_one]; norm_num
  have hpole : poleSet B = ({-1, 1} : Finset ℂ) := poleSet_X_sq_sub_one
  have hv : MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q 1 B n).zeroCountingMeasure)
      Filter.atTop
      (ENNReal.ofReal (1 / 2 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)) := by
    simpa only [hhalf, hpole] using hthm.2.2.2.2.2.1
  have hsupp :
      (ENNReal.ofReal (1 / 2 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)).support ⊆
        {z : ℂ | z.re = 0} := by
    have hsub := hthm.2.2.2.2.2.2.1
    rwa [hhalf, hpole, voronoiDiagram_pair_neg_one_one] at hsub
  have hlim_fn :
      (fun z ↦ (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) *
          bogvadHaggPotential (poleSet B) z -
          ((q.natDegree : ℝ) * (B.natDegree : ℝ))⁻¹ * Real.log ‖q.coeff 0‖) =
        fun z ↦ (1 / 2 : ℝ) * Real.log (max ‖z + 1‖ ‖z - 1‖) := by
    ext z
    rw [hhalf, hpole, bogvadHaggPotential_pair_neg_one_one, hq_c0, norm_one, Real.log_one,
      mul_zero, sub_zero]
  have hl1 : TendstoL1Loc
      (fun n z ↦
        logPotential (iterNum q 1 B n).zeroCountingMeasure z -
          Real.log (((2 * n).factorial : ℝ)) / ((iterNum q 1 B n).natDegree : ℝ))
      (fun z ↦ (1 / 2 : ℝ) * Real.log (max ‖z + 1‖ ‖z - 1‖)) := by
    have h1 := hthm.2.1
    rw [hlim_fn] at h1
    simpa only [hq_deg] using h1
  exact ⟨poleSet_X_sq_sub_one, hv, hsupp, hl1⟩

/-- Unconditional two-pole benchmark for $0 < r < m$: for $h(z) = 1/(z^2 - 1)$ and
$P(D) = D^2 + D$, the zero-counting measures of the iterate numerators converge vaguely to
$\frac{2}{3}\,\mu_{\{-1, 1\}}$, with escaped mass $\frac{1}{3}$, and the factorial-shifted
logarithmic potentials converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to
$z \mapsto \frac{2}{3}\log\max(\lVert z + 1 \rVert, \lVert z - 1 \rVert)$. -/
theorem benchmark_theorem_r_pos_two_poles :
    MeasureTheory.TendstoVaguely
        (fun n ↦
          (iterNum (Polynomial.X ^ 2 + Polynomial.X) 1
            (Polynomial.X ^ 2 - 1) n).zeroCountingMeasure)
        Filter.atTop
        (ENNReal.ofReal (2 / 3 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)) ∧
      1 - (ENNReal.ofReal (2 / 3 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)).real Set.univ =
        (1 / 3 : ℝ) ∧
      TendstoL1Loc
        (shiftedLogPotential (Polynomial.X ^ 2 + Polynomial.X) 1 (Polynomial.X ^ 2 - 1))
        (fun z ↦ (2 / 3 : ℝ) * Real.log (max ‖z + 1‖ ‖z - 1‖)) := by
  let B : Polynomial ℂ := Polynomial.X ^ 2 - 1
  let q : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.X
  have hdeg_lt : (Polynomial.X : Polynomial ℂ).degree <
      (Polynomial.X ^ 2 : Polynomial ℂ).degree := by simp
  have hq_monic : q.Monic := (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hq_deg : q.natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hq_c0 : q.coeff 0 = 0 := by simp [q]
  have hq_c1 : q.coeff 1 = 1 := by simp [q]
  have hq_r : q.natTrailingDegree = 1 := by
    have hne0 := Polynomial.natTrailingDegree_ne_zero.2 ⟨hq_monic.ne_zero, hq_c0⟩
    have hle1 := Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hq_c1]; exact one_ne_zero)
    omega
  have hq_tc : q.trailingCoeff = 1 := by rw [Polynomial.trailingCoeff, hq_r, hq_c1]
  have hab : (1 : Polynomial ℂ).natDegree < B.natDegree := by
    change (1 : Polynomial ℂ).natDegree < (Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree
    rw [Polynomial.natDegree_one, natDegree_X_sq_sub_one]; norm_num
  have hthm := theorem_r_pos (A := 1) (B := B) (q := q) isCoprime_one_left monic_X_sq_sub_one
    separable_X_sq_sub_one natDegree_X_sq_sub_one.ge hab hq_monic (by omega) (by omega)
  have hS_card : ({-1, 1} : Finset ℂ).card = 2 := Finset.card_pair (by norm_num : (-1 : ℂ) ≠ 1)
  have hpole : poleSet B = ({-1, 1} : Finset ℂ) := poleSet_X_sq_sub_one
  have hmeas_eq : canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree =
      ENNReal.ofReal (2 / 3 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ) := by
    rw [hpole, hq_deg, hq_r, canonicalLimitMeasure_def, hS_card]; norm_num
  have hesc :
      1 - (ENNReal.ofReal (2 / 3 : ℝ) • bogvadHaggMeasure ({-1, 1} : Finset ℂ)).real Set.univ =
        (1 / 3 : ℝ) := by
    rw [← hmeas_eq, hpole, hq_deg, hq_r,
      escaped_mass_canonicalLimitMeasure (by omega : 2 ≤ ({-1, 1} : Finset ℂ).card)
        (by omega : 1 ≤ 2) (by omega : 1 ≤ 2), hS_card]
    norm_num
  have hlim_eq : limitPotential (poleSet B) q =
      fun z ↦ (2 / 3 : ℝ) * Real.log (max ‖z + 1‖ ‖z - 1‖) := by
    ext z
    rw [limitPotential_def, hpole, hS_card, hq_deg, hq_r, hq_tc,
      bogvadHaggPotential_pair_neg_one_one, norm_one, Real.log_one]
    norm_num
  exact ⟨by simpa only [hmeas_eq] using hthm.2.2.2.2.1, hesc,
    by simpa only [hlim_eq] using hthm.2.1⟩

/-- Unconditional two-pole benchmark for $r = m$: for $h(z) = 1/(z^2 - 1)$ and $P(D) = D^2$,
the zero-counting measures of the iterate numerators converge vaguely to the probability measure
`bogvadHaggMeasure {-1, 1}`, and the unshifted logarithmic potentials converge in
$L^1_{\mathrm{loc}}(\mathbb{C})$ to
$z \mapsto \log\max(\lVert z + 1 \rVert, \lVert z - 1 \rVert)$. -/
theorem benchmark_pure_deriv_iterate_two_poles :
    IsProbabilityMeasure (bogvadHaggMeasure ({-1, 1} : Finset ℂ)) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ (iterNum (Polynomial.X ^ 2) 1 (Polynomial.X ^ 2 - 1) n).zeroCountingMeasure)
        Filter.atTop (bogvadHaggMeasure ({-1, 1} : Finset ℂ)) ∧
      TendstoL1Loc
        (fun n ↦ logPotential
          (iterNum (Polynomial.X ^ 2) 1 (Polynomial.X ^ 2 - 1) n).zeroCountingMeasure)
        (fun z ↦ Real.log (max ‖z + 1‖ ‖z - 1‖)) := by
  have hS2 : 2 ≤ ({-1, 1} : Finset ℂ).card := by
    rw [Finset.card_pair (by norm_num : (-1 : ℂ) ≠ 1)]
  have hpure := theorem_pure_deriv_iterate (A := 1) (B := Polynomial.X ^ 2 - 1) isCoprime_one_left
    monic_X_sq_sub_one separable_X_sq_sub_one natDegree_X_sq_sub_one.ge (m := 2) (by omega)
  have hpot_eq : bogvadHaggPotential (poleSet (Polynomial.X ^ 2 - 1 : Polynomial ℂ)) =
      fun z ↦ Real.log (max ‖z + 1‖ ‖z - 1‖) := by
    rw [poleSet_X_sq_sub_one]
    exact funext bogvadHaggPotential_pair_neg_one_one
  exact ⟨isProbabilityMeasure_bogvadHaggMeasure hS2,
    by simpa only [poleSet_X_sq_sub_one] using hpure.2.1,
    by simpa only [hpot_eq] using hpure.1⟩

/-- Unconditional one-pole benchmark: for $h(z) = 1/z$ ($B(z) = z - 0$) and $P(D) = D + 1$, the
iterate numerator degrees equal $n \to \infty$, the factorial-shifted logarithmic potentials
converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to $0$, and the zero-counting measures converge
vaguely on $\mathbb{C}$ to $0$. -/
theorem benchmark_proposition_one_pole :
    (∀ n, (iterNum (Polynomial.X + 1) 1 (Polynomial.X - Polynomial.C 0) n).natDegree = n) ∧
      TendstoL1Loc (shiftedLogPotential (Polynomial.X + 1) 1 (Polynomial.X - Polynomial.C 0))
        (fun _ ↦ 0) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦
          (iterNum (Polynomial.X + 1) 1 (Polynomial.X - Polynomial.C 0) n).zeroCountingMeasure)
        Filter.atTop 0 := by
  let q : Polynomial ℂ := Polynomial.X + 1
  have hdeg_lt : (1 : Polynomial ℂ).degree < (Polynomial.X : Polynomial ℂ).degree := by simp
  have hq_monic : q.Monic := Polynomial.monic_X.add_of_left hdeg_lt
  have hq_deg : q.natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X]
  have hq_c0 : q.coeff 0 = 1 := by simp [q]
  have hq_r : q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero
      (Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hq_c0]; exact one_ne_zero))
  have hq_tc : q.trailingCoeff = 1 :=
    (Polynomial.trailingCoeff_eq_coeff_zero (by rw [hq_c0]; exact one_ne_zero)).trans hq_c0
  have hp := proposition_one_pole 0 (A := 1) (q := q) isCoprime_one_left hq_monic (by omega)
    (by omega) (Or.inl hq_r)
  have hdeg : ∀ n, (iterNum q 1 (Polynomial.X - Polynomial.C 0) n).natDegree = n := fun n ↦ by
    simpa only [hq_deg, hq_r, Polynomial.natDegree_one, Nat.sub_zero, mul_one, zero_add] using
      hp.1 n
  have hl1 : TendstoL1Loc (shiftedLogPotential q 1 (Polynomial.X - Polynomial.C 0))
      (fun _ ↦ 0) := by
    simpa only [hq_tc, norm_one, Real.log_one, mul_zero] using hp.2.2.1
  exact ⟨hdeg, hl1, hp.2.2.2⟩

end Papers.arxiv_2604_05189

end
