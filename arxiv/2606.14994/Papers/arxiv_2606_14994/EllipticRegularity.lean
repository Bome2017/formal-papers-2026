module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14994.Defs

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Section 6: The Elliptic Regularity Theorem (`arXiv:2606.14994v1`)

This module formalizes Section 6 of Shihan Kanungo's *Sobolev Spaces and Their Applications to
Partial Differential Equations* (`arXiv:2606.14994v1`, lines 452–525): ellipticity of the
Laplacian and Cauchy–Riemann operators, non-ellipticity of the heat and wave operators, the
asymptotic lower-bound characterization of elliptic symbols, global and local elliptic regularity
in Bessel-potential Sobolev spaces $H^s$ and $H^s_{\mathrm{loc}}(\Omega)$, and $C^\infty$
smoothness of distributional solutions to elliptic equations (including harmonic and holomorphic
distributions).

## Main declarations

* `laplacianPDO_principalSymbol`, `laplacianPDO_isElliptic`, `heatPDO_principalSymbol`,
  `heatPDO_not_isElliptic`, `wavePDO_principalSymbol`, `wavePDO_not_isElliptic`,
  `cauchyRiemannPDO_principalSymbol`, `cauchyRiemannPDO_isElliptic`: principal symbols and
  ellipticity/non-ellipticity of the four concrete PDE operators (`main.tex:464-468, 522-525`).
* `isElliptic_iff_exists_symbol_lower_bound`, `exists_one_add_norm_sq_rpow_le_symbol_two_pi`:
  Lemma `lem: elliptic symbols` characterizing ellipticity by $|P(\xi)| \ge C |\xi|^m$ for
  $|\xi| \ge R$ (`main.tex:471-473`).
* `elliptic_regularity_global`: Lemma `lem: regularity for all of R` showing that $u \in H^s$
  and $P(\partial) u \in H^s$ imply $u \in H^{s+m}$ for elliptic $P$ (`main.tex:475-484`).
* `pdoCommutator`, `pdoCommutator_def`, `memSobolev_pdoCommutator`,
  `cutoffToTemperedCLM_eq_smul_of_eventually_eq_one`, `cutoffToTemperedCLM_applyDistr_eq_smul`:
  order-$(m-1)$ commutator bound $[P(\partial), \zeta] : H^t \to H^{t-(m-1)}$ and support
  localization identities (`main.tex:503-511`).
* `elliptic_regularity_local`: Theorem `thm: ellitic regularity` proving that
  $L u \in H^s_{\mathrm{loc}}(\Omega)$ implies $u \in H^{s+m}_{\mathrm{loc}}(\Omega)$
  (`main.tex:486-514`).
* `elliptic_regularity_smooth`, `harmonic_distribution_is_smooth`,
  `cauchyRiemann_distribution_is_smooth`: Corollary `cor: Lu = Cinfty implies u is Cinfty` and
  applications to Laplace's equation $\Delta u = 0$ and the Cauchy–Riemann equation
  $(\partial_1 + i\partial_2) u = 0$ (`main.tex:516-525`).

## Source correspondence

* `main.tex` (`arXiv:2606.14994v1`), Section 6 (lines 452–525).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal Real SchwartzMap Topology

namespace Papers.arxiv_2606_14994

/-! ### Section 1: Principal Symbols and Ellipticity of Canonical PDE Operators -/

private theorem pi_single_injective {n k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun i : Fin n ↦ (Pi.single i k : MultiIndex n)) := by
  intro i j hij; by_contra hne
  have hval := congrFun hij i
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, hk] at hval

private theorem complexSymbolMonomial_single {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (k : ℕ) :
    complexSymbolMonomial ξ (Pi.single i k) = Complex.I ^ k * ((ξ i : ℂ) ^ k) := by
  rw [complexSymbolMonomial_eq_pow_I_mul, multiIndexAbs_single, multiIndexPow_single]
  push_cast; rfl

private theorem stdBasis_apply {n : ℕ} (i j : Fin n) :
    stdBasis n i j = if j = i then 1 else 0 := by
  simp [stdBasis_def, PiLp.single_apply]

private theorem stdBasis_ne_zero {n : ℕ} (i : Fin n) : stdBasis n i ≠ 0 := by
  intro h0; have h1 := norm_stdBasis n i; rw [h0, norm_zero] at h1; exact zero_ne_one h1

private theorem principalSymbol_eq_sum_of_subset {n m : ℕ} (P : ConstCoeffPDO n m)
    (ξ : EuclideanSpace ℝ (Fin n)) (S : Finset (MultiIndex n))
    (hS : ∀ α ∈ S, multiIndexAbs α = m)
    (h0 : ∀ α, multiIndexAbs α = m → α ∉ S → P.coeff α = 0) :
    P.principalSymbol ξ = ∑ α ∈ S, P.coeff α * complexSymbolMonomial ξ α := by
  rw [ConstCoeffPDO.principalSymbol_def]
  symm
  refine Finset.sum_subset (fun α hα ↦ Finset.mem_filter.mpr
    ⟨mem_multiIndexFinset.mpr (hS α hα).le, hS α hα⟩) fun α hα hnot ↦ ?_
  rw [h0 α (Finset.mem_filter.mp hα).2 hnot, zero_mul]

/-- The principal symbol of the Laplacian $\Delta$ is $-|\xi|^2$. -/
theorem laplacianPDO_principalSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (laplacianPDO n).principalSymbol ξ = -(‖ξ‖ ^ 2 : ℂ) := by
  let S : Finset (MultiIndex n) :=
    Finset.univ.image (fun i : Fin n ↦ (Pi.single i 2 : MultiIndex n))
  rw [principalSymbol_eq_sum_of_subset (laplacianPDO n) ξ S
    (fun α hα ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα; simp)
    (fun α _ hnot ↦ by
      have hne : ¬ ∃ i : Fin n, α = Pi.single i 2 := fun ⟨i, hi⟩ ↦
        hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
      simp [laplacianPDO_coeff, hne])]
  rw [Finset.sum_image (fun i _ j _ h ↦ pi_single_injective two_ne_zero h)]
  have hterm (i : Fin n) :
      (laplacianPDO n).coeff (Pi.single i 2) * complexSymbolMonomial ξ (Pi.single i 2) =
        -((ξ i : ℂ) ^ 2) := by
    have hmem : ∃ j : Fin n, (Pi.single i 2 : MultiIndex n) = Pi.single j 2 := ⟨i, rfl⟩
    simp only [laplacianPDO_coeff, hmem, ↓reduceIte, one_mul, complexSymbolMonomial_single,
      Complex.I_sq]; ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  congr 1
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]

/-- The Laplacian $\Delta$ on $\mathbb{R}^n$ is elliptic. -/
theorem laplacianPDO_isElliptic (n : ℕ) : (laplacianPDO n).IsElliptic := by
  rw [ConstCoeffPDO.isElliptic_iff]
  intro ξ hξ; rw [laplacianPDO_principalSymbol]
  exact neg_ne_zero.mpr (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))

/-- The principal symbol of the heat operator $\partial_t - \Delta_x$ on $\mathbb{R}^{n+1}$ is
$\sum_{i=1}^n \xi_i^2$. -/
theorem heatPDO_principalSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    (heatPDO n).principalSymbol ξ = ((∑ i : Fin n, (ξ i.castSucc) ^ 2 : ℝ) : ℂ) := by
  let S : Finset (MultiIndex (n + 1)) :=
    Finset.univ.image (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1)))
  rw [principalSymbol_eq_sum_of_subset (heatPDO n) ξ S
    (fun α hα ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα; simp)
    (fun α hdeg hnot ↦ by
      have hne1 : α ≠ Pi.single (Fin.last n) 1 := by rintro rfl; simp at hdeg
      have hne2 : ¬ ∃ i : Fin n, α = Pi.single i.castSucc 2 := fun ⟨i, hi⟩ ↦
        hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
      simp [heatPDO_coeff, hne1, hne2])]
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1))) :=
    (pi_single_injective two_ne_zero).comp (Fin.castSucc_injective n)
  rw [Finset.sum_image (fun i _ j _ h ↦ hinj h)]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (Pi.single i.castSucc 2 : MultiIndex (n + 1)) ≠ Pi.single (Fin.last n) 1 := by
    intro heq; have := congrArg multiIndexAbs heq; simp at this
  have hmem : ∃ j : Fin n, (Pi.single i.castSucc 2 : MultiIndex (n + 1)) = Pi.single j.castSucc 2 :=
    ⟨i, rfl⟩
  simp only [heatPDO_coeff, hne, hmem, ↓reduceIte, complexSymbolMonomial_single, Complex.I_sq]; ring

/-- The heat operator $\partial_t - \Delta_x$ on $\mathbb{R}^{n+1}$ is not elliptic. -/
theorem heatPDO_not_isElliptic (n : ℕ) : ¬ (heatPDO n).IsElliptic := by
  rw [ConstCoeffPDO.isElliptic_iff]; push Not
  refine ⟨stdBasis (n + 1) (Fin.last n), stdBasis_ne_zero _, ?_⟩
  rw [heatPDO_principalSymbol]
  suffices hsum : ∑ i : Fin n, (stdBasis (n + 1) (Fin.last n) i.castSucc) ^ 2 = 0 by simp [hsum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [stdBasis_apply, Fin.castSucc_ne_last i]

/-- The principal symbol of the wave operator $\partial_t^2 - \Delta_x$ on $\mathbb{R}^{n+1}$ is
$\sum_{i=1}^n \xi_i^2 - \tau^2$. -/
theorem wavePDO_principalSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    (wavePDO n).principalSymbol ξ =
      ((∑ i : Fin n, (ξ i.castSucc) ^ 2 - (ξ (Fin.last n)) ^ 2 : ℝ) : ℂ) := by
  let S₀ : Finset (MultiIndex (n + 1)) :=
    Finset.univ.image (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1)))
  let αt : MultiIndex (n + 1) := Pi.single (Fin.last n) 2
  have hnotmem : αt ∉ S₀ := by
    intro hmem; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last i (pi_single_injective two_ne_zero hi)
  rw [principalSymbol_eq_sum_of_subset (wavePDO n) ξ (insert αt S₀)
    (fun α hα ↦ by
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · simp [αt]
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα'; simp)
    (fun α _ hnot ↦ by
      have hne1 : α ≠ αt := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self αt S₀)
      have hne2 : ¬ ∃ i : Fin n, α = Pi.single i.castSucc 2 := fun ⟨i, hi⟩ ↦
        hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
      simp [wavePDO_coeff, αt, hne1, hne2])]
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1))) :=
    (pi_single_injective two_ne_zero).comp (Fin.castSucc_injective n)
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  have ht : (wavePDO n).coeff αt * complexSymbolMonomial ξ αt = -((ξ (Fin.last n) : ℂ) ^ 2) := by
    simp only [wavePDO_coeff, αt, ↓reduceIte, one_mul, complexSymbolMonomial_single, Complex.I_sq]
    ring
  have hx (i : Fin n) : (wavePDO n).coeff (Pi.single i.castSucc 2) *
      complexSymbolMonomial ξ (Pi.single i.castSucc 2) = ((ξ i.castSucc : ℂ) ^ 2) := by
    have hne : (Pi.single i.castSucc 2 : MultiIndex (n + 1)) ≠ Pi.single (Fin.last n) 2 := fun h ↦
      Fin.castSucc_ne_last i (pi_single_injective two_ne_zero h)
    have hmem : ∃ j : Fin n, (Pi.single i.castSucc 2 : MultiIndex (n + 1)) =
        Pi.single j.castSucc 2 := ⟨i, rfl⟩
    simp only [wavePDO_coeff, hne, hmem, ↓reduceIte, complexSymbolMonomial_single, Complex.I_sq]
    ring
  rw [ht]; simp_rw [hx]; push_cast; ring

/-- The wave operator $\partial_t^2 - \Delta_x$ on $\mathbb{R}^{n+1}$ ($n \ge 1$) is not
elliptic. -/
theorem wavePDO_not_isElliptic (n : ℕ) [NeZero n] : ¬ (wavePDO n).IsElliptic := by
  rw [ConstCoeffPDO.isElliptic_iff]; push Not
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let ξ : EuclideanSpace ℝ (Fin (n + 1)) :=
    stdBasis (n + 1) i₀.castSucc + stdBasis (n + 1) (Fin.last n)
  have hlast : ξ (Fin.last n) = 1 := by
    simp [ξ, stdBasis_apply, (Fin.castSucc_ne_last i₀).symm]
  refine ⟨ξ, fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (Fin.last n)) h0
    simp [hlast] at this, ?_⟩
  rw [wavePDO_principalSymbol]
  suffices hsum : ∑ i : Fin n, (ξ i.castSucc) ^ 2 = 1 by simp [hsum, hlast]
  rw [Finset.sum_eq_single i₀]
  · simp [ξ, stdBasis_apply, Fin.castSucc_ne_last i₀]
  · intro i _ hi
    have hne1 : i.castSucc ≠ i₀.castSucc := fun h ↦ hi (Fin.castSucc_injective n h)
    simp [ξ, stdBasis_apply, hne1, Fin.castSucc_ne_last i]
  · intro hi; exact (hi (Finset.mem_univ i₀)).elim

/-- The principal symbol of the Cauchy–Riemann operator $\partial_1 + i \partial_2$ on
$\mathbb{R}^2$ is $i\xi_0 - \xi_1$. -/
theorem cauchyRiemannPDO_principalSymbol (ξ : EuclideanSpace ℝ (Fin 2)) :
    cauchyRiemannPDO.principalSymbol ξ = Complex.I * (ξ 0 : ℂ) - (ξ 1 : ℂ) := by
  let α₀ : MultiIndex 2 := Pi.single (0 : Fin 2) 1
  let α₁ : MultiIndex 2 := Pi.single (1 : Fin 2) 1
  have hne : α₀ ≠ α₁ := fun h ↦ zero_ne_one (pi_single_injective one_ne_zero h : (0 : Fin 2) = 1)
  rw [principalSymbol_eq_sum_of_subset cauchyRiemannPDO ξ {α₀, α₁}
    (fun α hα ↦ by
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · simp [α₀]
      · rw [Finset.mem_singleton.mp hα']; simp [α₁])
    (fun α _ hnot ↦ by
      have hne0 : α ≠ α₀ := fun h ↦ hnot (by simp [h])
      have hne1 : α ≠ α₁ := fun h ↦ hnot (by simp [h])
      simp [cauchyRiemannPDO_coeff, α₀, α₁, hne0, hne1])]
  rw [Finset.sum_pair hne]
  simp only [cauchyRiemannPDO_coeff, α₀, α₁, ↓reduceIte, hne.symm, one_mul,
    complexSymbolMonomial_single, pow_one]
  calc Complex.I * (ξ 0 : ℂ) + Complex.I * (Complex.I * (ξ 1 : ℂ))
      = Complex.I * (ξ 0 : ℂ) + Complex.I ^ 2 * (ξ 1 : ℂ) := by ring
    _ = Complex.I * (ξ 0 : ℂ) - (ξ 1 : ℂ) := by rw [Complex.I_sq]; ring

/-- The Cauchy–Riemann operator $\partial_1 + i \partial_2$ on $\mathbb{R}^2$ is elliptic. -/
theorem cauchyRiemannPDO_isElliptic : cauchyRiemannPDO.IsElliptic := by
  rw [ConstCoeffPDO.isElliptic_iff]
  intro ξ hξ hzero; rw [cauchyRiemannPDO_principalSymbol] at hzero
  apply hξ; ext i; fin_cases i
  · simpa using congrArg Complex.im hzero
  · simpa using congrArg Complex.re hzero

/-! ### Section 2: Elliptic Symbol Bounds (`lem: elliptic symbols`) -/

private theorem continuous_principalSymbol {n m : ℕ} (P : ConstCoeffPDO n m) :
    Continuous P.principalSymbol := by
  have h : P.principalSymbol = fun ξ ↦
      ∑ α ∈ (multiIndexFinset n m).filter (fun α ↦ multiIndexAbs α = m),
        P.coeff α * ∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α i) :=
    funext fun ξ ↦ by simp only [ConstCoeffPDO.principalSymbol_def, complexSymbolMonomial_def]
  rw [h]; fun_prop

private theorem exists_lower_order_symbol_bound {n m : ℕ} (P : ConstCoeffPDO n m) :
    ∃ B : ℝ, 0 ≤ B ∧ (m = 0 → B = 0) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), 1 ≤ ‖ξ‖ →
        ‖P.symbol ξ - P.principalSymbol ξ‖ ≤ B * ‖ξ‖ ^ (m - 1) := by
  let L : Finset (MultiIndex n) := (multiIndexFinset n m).filter (fun α ↦ multiIndexAbs α ≠ m)
  refine ⟨∑ α ∈ L, ‖P.coeff α‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_, ?_⟩
  · rintro rfl
    have hL : L = ∅ := by
      ext α; simp only [L, Finset.mem_filter, mem_multiIndexFinset, Nat.le_zero,
        Finset.notMem_empty, iff_false, not_and, not_not]; exact id
    simp [hL]
  · intro ξ hξ
    have hdiff : P.symbol ξ - P.principalSymbol ξ =
        ∑ α ∈ L, P.coeff α * complexSymbolMonomial ξ α := by
      rw [ConstCoeffPDO.symbol_def, ConstCoeffPDO.principalSymbol_def]
      exact sub_eq_of_eq_add' (Finset.sum_filter_add_sum_filter_not (multiIndexFinset n m)
        (fun α ↦ multiIndexAbs α = m) (fun α ↦ P.coeff α * complexSymbolMonomial ξ α)).symm
    rw [hdiff, Finset.sum_mul]
    refine (norm_sum_le L _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
    have hle : multiIndexAbs α ≤ m := mem_multiIndexFinset.mp (Finset.mem_filter.mp hα).1
    have hne : multiIndexAbs α ≠ m := (Finset.mem_filter.mp hα).2
    rw [norm_mul, norm_complexSymbolMonomial]
    exact mul_le_mul_of_nonneg_left
      ((abs_multiIndexPow_le_norm_pow ξ α).trans (pow_le_pow_right₀ hξ (by omega))) (norm_nonneg _)

/-- **Lemma `lem: elliptic symbols` (`main.tex:471-473`)**: A constant-coefficient operator `P` of
formal order at most `m` is elliptic if and only if there exist constants $C, R > 0$ such that
$|P(\xi)| \ge C |\xi|^m$ for all $|\xi| \ge R$. -/
theorem isElliptic_iff_exists_symbol_lower_bound {n m : ℕ} (P : ConstCoeffPDO n m) :
    P.IsElliptic ↔
      ∃ C > 0, ∃ R > 0, ∀ ξ : EuclideanSpace ℝ (Fin n), R ≤ ‖ξ‖ →
        C * ‖ξ‖ ^ m ≤ ‖P.symbol ξ‖ := by
  obtain ⟨B, hB_nonneg, hB0, hB⟩ := exists_lower_order_symbol_bound P
  constructor
  · intro hP
    by_cases hn : n = 0
    · subst hn; refine ⟨1, one_pos, 1, one_pos, fun ξ hξ ↦ ?_⟩
      rw [Subsingleton.elim ξ 0, norm_zero] at hξ; linarith
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨v₀, hv₀S, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
        ⟨stdBasis n ⟨0, hnpos⟩, by simp⟩ (continuous_principalSymbol P).norm.continuousOn
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
        have h1 : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀S
        rw [h0, norm_zero] at h1; exact zero_ne_one h1
      set c : ℝ := ‖P.principalSymbol v₀‖
      have hc : 0 < c := norm_pos_iff.mpr ((ConstCoeffPDO.isElliptic_iff P).mp hP v₀ hv₀_ne)
      have hprinc : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
          c * ‖ξ‖ ^ m ≤ ‖P.principalSymbol ξ‖ := fun ξ hξ ↦ by
        have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let u : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
        have huS : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hξpos.ne']
        have hc_le : c ≤ (‖ξ‖ ^ m)⁻¹ * ‖P.principalSymbol ξ‖ := by
          have h : c ≤ ‖P.principalSymbol u‖ := hmin huS
          rwa [show ‖P.principalSymbol u‖ = (‖ξ‖ ^ m)⁻¹ * ‖P.principalSymbol ξ‖ by
            rw [P.principalSymbol_smul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hξpos.le), inv_pow]] at h
        have hpow_pos : 0 < ‖ξ‖ ^ m := pow_pos hξpos m
        have hmul := mul_le_mul_of_nonneg_right hc_le hpow_pos.le
        rwa [mul_assoc, mul_comm ‖P.principalSymbol ξ‖, ← mul_assoc,
          inv_mul_cancel₀ hpow_pos.ne', one_mul] at hmul
      refine ⟨c / 2, half_pos hc, max 1 (2 * B / c + 1), by positivity, fun ξ hξ ↦ ?_⟩
      have hξ1 : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
      have hξne : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hlow : B * ‖ξ‖ ^ (m - 1) ≤ c / 2 * ‖ξ‖ ^ m := by
        cases m with
        | zero => rw [hB0 rfl, zero_mul]; positivity
        | succ m' =>
          have hBc : B ≤ c / 2 * ‖ξ‖ := by
            have h2 := mul_le_mul_of_nonneg_left
              (by linarith [(le_max_right 1 (2 * B / c + 1)).trans hξ] : 2 * B / c ≤ ‖ξ‖) hc.le
            rw [mul_div_cancel₀ _ hc.ne'] at h2; linarith
          calc B * ‖ξ‖ ^ (m' + 1 - 1) = B * ‖ξ‖ ^ m' := by simp
            _ ≤ (c / 2 * ‖ξ‖) * ‖ξ‖ ^ m' :=
                mul_le_mul_of_nonneg_right hBc (pow_nonneg (norm_nonneg ξ) m')
            _ = c / 2 * ‖ξ‖ ^ (m' + 1) := by rw [pow_succ']; ring
      have htri := norm_sub_norm_le (P.principalSymbol ξ) (P.symbol ξ)
      rw [norm_sub_rev] at htri
      linarith [hprinc ξ hξne, hB ξ hξ1]
  · rintro ⟨C, hC, R, hR, hbound⟩
    rw [ConstCoeffPDO.isElliptic_iff]
    intro ξ hξ hzero
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hCξ : 0 < C * ‖ξ‖ ^ m := mul_pos hC (pow_pos hξpos m)
    let t : ℝ := max (max (R / ‖ξ‖) (1 / ‖ξ‖)) (B * ‖ξ‖ ^ (m - 1) / (C * ‖ξ‖ ^ m) + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le (div_pos one_pos hξpos)
      ((le_max_right _ _).trans (le_max_left _ _))
    have htR : R ≤ ‖t • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h2 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _) :
        R / ‖ξ‖ ≤ t) hξpos.le
      rwa [div_mul_cancel₀ _ hξpos.ne'] at h2
    have ht1 : 1 ≤ ‖t • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _) :
        1 / ‖ξ‖ ≤ t) hξpos.le
      rwa [div_mul_cancel₀ _ hξpos.ne'] at h2
    have hsym_le : ‖P.symbol (t • ξ)‖ ≤ B * ‖t • ξ‖ ^ (m - 1) := by
      have h := hB (t • ξ) ht1; rwa [P.principalSymbol_smul, hzero, mul_zero, sub_zero] at h
    have hineq : C * (t * ‖ξ‖) ^ m ≤ B * (t * ‖ξ‖) ^ (m - 1) := by
      have h1 := (hbound (t • ξ) htR).trans hsym_le
      rwa [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
    cases m with
    | zero => rw [hB0 rfl, zero_mul, pow_zero, mul_one] at hineq; linarith
    | succ m' =>
      have hfactor : t ^ m' * (t * (C * ‖ξ‖ ^ (m' + 1))) ≤ t ^ m' * (B * ‖ξ‖ ^ m') := by
        calc t ^ m' * (t * (C * ‖ξ‖ ^ (m' + 1)))
            = C * (t * ‖ξ‖) ^ (m' + 1) := by rw [mul_pow, pow_succ']; ring
          _ ≤ B * (t * ‖ξ‖) ^ (m' + 1 - 1) := hineq
          _ = t ^ m' * (B * ‖ξ‖ ^ m') := by simp [mul_pow]; ring
      have hcancel := le_of_mul_le_mul_left hfactor (pow_pos ht_pos m')
      have ht_big : B * ‖ξ‖ ^ m' / (C * ‖ξ‖ ^ (m' + 1)) + 1 ≤ t := by
        dsimp only [t]; exact le_max_right _ _
      have hgt := mul_le_mul_of_nonneg_right ht_big hCξ.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hCξ.ne'] at hgt; linarith

/-- Global Japanese-bracket bound for the $2\pi$-scaled symbol of an elliptic operator `P`:
$(1 + |\xi|^2)^{m/2} \le C' (|P(2\pi \xi)| + 1)$ for all $\xi \in \mathbb{R}^n$. -/
theorem exists_one_add_norm_sq_rpow_le_symbol_two_pi {n m : ℕ} {P : ConstCoeffPDO n m}
    (hP : P.IsElliptic) :
    ∃ C' > 0, ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) ≤ C' * (‖P.symbol ((2 * π) • ξ)‖ + 1) := by
  obtain ⟨C, hC, R, hR, hbound⟩ := (isElliptic_iff_exists_symbol_lower_bound P).mp hP
  have h2pi : 0 < 2 * π := by positivity
  let R₁ : ℝ := max 1 (R / (2 * π))
  let C₁ : ℝ := 2 ^ m / (C * (2 * π) ^ m)
  let C₂ : ℝ := (1 + R₁ ^ 2) ^ ((m : ℝ) / 2)
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun ξ ↦ ?_⟩
  by_cases hξ : R₁ ≤ ‖ξ‖
  · have hξ1 : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
    have hξR : R ≤ ‖(2 * π) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg h2pi.le]
      have h2 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hξ : R / (2 * π) ≤ ‖ξ‖)
        h2pi.le
      rwa [mul_div_cancel₀ _ h2pi.ne'] at h2
    have hsym : C * (2 * π) ^ m * ‖ξ‖ ^ m ≤ ‖P.symbol ((2 * π) • ξ)‖ := by
      have h := hbound ((2 * π) • ξ) hξR
      rw [norm_smul, Real.norm_of_nonneg h2pi.le, mul_pow] at h; linarith
    have hwt : (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) ≤ 2 ^ m * ‖ξ‖ ^ m := by
      calc (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2)
          ≤ ((2 * ‖ξ‖) ^ 2) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        _ = (2 * ‖ξ‖) ^ ((2 : ℝ) * ((m : ℝ) / 2)) := by
            rw [← Real.rpow_natCast (2 * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]; norm_cast
        _ = 2 ^ m * ‖ξ‖ ^ m := by
            rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, mul_pow]
    have hden : 0 < C * (2 * π) ^ m := by positivity
    calc (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) ≤ 2 ^ m * ‖ξ‖ ^ m := hwt
      _ = C₁ * (C * (2 * π) ^ m * ‖ξ‖ ^ m) := by dsimp only [C₁]; field_simp [hden.ne']
      _ ≤ C₁ * (‖P.symbol ((2 * π) • ξ)‖ + 1) := by gcongr; linarith
      _ ≤ max C₁ C₂ * (‖P.symbol ((2 * π) • ξ)‖ + 1) := by gcongr; exact le_max_left _ _
  · push Not at hξ
    have hsq : 1 + ‖ξ‖ ^ 2 ≤ 1 + R₁ ^ 2 := by
      linarith [sq_le_sq' (by linarith [norm_nonneg ξ]) hξ.le]
    calc (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2)
        ≤ C₂ * 1 := by rw [mul_one]; exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ ≤ max C₁ C₂ * (‖P.symbol ((2 * π) • ξ)‖ + 1) := by
          gcongr
          · exact le_max_right _ _
          · linarith [norm_nonneg (P.symbol ((2 * π) • ξ))]

/-! ### Section 3: Global Elliptic Regularity (`lem: regularity for all of R`) -/

private theorem locallyIntegrable_mul_of_continuous {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Continuous g)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun ξ ↦ g ξ * f ξ) volume := by
  intro x
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hg.continuousOn
  have hfB := hf.integrableOn_isCompact (isCompact_closedBall x 1)
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    (hfB.norm.const_mul (max 0 M)).mono'
      (hg.aestronglyMeasurable.restrict.mul hfB.aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_right _ _)) (norm_nonneg _)

private theorem ae_eq_of_smulLeftCLM_lp_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : g.HasTemperateGrowth)
    {G₁ G₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (h : TemperedDistribution.smulLeftCLM ℂ g (G₁ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (G₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    ∀ᵐ ξ ∂volume, g ξ * G₁ ξ = G₂ ξ := by
  have hloc := locallyIntegrable_mul_of_continuous hg.1.continuous
    ((Lp.memLp G₁).locallyIntegrable one_le_two)
  exact (Lp.ae_eq_of_toTemperedDistribution_apply_eq G₂ hloc fun φ ↦ by
    rw [← h, Lp.smulLeftCLM_toTemperedDistribution_apply hg G₁ φ]; rfl).symm

/-- **Lemma `lem: regularity for all of R` (`main.tex:475-484`)**: If `P` is an elliptic
constant-coefficient operator of order at most `m` and $u, P(\partial) u \in H^s(\mathbb{R}^n)$,
then $u \in H^{s + m}(\mathbb{R}^n)$. -/
theorem elliptic_regularity_global {n m : ℕ} {P : ConstCoeffPDO n m} (hP : P.IsElliptic)
    {s : ℝ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : u.MemSobolev s 2)
    (hPu : (P.applyTempered u).MemSobolev s 2) :
    u.MemSobolev (s + (m : ℝ)) 2 := by
  obtain ⟨G₁, hG₁⟩ := TemperedDistribution.memSobolev_iff_hasFourierSobolevRep.mp hu
  obtain ⟨G₂, hG₂⟩ := TemperedDistribution.memSobolev_iff_hasFourierSobolevRep.mp hPu
  let p : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ P.symbol ((2 * π) • ξ)
  let ws : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  let wm : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ)
  have hp : p.HasTemperateGrowth := P.hasTemperateGrowth_symbol_two_pi
  have hws : ws.HasTemperateGrowth := by dsimp only [ws]; fun_prop
  have hwm : wm.HasTemperateGrowth := by dsimp only [wm]; fun_prop
  have hmul : TemperedDistribution.smulLeftCLM ℂ p (G₁ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (G₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [← hG₁, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hws hp, mul_comm ws p,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hp hws, ← P.fourier_applyTempered u]
    exact hG₂
  have hae : ∀ᵐ ξ ∂volume, p ξ * G₁ ξ = G₂ ξ := ae_eq_of_smulLeftCLM_lp_eq hp hmul
  obtain ⟨C', hC', hsym⟩ := exists_one_add_norm_sq_rpow_le_symbol_two_pi hP
  let G₃ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ wm ξ * G₁ ξ
  have hmaj : MemLp (fun ξ ↦ C' * (‖G₂ ξ‖ + ‖G₁ ξ‖)) 2 volume :=
    ((Lp.memLp G₂).norm.add (Lp.memLp G₁).norm).const_mul C'
  have hG₃_mem : MemLp G₃ 2 volume := by
    refine hmaj.mono' (hwm.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G₁)) ?_
    filter_upwards [hae] with ξ hξ
    have hwm_norm : ‖wm ξ‖ = (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖G₃ ξ‖ = (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) * ‖G₁ ξ‖ := by rw [norm_mul, hwm_norm]
      _ ≤ (C' * (‖p ξ‖ + 1)) * ‖G₁ ξ‖ := mul_le_mul_of_nonneg_right (hsym ξ) (norm_nonneg _)
      _ = C' * (‖p ξ * G₁ ξ‖ + ‖G₁ ξ‖) := by rw [norm_mul]; ring
      _ = C' * (‖G₂ ξ‖ + ‖G₁ ξ‖) := by rw [hξ]
  rw [TemperedDistribution.memSobolev_iff_hasFourierSobolevRep]
  refine ⟨hG₃_mem.toLp G₃, ?_⟩
  have hw_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((s + (m : ℝ)) / 2) : ℝ) : ℂ)) = ws * wm := by
    ext ξ
    simp only [ws, wm, Pi.mul_apply, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity :
      (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
    congr 2; ring
  rw [hw_eq, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hws hwm, hG₁]
  ext φ
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply hwm G₁ φ, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hG₃_mem.coeFn_toLp.mono fun ξ hξ ↦ by simp [G₃, hξ])

/-! ### Section 4: Commutator Estimate and Support-Localization Identities -/

/-- The commutator $[P(\partial), \zeta] v = P(\partial)(\zeta v) - \zeta P(\partial) v$ of a
constant-coefficient differential operator `P` with a Schwartz multiplier `ζ`. -/
def pdoCommutator {n m : ℕ} (P : ConstCoeffPDO n m) (ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  P.applyTempered (TemperedDistribution.smulLeftCLM ℂ (ζ : EuclideanSpace ℝ (Fin n) → ℂ) v) -
    TemperedDistribution.smulLeftCLM ℂ (ζ : EuclideanSpace ℝ (Fin n) → ℂ) (P.applyTempered v)

/-- Definitional unfolding of `pdoCommutator`. -/
theorem pdoCommutator_def {n m : ℕ} (P : ConstCoeffPDO n m) (ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    pdoCommutator P ζ v =
      P.applyTempered (TemperedDistribution.smulLeftCLM ℂ (ζ : EuclideanSpace ℝ (Fin n) → ℂ) v) -
        TemperedDistribution.smulLeftCLM ℂ (ζ : EuclideanSpace ℝ (Fin n) → ℂ)
          (P.applyTempered v) := by
  rfl

private theorem exists_multiIndex_split {n k : ℕ} {α : MultiIndex n}
    (h : multiIndexAbs α = k + 1) :
    ∃ (i : Fin n) (β : MultiIndex n), α = Pi.single i 1 + β ∧ multiIndexAbs β = k := by
  have hne : ∃ i, 0 < α i := by
    by_contra hall; push Not at hall
    have h0 : multiIndexAbs α = 0 := by
      rw [multiIndexAbs_def]; exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hne
  have hαβ : α = Pi.single i 1 + Function.update α i (α i - 1) := by
    ext j; by_cases hji : j = i
    · subst hji; simp; omega
    · simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]
  refine ⟨i, Function.update α i (α i - 1), hαβ, ?_⟩
  have hsum := congrArg multiIndexAbs hαβ
  rw [h, multiIndexAbs_add, multiIndexAbs_single] at hsum; omega

private theorem memSobolev_partialDerivTemperedCLM_commutator {n : ℕ} (α : MultiIndex n)
    (ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {t : ℝ} {v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hv : v.MemSobolev t 2) :
    (partialDerivTemperedCLM α (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v) -
      TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) (partialDerivTemperedCLM α v)).MemSobolev
      (t - ((multiIndexAbs α : ℝ) - 1)) 2 := by
  induction h : multiIndexAbs α generalizing α with
  | zero =>
    have hα : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (h ▸ apply_le_multiIndexAbs α i)
    subst hα
    simpa only [partialDerivTemperedCLM_zero, ContinuousLinearMap.id_apply, sub_self] using
      TemperedDistribution.memSobolev_fun_zero (EuclideanSpace ℝ (Fin n)) ℂ _ 2
  | succ k ih =>
    obtain ⟨i, β, hαβ, hβ⟩ := exists_multiIndex_split h
    have hderiv_ζ : (fun x ↦ fderiv ℝ (ζ : EuclideanSpace ℝ (Fin n) → ℂ) x (stdBasis n i)) =
        ((∂_{stdBasis n i} ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ) :=
      funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (stdBasis n i) ζ x).symm
    have hsub (w₁ w₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
        ∂_{stdBasis n i} (w₁ - w₂) = ∂_{stdBasis n i} w₁ - ∂_{stdBasis n i} w₂ :=
      map_sub (LineDeriv.lineDerivOpCLM ℂ _ (stdBasis n i)) w₁ w₂
    have hid :
        partialDerivTemperedCLM α (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v) -
            TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) (partialDerivTemperedCLM α v) =
          ∂_{stdBasis n i}
              (partialDerivTemperedCLM β (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v) -
                TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) (partialDerivTemperedCLM β v)) +
            TemperedDistribution.smulLeftCLM ℂ
              ((∂_{stdBasis n i} ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : _ → ℂ)
              (partialDerivTemperedCLM β v) := by
      rw [hαβ, partialDerivTemperedCLM_add, partialDerivTemperedCLM_add,
        partialDerivTemperedCLM_single_one, partialDerivTemperedCLM_single_one, hsub,
        TemperedDistribution.lineDerivOp_smulLeftCLM ζ.hasTemperateGrowth _ (stdBasis n i),
        hderiv_ζ]
      abel
    rw [hid]
    have h1 := (ih β hβ).lineDerivOp (m := stdBasis n i)
    have h2 := (memSobolev_partialDerivTemperedCLM hv β).smulLeftCLM (∂_{stdBasis n i} ζ)
    have hord1 : t - ((k : ℝ) - 1) - 1 = t - (((k + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
    have hord2 : t - (k : ℝ) = t - (((k + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
    rw [hord1] at h1; rw [hβ, hord2] at h2
    exact h1.add h2

/-- **Commutator regularity estimate (`main.tex:503-505`)**: For any constant-coefficient operator
`P` of formal order at most `m` and any Schwartz multiplier `ζ`, the commutator
$[P(\partial), \zeta]$ has order at most $m - 1$, mapping $H^t(\mathbb{R}^n)$ into
$H^{t - (m - 1)}(\mathbb{R}^n)$. -/
theorem memSobolev_pdoCommutator {n m : ℕ} (P : ConstCoeffPDO n m)
    (ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {t : ℝ} {v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hv : v.MemSobolev t 2) :
    (pdoCommutator P ζ v).MemSobolev (t - ((m : ℝ) - 1)) 2 := by
  have hdecomp : pdoCommutator P ζ v =
      ∑ α ∈ multiIndexFinset n m, P.coeff α •
        (partialDerivTemperedCLM α (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v) -
          TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) (partialDerivTemperedCLM α v)) := by
    rw [pdoCommutator_def, ConstCoeffPDO.applyTempered_apply, ConstCoeffPDO.applyTempered_apply,
      map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_sub]
  rw [hdecomp]
  refine TemperedDistribution.MemSobolev.sum fun α hα ↦ ?_
  have hle : (multiIndexAbs α : ℝ) ≤ (m : ℝ) := by exact_mod_cast mem_multiIndexFinset.mp hα
  exact ((memSobolev_partialDerivTemperedCLM_commutator α ζ hv).mono (by linarith)).smul (P.coeff α)

/-- If a cutoff `ψ₁` equals `1` on a neighborhood of `tsupport ψ₂`, then cutting off `u` by `ψ₂`
agrees with multiplying the `ψ₁`-cutoff of `u` by `ψ₂`. -/
theorem cutoffToTemperedCLM_eq_smul_of_eventually_eq_one {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ψ₁ ψ₂ : 𝓓(Ω, ℝ)}
    (h : ∀ᶠ x in 𝓝ˢ (tsupport (ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ)), ψ₁ x = 1)
    (u : 𝓓'(Ω, ℂ)) :
    Distribution.cutoffToTemperedCLM ψ₂ u =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (ψ₂ x : ℂ))
        (Distribution.cutoffToTemperedCLM ψ₁ u) := by
  have hmul : TestFunction.smulLeftCLM ψ₂.contDiff ψ₁ = ψ₂ := by
    ext x; simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul]
    by_cases hx : x ∈ tsupport (ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    · rw [subset_of_mem_nhdsSet h hx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [← Distribution.cutoffToTemperedCLM_mul, hmul]

private theorem tsupport_testFunction_lineDerivOp_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : EuclideanSpace ℝ (Fin n)) (ψ : 𝓓(Ω, ℝ)) :
    tsupport ((∂_{v} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) ⊆
      tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  have hzero : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hf : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  apply hx; rw [TestFunction.lineDerivOp_apply_eq_fderiv, hf, zero_apply]

private theorem cutoffToTemperedCLM_partialDerivDistrCLM_eq_smul {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (α : MultiIndex n) {ψ₁ ψ₂ : 𝓓(Ω, ℝ)}
    (h : ∀ᶠ x in 𝓝ˢ (tsupport (ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ)), ψ₁ x = 1)
    (u : 𝓓'(Ω, ℂ)) :
    Distribution.cutoffToTemperedCLM ψ₂ (partialDerivDistrCLM Ω α u) =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (ψ₂ x : ℂ))
        (partialDerivTemperedCLM α (Distribution.cutoffToTemperedCLM ψ₁ u)) := by
  induction hk : multiIndexAbs α generalizing α ψ₂ with
  | zero =>
    have hα : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hk ▸ apply_le_multiIndexAbs α i)
    subst hα
    simpa only [partialDerivDistrCLM_zero, partialDerivTemperedCLM_zero,
      ContinuousLinearMap.id_apply] using cutoffToTemperedCLM_eq_smul_of_eventually_eq_one h u
  | succ k ih =>
    obtain ⟨i, β, hαβ, hβ⟩ := exists_multiIndex_split hk
    have h' : ∀ᶠ x in 𝓝ˢ (tsupport ((∂_{stdBasis n i} ψ₂ : 𝓓(Ω, ℝ)) : _ → ℝ)), ψ₁ x = 1 :=
      h.filter_mono (nhdsSet_mono (tsupport_testFunction_lineDerivOp_subset (stdBasis n i) ψ₂))
    have hψ₂_tg : (fun x ↦ (ψ₂ x : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp (ψ₂.hasCompactSupport.hasTemperateGrowth ψ₂.contDiff)
    have hfderiv : (fun x ↦ fderiv ℝ (fun y ↦ (ψ₂ y : ℂ)) x (stdBasis n i)) =
        fun x ↦ ((∂_{stdBasis n i} ψ₂ : 𝓓(Ω, ℝ)) x : ℂ) := by
      ext x
      have hcomp : (fun y ↦ (ψ₂ y : ℂ)) = Complex.ofRealCLM ∘ (ψ₂ : _ → ℝ) := rfl
      rw [hcomp, (Complex.ofRealCLM.hasFDerivAt.comp x
        (ψ₂.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        TestFunction.lineDerivOp_apply_eq_fderiv]
    rw [hαβ, partialDerivDistrCLM_add, partialDerivDistrCLM_single_one,
      partialDerivTemperedCLM_add, partialDerivTemperedCLM_single_one,
      Distribution.cutoffToTemperedCLM_lineDerivOp, ih β h hβ, ih β h' hβ,
      TemperedDistribution.lineDerivOp_smulLeftCLM hψ₂_tg _ (stdBasis n i), hfderiv]
    abel

/-- **Support-localization identity for differential operators (`main.tex:509-511`)**: If `ψ₁ = 1`
on a neighborhood of `tsupport ψ₂`, then cutting off $P(\partial) u$ by `ψ₂` agrees with
multiplying $P(\partial)(\psi_1 u)$ by `ψ₂`. -/
theorem cutoffToTemperedCLM_applyDistr_eq_smul {n m : ℕ} (P : ConstCoeffPDO n m)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ψ₁ ψ₂ : 𝓓(Ω, ℝ)}
    (h : ∀ᶠ x in 𝓝ˢ (tsupport (ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ)), ψ₁ x = 1)
    (u : 𝓓'(Ω, ℂ)) :
    Distribution.cutoffToTemperedCLM ψ₂ (P.applyDistr Ω u) =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (ψ₂ x : ℂ))
        (P.applyTempered (Distribution.cutoffToTemperedCLM ψ₁ u)) := by
  rw [ConstCoeffPDO.applyDistr_apply, ConstCoeffPDO.applyTempered_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [map_smul, map_smul, cutoffToTemperedCLM_partialDerivDistrCLM_eq_smul α h u]

/-! ### Section 5: The Elliptic Regularity Theorem (`thm: ellitic regularity`) -/

private theorem exists_nested_cutoff_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} (φ ψ : 𝓓(Ω, ℝ))
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport (φ : E → ℝ)), ψ x = 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ chain : Fin (k + 1) → 𝓓(Ω, ℝ),
      chain 0 = ψ ∧ chain (Fin.last k) = φ ∧
      ∀ j : Fin k, ∀ᶠ x in 𝓝ˢ (tsupport (chain j.succ : E → ℝ)), chain j.castSucc x = 1 := by
  rcases k with _ | _ | r
  · omega
  · refine ⟨fun j ↦ if j.1 = 0 then ψ else φ, by simp, by simp, fun j ↦ ?_⟩
    simpa [Nat.lt_one_iff.mp j.2] using hψ
  · let W : Opens E := ⟨interior {x : E | ψ x = 1} ∩ (Ω : Set E), isOpen_interior.inter Ω.isOpen⟩
    have hφW : tsupport (φ : E → ℝ) ⊆ (W : Set E) := by
      obtain ⟨U, hUopen, hφU, hU1⟩ := mem_nhdsSet_iff_exists.mp hψ
      exact subset_inter (hφU.trans (interior_maximal hU1 hUopen)) φ.tsupport_subset
    obtain ⟨χ, -, hχ0, hχstep⟩ := TestFunction.exists_cutoff_chain (Ω := W)
      φ.hasCompactSupport hφW r
    let χ' : Fin (r + 1) → 𝓓(Ω, ℝ) := fun i ↦
      ⟨(χ i : E → ℝ), (χ i).contDiff, (χ i).hasCompactSupport,
        (χ i).tsupport_subset.trans inter_subset_right⟩
    have hψ_top : ∀ᶠ x in 𝓝ˢ (tsupport (χ' (Fin.last r) : E → ℝ)), ψ x = 1 :=
      mem_nhdsSet_iff_exists.mpr ⟨interior {x : E | ψ x = 1}, isOpen_interior,
        ((χ (Fin.last r)).tsupport_subset).trans inter_subset_left, interior_subset⟩
    let chain : Fin (r + 3) → 𝓓(Ω, ℝ) := fun j ↦
      if h0 : j.1 = 0 then ψ
      else if hlast : j.1 = r + 2 then φ
      else χ' ⟨r + 1 - j.1, by omega⟩
    refine ⟨chain, by simp [chain], by simp [chain], fun j ↦ ?_⟩
    by_cases hj0 : j.1 = 0
    · have hc : chain j.castSucc = ψ := by
        dsimp only [chain, Fin.val_castSucc]; rw [dite_eq_left hj0]
      have hs : chain j.succ = χ' (Fin.last r) := by
        dsimp only [chain, Fin.val_succ]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; simp [hj0]
      rw [hc, hs]; exact hψ_top
    · by_cases hjlast : j.1 = r + 1
      · have hc : chain j.castSucc = χ' 0 := by
          dsimp only [chain, Fin.val_castSucc]
          rw [dite_eq_right hj0, dite_eq_right (by omega)]; congr 1; ext; simp [hjlast]
        have hs : chain j.succ = φ := by
          dsimp only [chain, Fin.val_succ]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [hc, hs]; exact hχ0
      · have hc : chain j.castSucc = χ' ⟨r + 1 - j.1, by omega⟩ := by
          dsimp only [chain, Fin.val_castSucc]; rw [dite_eq_right hj0, dite_eq_right (by omega)]
        have hs : chain j.succ = χ' ⟨r - j.1, by omega⟩ := by
          dsimp only [chain, Fin.val_succ]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; ext; dsimp; omega
        rw [hc, hs]
        let i : Fin r := ⟨r - j.1, by omega⟩
        have hstep := hχstep i
        have hi_succ : i.succ = ⟨r + 1 - j.1, by omega⟩ := by ext; dsimp [i]; omega
        rw [show i.castSucc = ⟨r - j.1, by omega⟩ from rfl, hi_succ] at hstep
        exact hstep

private theorem memSobolev_fin_zero (v : 𝓢'(EuclideanSpace ℝ (Fin 0), ℂ)) (t : ℝ) :
    v.MemSobolev t 2 := by
  let E := EuclideanSpace ℝ (Fin 0)
  let η₁ : 𝓢(E, ℂ) :=
    (HasCompactSupport.of_compactSpace (fun _ : E ↦ (1 : ℂ))).toSchwartzMap contDiff_const
  have hη₁ : ∀ x : E, η₁ x = 1 := fun _ ↦ rfl
  let c : ℝ := (volume (Set.univ : Set E)).toReal
  have hc_pos : 0 < c :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
      isCompact_univ.measure_lt_top.ne
  have hv_eq : v = ((c : ℂ)⁻¹ * v η₁) • (η₁ : 𝓢'(E, ℂ)) := by
    ext η
    have hη : η = (η 0) • η₁ := by ext x; simp [Subsingleton.elim x 0, hη₁]
    have hpair : (η₁ : 𝓢'(E, ℂ)) η = (c : ℂ) * η 0 := by
      rw [SchwartzMap.coe_apply]
      have hconst : (fun x : E ↦ η x • η₁ x) = fun _ ↦ η 0 := by
        ext x; simp [Subsingleton.elim x 0, hη₁]
      rw [hconst, integral_const, Measure.real_def, Complex.real_smul]
    rw [smul_apply, hpair, smul_eq_mul]
    conv_lhs => rw [hη, map_smul, smul_eq_mul]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    field_simp [hcC]
  rw [hv_eq]
  exact η₁.memSobolev.smul _

/-- **Elliptic Regularity Theorem (`thm: ellitic regularity`, `main.tex:486-514`)**: If `L` is an
elliptic constant-coefficient differential operator of formal order at most `m` on an open set
$\Omega \subseteq \mathbb{R}^n$ and $L u \in H^s_{\mathrm{loc}}(\Omega)$, then
$u \in H^{s + m}_{\mathrm{loc}}(\Omega)$. -/
theorem elliptic_regularity_local {n m : ℕ} {L : ConstCoeffPDO n m} (hL : L.IsElliptic)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ} {u : 𝓓'(Ω, ℂ)}
    (hLu : Distribution.MemLocalSobolev Ω s (L.applyDistr Ω u)) :
    Distribution.MemLocalSobolev Ω (s + (m : ℝ)) u := by
  by_cases hn : n = 0
  · subst hn; intro _; exact memSobolev_fin_zero _ _
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hm : m = 0
  · subst hm
    have hfin0 : multiIndexFinset n 0 = {0} := by
      ext α; simp only [mem_multiIndexFinset, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h0 ↦ funext fun i ↦ Nat.eq_zero_of_le_zero (h0 ▸ apply_le_multiIndexAbs α i),
        fun h0 ↦ h0 ▸ multiIndexAbs_zero n⟩
    have hcoeff : L.coeff 0 ≠ 0 := by
      have hp := (ConstCoeffPDO.isElliptic_iff L).mp hL (stdBasis n ⟨0, hnpos⟩) (stdBasis_ne_zero _)
      rw [ConstCoeffPDO.principalSymbol_def, hfin0,
        Finset.filter_true_of_mem (fun α hα ↦ by
          rw [Finset.mem_singleton.mp hα]; exact multiIndexAbs_zero n),
        Finset.sum_singleton, complexSymbolMonomial_zero, mul_one] at hp
      exact hp
    have hu_eq : u = (L.coeff 0)⁻¹ • L.applyDistr Ω u := by
      rw [ConstCoeffPDO.applyDistr_apply, hfin0]; simp [inv_smul_smul₀ hcoeff]
    rw [Nat.cast_zero, add_zero, hu_eq]
    exact hLu.smul (L.coeff 0)⁻¹
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  intro φ
  obtain ⟨ψ, hψ1, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨σ₀, hσ₀⟩ := Distribution.exists_memSobolev_cutoffToTemperedCLM ψ u
  let k : ℕ := max 1 (Nat.ceil (s + (m : ℝ) - σ₀))
  let σ : ℝ := s + (m : ℝ) - (k : ℝ)
  have hσ_le : σ ≤ σ₀ := by
    have hceil : s + (m : ℝ) - σ₀ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    dsimp only [σ]; linarith
  obtain ⟨chain, hchain0, hchain_last, hchain_step⟩ :=
    exists_nested_cutoff_chain φ ψ hψ1 k (le_max_left 1 _)
  have hind : ∀ j : ℕ, (hj : j ≤ k) →
      (Distribution.cutoffToTemperedCLM (chain ⟨j, Nat.lt_succ_of_le hj⟩) u).MemSobolev
        (σ + (j : ℝ)) 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ : Fin (k + 1)) = 0 from rfl, hchain0,
        Nat.cast_zero, add_zero]
      exact hσ₀.mono hσ_le
    | succ j ih =>
      intro hj
      let jF : Fin k := ⟨j, hj⟩
      have hprev := ih (Nat.le_of_lt hj)
      have hstep := hchain_step jF
      let ζ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
        (TestFunction.toSchwartzOnCLM Ω (chain jF.succ)).postcompCLM Complex.ofRealCLM
      have hζ_coe : (ζ : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (chain jF.succ x : ℂ) :=
        funext fun _ ↦ by simp [ζ]
      let r : ℝ := σ + (j : ℝ) + 1 - (m : ℝ)
      have hr_le_prev : r ≤ σ + (j : ℝ) := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        dsimp only [r]; linarith
      have hr_le_s : r ≤ s := by
        have hjk : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
        dsimp only [r, σ]; push_cast at hjk; linarith
      have hv_mem : (Distribution.cutoffToTemperedCLM (chain jF.succ) u).MemSobolev r 2 := by
        rw [cutoffToTemperedCLM_eq_smul_of_eventually_eq_one hstep u, ← hζ_coe]
        exact (hprev.smulLeftCLM ζ).mono hr_le_prev
      have hLv_eq :
          L.applyTempered (Distribution.cutoffToTemperedCLM (chain jF.succ) u) =
            Distribution.cutoffToTemperedCLM (chain jF.succ) (L.applyDistr Ω u) +
              pdoCommutator L ζ (Distribution.cutoffToTemperedCLM (chain jF.castSucc) u) := by
        rw [cutoffToTemperedCLM_eq_smul_of_eventually_eq_one hstep u,
          cutoffToTemperedCLM_applyDistr_eq_smul L hstep u, pdoCommutator_def, ← hζ_coe]
        abel
      have hLv_mem :
          (L.applyTempered (Distribution.cutoffToTemperedCLM (chain jF.succ) u)).MemSobolev
            r 2 := by
        rw [hLv_eq]
        have hterm2 := memSobolev_pdoCommutator L ζ hprev
        rw [show σ + (j : ℝ) - ((m : ℝ) - 1) = r by dsimp only [r]; ring] at hterm2
        exact ((hLu (chain jF.succ)).mono hr_le_s).add hterm2
      have hgain := elliptic_regularity_global hL hv_mem hLv_mem
      have hord : r + (m : ℝ) = σ + ((j + 1 : ℕ) : ℝ) := by dsimp only [r]; push_cast; ring
      simpa only [jF, Fin.succ_mk, hord] using hgain
  have hfinal := hind k le_rfl
  rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl, hchain_last,
    show σ + (k : ℝ) = s + (m : ℝ) by dsimp only [σ]; ring] at hfinal
  exact hfinal

/-! ### Section 6: Smoothness Corollary and Applications to Laplace and Cauchy–Riemann -/

/-- **Corollary `cor: Lu = Cinfty implies u is Cinfty` (`main.tex:516-521`)**: If `L` is an
elliptic constant-coefficient operator on an open set $\Omega \subseteq \mathbb{R}^n$ and $L u$ is
represented by a $C^\infty$ function on $\Omega$, then $u$ is represented by a $C^\infty$ function
on $\Omega$. -/
theorem elliptic_regularity_smooth {n m : ℕ} {L : ConstCoeffPDO n m} (hL : L.IsElliptic)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : 𝓓'(Ω, ℂ)}
    (hLu : ∃ f : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧ L.applyDistr Ω u = Distribution.ofFun Ω f volume ⊤) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) g Ω ∧ u = Distribution.ofFun Ω g volume ⊤ := by
  obtain ⟨f, hf, hEq⟩ := hLu
  refine Distribution.exists_contDiffOn_of_forall_memLocalSobolev fun t ↦ ?_
  have hLmem : Distribution.MemLocalSobolev Ω (t - (m : ℝ)) (L.applyDistr Ω u) := by
    rw [hEq]; exact Distribution.MemLocalSobolev.ofFun_of_contDiffOn hf (t - (m : ℝ))
  simpa only [sub_add_cancel] using elliptic_regularity_local hL hLmem

private theorem ofFun_zero_eq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Distribution.ofFun Ω (0 : EuclideanSpace ℝ (Fin n) → ℂ) volume ⊤ = 0 := by
  have h0 : LocallyIntegrableOn (0 : EuclideanSpace ℝ (Fin n) → ℂ) Ω volume :=
    locallyIntegrableOn_zero
  ext φ
  rw [Distribution.ofFun_apply h0]
  simp

/-- **Weyl's lemma / smoothness of harmonic distributions (`main.tex:522`)**: Every distributional
solution of Laplace's equation $\Delta u = 0$ on an open set $\Omega \subseteq \mathbb{R}^n$ is
represented by a $C^\infty$ function on $\Omega$. -/
theorem harmonic_distribution_is_smooth {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : 𝓓'(Ω, ℂ)} (hu : (laplacianPDO n).applyDistr Ω u = 0) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) g Ω ∧ u = Distribution.ofFun Ω g volume ⊤ :=
  elliptic_regularity_smooth (laplacianPDO_isElliptic n)
    ⟨0, contDiffOn_const, hu.trans (ofFun_zero_eq Ω).symm⟩

/-- **Smoothness of holomorphic distributions (`main.tex:524`)**: Every distributional solution of
the Cauchy–Riemann equation $(\partial_1 + i \partial_2) u = 0$ on an open set
$\Omega \subseteq \mathbb{R}^2$ is represented by a $C^\infty$ function on $\Omega$. -/
theorem cauchyRiemann_distribution_is_smooth {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : 𝓓'(Ω, ℂ)} (hu : cauchyRiemannPDO.applyDistr Ω u = 0) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) g Ω ∧ u = Distribution.ofFun Ω g volume ⊤ :=
  elliptic_regularity_smooth cauchyRiemannPDO_isElliptic
    ⟨0, contDiffOn_const, hu.trans (ofFun_zero_eq Ω).symm⟩

end Papers.arxiv_2606_14994
