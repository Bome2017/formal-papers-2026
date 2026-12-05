module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashkoor Ali, "Gelation and Positivity of
   Solutions to the Discrete Oort--Hulst--Safronov Coagulation Equation", arXiv:2607.26167,
   https://arxiv.org/abs/2607.26167. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26167.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weak Formulation for the Discrete Oort--Hulst--Safronov Equation

This module establishes the full infinite-series weak formulation (Lemma 2.2)
for solutions to the discrete Oort--Hulst--Safronov coagulation equations under bounded test
sequences $(\psi_i)_{i \ge 1}$:
$$
  \sum_{i=1}^\infty \psi_i\,\omega_i(t)
  = \sum_{i=1}^\infty \psi_i\,\omega_i^{\mathrm{in}}
  + \int_0^t \sum_{\substack{i, j \ge 1 \\ i \ge j}}
    \Phi_\psi(i, j)\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)\,ds.
$$

## Main declarations

* `Papers.arxiv_2607_26167.TriangularPair`: the summation domain
  $\{ (i, j) \in \mathbb{N}_+^2 \mid j \le i \}$.
* `Papers.arxiv_2607_26167.weightedTriangularFlux`: the double sum
  $\sum_{i \ge j \ge 1} \Phi_\psi(i, j)\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)$.
* `Papers.arxiv_2607_26167.IntegrableWeightedFlux`: local time-integrability of the triangular
  flux majorant $\sum_{i \ge j \ge 1} i\,\Lambda_{i,j}\,\omega_i(s)\,\omega_j(s)$ on $[0, t]$,
  which justifies interchanging summation and integration in Lemma 2.2.
* `Papers.arxiv_2607_26167.weak_formulation`: Lemma 2.2.
* `Papers.arxiv_2607_26167.not_summable_triangular_flux_of_finiteMass`: explicit example showing
  that $M_1^{\mathrm{in}} < \infty$ alone does not make the double sum in Lemma 2.2 converge
  without a weighted flux integrability hypothesis.

## Source correspondence

* `MA-DOHS-25JUL26.tex` (`arXiv:2607.26167`):
  * Lemma 2.2: `weightedTriangularFlux`, `IntegrableWeightedFlux`, `weak_formulation`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_26167

/-! ### Triangular Summation Domain and Weighted Flux -/

/-- The triangular index set $\{ (i, j) \in \mathbb{N}_+ \times \mathbb{N}_+ \mid j \le i \}$. -/
abbrev TriangularPair : Type :=
  { p : ℕ+ × ℕ+ // p.2 ≤ p.1 }

/-- The double sum $\sum_{i \ge j \ge 1} \Phi_\psi(i, j)\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)$
appearing on the right-hand side of the weak formulation (Lemma 2.2). -/
noncomputable def weightedTriangularFlux (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ)
    (ψ : ℕ+ → ℝ) (s : ℝ) : ℝ :=
  ∑' p : TriangularPair, fluxCoeff ψ p.1.1 p.1.2 * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s

/-- Majorant series $\sum_{i \ge j \ge 1} i\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)$ controlling
$|\Phi_\psi(i, j)|\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)$ uniformly for every bounded test
sequence $\psi$. -/
noncomputable def triangularFluxMajorant (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑' p : TriangularPair, ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s

/-- Sufficient integrability hypothesis for Lemma 2.2: on $[0, t]$, the triangular flux majorant
$\sum_{i \ge j \ge 1} i\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)$ converges pointwise and is
integrable over $[0, t]$. -/
def IntegrableWeightedFlux (Λ : ℕ+ → ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) t,
    Summable (fun p : TriangularPair ↦
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s)) ∧
  IntegrableOn (triangularFluxMajorant Λ ω) (Set.Icc 0 t)

/-! ### Boundedness and Truncation Lemmas -/

private lemma abs_fluxCoeff_le {ψ : ℕ+ → ℝ} {B : ℝ} (hB : ∀ i : ℕ+, |ψ i| ≤ B)
    {i j : ℕ+} (hji : j ≤ i) :
    |fluxCoeff ψ i j| ≤ 3 * B * ((i : ℕ) : ℝ) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have hi1 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast i.pos
  have hji' : ((j : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast hji
  rw [fluxCoeff_apply]
  calc |(ψ (i + 1) - ψ i) * ((j : ℕ) : ℝ) - ψ j|
      ≤ |(ψ (i + 1) - ψ i) * ((j : ℕ) : ℝ)| + |ψ j| := abs_sub _ _
    _ = ((j : ℕ) : ℝ) * |ψ (i + 1) - ψ i| + |ψ j| := by
        rw [abs_mul, mul_comm |ψ (i + 1) - ψ i|, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ((j : ℕ) : ℝ) * (|ψ (i + 1)| + |ψ i|) + |ψ j| := by
        gcongr
        exact abs_sub _ _
    _ ≤ ((i : ℕ) : ℝ) * (B + B) + B := by
        have h1 := hB (i + 1)
        have h2 := hB i
        have h3 := hB j
        nlinarith
    _ ≤ 3 * B * ((i : ℕ) : ℝ) := by nlinarith

private def finsetTriangular (N : ℕ+) : Finset TriangularPair :=
  (Finset.Ico (1 : ℕ+) N ×ˢ Finset.Ico (1 : ℕ+) N).subtype (fun p ↦ p.2 ≤ p.1)

private lemma finsetTriangular_sum_eq (N : ℕ+) (f : ℕ+ → ℕ+ → ℝ) :
    (∑ p ∈ finsetTriangular N, f p.1.1 p.1.2) =
      ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i, f i j := by
  unfold finsetTriangular
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ+ × ℕ+ ↦ f p.1 p.2),
    Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i < N := (Finset.mem_Ico.mp hi).2
  have hsub : Finset.Icc (1 : ℕ+) i ⊆ Finset.Ico (1 : ℕ+) N := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_Ico.mpr ⟨hj.1, lt_of_le_of_lt hj.2 hiN⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
    simp [hji]
  · intro j _ hjnot
    have hnotji : ¬(j ≤ i) := by
      intro hji
      exact hjnot (Finset.mem_Icc.mpr ⟨one_le, hji⟩)
    simp [hnotji]

private lemma finsetTriangular_monotone {M N : ℕ+} (hMN : M ≤ N) :
    finsetTriangular M ⊆ finsetTriangular N := by
  intro p hp
  simp only [finsetTriangular, Finset.mem_subtype, Finset.mem_product] at hp ⊢
  exact ⟨Finset.Ico_subset_Ico_right hMN hp.1, Finset.Ico_subset_Ico_right hMN hp.2⟩

private lemma finsetTriangular_sdiff_succ (N : ℕ+) (f : ℕ+ → ℕ+ → ℝ) :
    (∑ p ∈ finsetTriangular (N + 1) \ finsetTriangular N, f p.1.1 p.1.2) =
      ∑ j ∈ Finset.Icc (1 : ℕ+) N, f N j := by
  have hsubN : finsetTriangular N ⊆ finsetTriangular (N + 1) :=
    finsetTriangular_monotone (by change (N : ℕ) ≤ (N : ℕ) + 1; omega)
  rw [Finset.sum_sdiff_eq_sub hsubN, finsetTriangular_sum_eq N f, finsetTriangular_sum_eq (N + 1) f]
  have hNlt : N < N + 1 := by
    change (N : ℕ) < (N : ℕ) + 1
    omega
  have hIco : Finset.Ico (1 : ℕ+) (N + 1) = insert N (Finset.Ico (1 : ℕ+) N) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨h1, hlt⟩
      have hle : (x : ℕ) ≤ (N : ℕ) := by
        have : (x : ℕ) < (N : ℕ) + 1 := hlt
        omega
      rcases eq_or_lt_of_le (show x ≤ N from hle) with hxeq | hlt'
      · exact Or.inl hxeq
      · exact Or.inr ⟨h1, hlt'⟩
    · rintro (hxeq | ⟨h1, hlt'⟩)
      · rw [hxeq]
        exact ⟨one_le, hNlt⟩
      · exact ⟨h1, lt_trans hlt' hNlt⟩
  have hnotmem : N ∉ Finset.Ico (1 : ℕ+) N := by simp
  rw [hIco, Finset.sum_insert hnotmem, add_sub_cancel_right]

private lemma tendsto_finsetTriangular_atTop :
    Tendsto finsetTriangular atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨(s.sup (fun p : TriangularPair ↦ p.1.1)) + 1, fun N hN p hp ↦ ?_⟩
  simp only [finsetTriangular, Finset.mem_subtype, Finset.mem_product]
  have hle : p.1.1 ≤ s.sup (fun q : TriangularPair ↦ q.1.1) :=
    Finset.le_sup (f := fun q : TriangularPair ↦ q.1.1) hp
  have hlt1 : p.1.1 < (s.sup (fun q : TriangularPair ↦ q.1.1)) + 1 := by
    have hle' : (p.1.1 : ℕ) ≤ ((s.sup (fun q : TriangularPair ↦ q.1.1) : ℕ+) : ℕ) := hle
    change (p.1.1 : ℕ) < ((s.sup (fun q : TriangularPair ↦ q.1.1) : ℕ+) : ℕ) + 1
    omega
  have hltN : p.1.1 < N := lt_of_lt_of_le hlt1 hN
  exact ⟨Finset.mem_Ico.mpr ⟨one_le, hltN⟩,
    Finset.mem_Ico.mpr ⟨one_le, lt_of_le_of_lt p.2 hltN⟩⟩

private lemma tendsto_tsum_of_bounded_mul {ω : ℕ+ → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hM1 : FiniteMass ω) {ψ : ℕ+ → ℝ} {B : ℝ} (hB : ∀ i, |ψ i| ≤ B) :
    Summable (fun i : ℕ+ ↦ ψ i * ω i) ∧
      Tendsto (fun N : ℕ+ ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i)
        atTop (𝓝 (∑' i : ℕ+, ψ i * ω i)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have hdom : Summable (fun i : ℕ+ ↦ B * (((i : ℕ) : ℝ) * ω i)) := hM1.mul_left B
  have hsum : Summable (fun i : ℕ+ ↦ ψ i * ω i) := by
    refine Summable.of_norm_bounded hdom fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω i)]
    have hi1 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast i.pos
    have h1 := hB i
    have h2 := hω i
    calc |ψ i| * ω i ≤ B * ω i := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ B * (((i : ℕ) : ℝ) * ω i) := mul_le_mul_of_nonneg_left (by nlinarith) hB0
  exact ⟨hsum, tendsto_sum_Icc_pnat hsum⟩

private lemma mergeLossSum_le_sdiff_succ {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    {ω : ℕ+ → ℝ} (hω : ∀ i, 0 ≤ ω i) (N : ℕ+) :
    mergeLossSum Λ ω N ≤
      ∑ p ∈ finsetTriangular (N + 1) \ finsetTriangular N,
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 * ω p.1.2 := by
  rw [finsetTriangular_sdiff_succ N (fun i j ↦ ((i : ℕ) : ℝ) * Λ i j * ω i * ω j),
    mergeLossSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjN : ((j : ℕ) : ℝ) ≤ (N : ℕ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hnonneg : 0 ≤ Λ N j * ω N * ω j :=
    mul_nonneg (mul_nonneg (hΛ.nonneg N j) (hω N)) (hω j)
  calc ω N * (((j : ℕ) : ℝ) * Λ N j * ω j)
      = ((j : ℕ) : ℝ) * (Λ N j * ω N * ω j) := by ring
    _ ≤ ((N : ℕ) : ℝ) * (Λ N j * ω N * ω j) := mul_le_mul_of_nonneg_right hjN hnonneg
    _ = ((N : ℕ) : ℝ) * Λ N j * ω N * ω j := by ring

private lemma boundary_merge_tendsto_zero {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    {ω : ℕ+ → ℝ → ℝ} {s : ℝ} (hω : ∀ i, 0 ≤ ω i s)
    {ψ : ℕ+ → ℝ} {B : ℝ} (hB : ∀ i, |ψ i| ≤ B)
    (hs : Summable (fun p : TriangularPair ↦
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s)) :
    Tendsto (fun N : ℕ+ ↦ ψ N * mergeLossSum Λ (fun k ↦ ω k s) N) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have htail : Tendsto (fun N : ℕ+ ↦
      ∑ p ∈ finsetTriangular (N + 1) \ finsetTriangular N,
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ+ ↦ ∑ p ∈ finsetTriangular N,
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) atTop
        (𝓝 (triangularFluxMajorant Λ ω s)) :=
      hs.hasSum.comp tendsto_finsetTriangular_atTop
    have hlim' : Tendsto (fun N : ℕ+ ↦ ∑ p ∈ finsetTriangular (N + 1),
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) atTop
        (𝓝 (triangularFluxMajorant Λ ω s)) := by
      refine hlim.comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨M, fun N hN ↦ le_trans hN ?_⟩
      change (N : ℕ) ≤ (N : ℕ) + 1
      omega
    have hsub := hlim'.sub hlim
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have hsubN : finsetTriangular N ⊆ finsetTriangular (N + 1) :=
      finsetTriangular_monotone (by change (N : ℕ) ≤ (N : ℕ) + 1; omega)
    rw [Finset.sum_sdiff_eq_sub hsubN]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (htail.const_mul B) ε hε
  refine ⟨M, fun N hN ↦ ?_⟩
  have h2 : 0 ≤ mergeLossSum Λ (fun k ↦ ω k s) N :=
    mul_nonneg (hω N) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg N j)) (hω j))
  have hle_sdiff := mergeLossSum_le_sdiff_succ hΛ hω N
  have hnonneg : 0 ≤ ∑ p ∈ finsetTriangular (N + 1) \ finsetTriangular N,
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s := le_trans h2 hle_sdiff
  have hnorm : ‖ψ N * mergeLossSum Λ (fun k ↦ ω k s) N‖ ≤
      B * ∑ p ∈ finsetTriangular (N + 1) \ finsetTriangular N,
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc |ψ N| * mergeLossSum Λ (fun k ↦ ω k s) N
        ≤ B * mergeLossSum Λ (fun k ↦ ω k s) N := mul_le_mul_of_nonneg_right (hB N) h2
      _ ≤ B * ∑ p ∈ finsetTriangular (N + 1) \ finsetTriangular N,
            ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
          mul_le_mul_of_nonneg_left hle_sdiff hB0
  have hM' := hM N hN
  rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hB0 hnonneg)] at hM'
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hnorm hM'

private lemma tsum_tail_frag_eq_triangular {Λ : ℕ+ → ℕ+ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) {ω : ℕ+ → ℝ} {N i : ℕ+} (hiN : i ≤ N) :
    (∑' j : ℕ+, if N ≤ j then Λ i j * ω i * ω j else 0) =
      ∑' p : TriangularPair,
        if p.1.2 = i ∧ N ≤ p.1.1 then Λ p.1.1 p.1.2 * ω p.1.1 * ω p.1.2 else 0 := by
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun p : Function.support (fun p : TriangularPair ↦
      if p.1.2 = i ∧ N ≤ p.1.1 then Λ p.1.1 p.1.2 * ω p.1.1 * ω p.1.2 else 0) ↦
      p.1.1.1) ?_ ?_ ?_
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have ha := a.2
    have hb := b.2
    rw [Function.mem_support] at ha hb
    have ha2 : a.1.1.2 = i := by
      by_contra hnot
      simp [hnot] at ha
    have hb2 : b.1.1.2 = i := by
      by_contra hnot
      simp [hnot] at hb
    exact Prod.ext hab (ha2.trans hb2.symm)
  · intro j hj
    rw [Function.mem_support] at hj
    have hNj : N ≤ j := by
      by_contra hnot
      simp [hnot] at hj
    refine ⟨⟨⟨(j, i), le_trans hiN hNj⟩, ?_⟩, rfl⟩
    rw [Function.mem_support]
    simp only [hNj, and_self, ↓reduceIte]
    simp only [hNj, ↓reduceIte] at hj
    rw [hΛ.symm j i]
    intro heq
    exact hj (by linarith [show Λ i j * ω i * ω j = Λ i j * ω j * ω i by ring])
  · intro a
    have ha := a.2
    rw [Function.mem_support] at ha
    have hcond : a.1.1.2 = i ∧ N ≤ a.1.1.1 := by
      by_contra hnot
      simp [hnot] at ha
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    rw [hΛ.symm i a.1.1.1]
    ring

private lemma sum_Icc_tail_frag_le_majorant_sub {Λ : ℕ+ → ℕ+ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) {ω : ℕ+ → ℝ → ℝ} {s : ℝ} (hω : ∀ i, 0 ≤ ω i s)
    (hs : Summable (fun p : TriangularPair ↦
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s))
    (N : ℕ+) :
    (∑ i ∈ Finset.Icc (1 : ℕ+) N,
      ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) ≤
    triangularFluxMajorant Λ ω s - ∑ p ∈ finsetTriangular N,
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s := by
  have hsumm_pair : ∀ i ∈ Finset.Icc (1 : ℕ+) N,
      Summable (fun p : TriangularPair ↦
        if p.1.2 = i ∧ N ≤ p.1.1 then
          Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0) := by
    intro i _
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hs
    · split_ifs
      · exact mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω _)) (hω _)
      · exact le_rfl
    · split_ifs
      · have hp1 : (1 : ℝ) ≤ (p.1.1 : ℕ) := by exact_mod_cast p.1.1.pos
        have hnonneg : 0 ≤ Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
          mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω _)) (hω _)
        nlinarith
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (hΛ.nonneg _ _)) (hω _)) (hω _)
  have htsum_eq :
      (∑ i ∈ Finset.Icc (1 : ℕ+) N,
        ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) =
      ∑' p : TriangularPair,
        if p.1.2 ≤ N ∧ N ≤ p.1.1 then
          Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0 := by
    calc (∑ i ∈ Finset.Icc (1 : ℕ+) N,
            ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)
        = ∑ i ∈ Finset.Icc (1 : ℕ+) N,
            ∑' p : TriangularPair,
              if p.1.2 = i ∧ N ≤ p.1.1 then
                Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact tsum_tail_frag_eq_triangular hΛ (ω := fun k ↦ ω k s)
            (Finset.mem_Icc.mp hi).2
      _ = ∑' p : TriangularPair, ∑ i ∈ Finset.Icc (1 : ℕ+) N,
            if p.1.2 = i ∧ N ≤ p.1.1 then
              Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0 :=
          (Summable.tsum_finsetSum hsumm_pair).symm
      _ = ∑' p : TriangularPair,
            if p.1.2 ≤ N ∧ N ≤ p.1.1 then
              Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0 := by
          refine tsum_congr fun p ↦ ?_
          by_cases hN : N ≤ p.1.1
          · by_cases hi : p.1.2 ≤ N
            · have hmem : p.1.2 ∈ Finset.Icc (1 : ℕ+) N := Finset.mem_Icc.mpr ⟨one_le, hi⟩
              rw [Finset.sum_eq_single p.1.2]
              · simp [hN, hi]
              · intro b _ hb
                simp [Ne.symm hb]
              · intro hnot
                exact absurd hmem hnot
            · have hsum0 : ∑ i ∈ Finset.Icc (1 : ℕ+) N,
                  (if p.1.2 = i ∧ N ≤ p.1.1 then
                    Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0) = 0 := by
                refine Finset.sum_eq_zero fun i hi' ↦ ?_
                have hle : i ≤ N := (Finset.mem_Icc.mp hi').2
                have hne : p.1.2 ≠ i := fun heq ↦ hi (heq ▸ hle)
                simp [hne]
              rw [hsum0]
              simp [hi]
          · simp [hN]
  rw [htsum_eq]
  have hsumm_lhs : Summable (fun p : TriangularPair ↦
      if p.1.2 ≤ N ∧ N ≤ p.1.1 then
        Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s else 0) := by
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hs
    · split_ifs
      · exact mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω _)) (hω _)
      · exact le_rfl
    · split_ifs
      · have hp1 : (1 : ℝ) ≤ (p.1.1 : ℕ) := by exact_mod_cast p.1.1.pos
        have hnonneg : 0 ≤ Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
          mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω _)) (hω _)
        nlinarith
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (hΛ.nonneg _ _)) (hω _)) (hω _)
  have hsplit := hs.sum_add_tsum_compl (s := finsetTriangular N)
  rw [triangularFluxMajorant, ← hsplit, add_sub_cancel_left]
  have hcompl := tsum_subtype (finsetTriangular N : Set TriangularPair)ᶜ
    (fun p : TriangularPair ↦ ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s)
  rw [hcompl]
  refine hsumm_lhs.tsum_le_tsum (fun p ↦ ?_) (hs.indicator _)
  by_cases hp : p ∈ finsetTriangular N
  · simp only [finsetTriangular, Finset.mem_subtype, Finset.mem_product, Finset.mem_Ico] at hp
    have hnotN : ¬(N ≤ p.1.1) := not_le.mpr hp.1.2
    have hnotmem : p ∉ (finsetTriangular N : Set TriangularPair)ᶜ := by
      simp [finsetTriangular, hp]
    rw [Set.indicator_of_notMem hnotmem]
    simp [hnotN]
  · rw [Set.indicator_of_mem hp]
    by_cases hcond : p.1.2 ≤ N ∧ N ≤ p.1.1
    · simp only [hcond, and_self, ↓reduceIte]
      have hp1 : (1 : ℝ) ≤ (p.1.1 : ℕ) := by exact_mod_cast p.1.1.pos
      have hnonneg : 0 ≤ Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
        mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω _)) (hω _)
      nlinarith
    · simp only [hcond, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hΛ.nonneg _ _)) (hω _)) (hω _)

private lemma boundary_frag_tendsto_zero {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    {ω : ℕ+ → ℝ → ℝ} {s : ℝ} (hω : ∀ i, 0 ≤ ω i s)
    {ψ : ℕ+ → ℝ} {B : ℝ} (hB : ∀ i, |ψ i| ≤ B)
    (hs : Summable (fun p : TriangularPair ↦
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s)) :
    Tendsto (fun N : ℕ+ ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
      (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have hlim : Tendsto (fun N : ℕ+ ↦ ∑ p ∈ finsetTriangular N,
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) atTop
      (𝓝 (triangularFluxMajorant Λ ω s)) :=
    hs.hasSum.comp tendsto_finsetTriangular_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε / (B + 1)) (div_pos hε (by linarith))
  refine ⟨M, fun N hN ↦ ?_⟩
  have hsum_le := sum_Icc_tail_frag_le_majorant_sub hΛ hω hs N
  have hbound :
      ‖∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
        (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖ ≤
      B * (triangularFluxMajorant Λ ω s - ∑ p ∈ finsetTriangular N,
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) := by
    calc ‖∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ‖ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, B *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hts : 0 ≤ ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0 :=
            tsum_nonneg fun j ↦ by
              split_ifs
              · exact mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω _)) (hω _)
              · exact le_rfl
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]
          exact mul_le_mul_of_nonneg_right (hB i) hts
      _ = B * ∑ i ∈ Finset.Icc (1 : ℕ+) N,
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by rw [← Finset.mul_sum]
      _ ≤ B * (triangularFluxMajorant Λ ω s - ∑ p ∈ finsetTriangular N,
            ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) :=
          mul_le_mul_of_nonneg_left hsum_le hB0
  have hM' := hM N hN
  have hle_tot : ∑ p ∈ finsetTriangular N,
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s ≤
      triangularFluxMajorant Λ ω s :=
    hs.sum_le_tsum _ fun p _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hΛ.nonneg _ _)) (hω _)) (hω _)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tot)] at hM'
  rw [Real.dist_eq, sub_zero]
  have hB1 : 0 < B + 1 := by linarith
  have hdiff_lt : triangularFluxMajorant Λ ω s - ∑ p ∈ finsetTriangular N,
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s < ε / (B + 1) := hM'
  have hmul_le : B * (triangularFluxMajorant Λ ω s - ∑ p ∈ finsetTriangular N,
      ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) ≤ B * (ε / (B + 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hdiff_lt) hB0
  have hfrac : B * (ε / (B + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith
  exact lt_of_le_of_lt hbound (lt_of_le_of_lt hmul_le hfrac)

/-! ### Lemma 2.2: Full Weak Formulation -/

/-- **Weak formulation (Lemma 2.2)**: let $(\omega_i(t))$ be a solution in the
sense of Definition 2.1 with finite mass, let $(\psi_i)_{i \ge 1}$ be any bounded sequence of
real numbers, and assume `IntegrableWeightedFlux Λ ω t` on $[0, t]$ ($t \ge 0$). Then
$$
  \sum_{i=1}^\infty \psi_i\,\omega_i(t)
  = \sum_{i=1}^\infty \psi_i\,\omega_i^{\mathrm{in}}
  + \int_0^t \sum_{\substack{i, j \ge 1 \\ i \ge j}}
    \Phi_\psi(i, j)\,\Lambda_{i, j}\,\omega_i(s)\,\omega_j(s)\,ds.
$$ -/
theorem weak_formulation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hM1In : FiniteMass ωIn) {t : ℝ} (ht : 0 ≤ t)
    (hM1t : FiniteMass (fun i ↦ ω i t))
    (hflux : IntegrableWeightedFlux Λ ω t)
    {ψ : ℕ+ → ℝ} {B : ℝ} (hB : ∀ i : ℕ+, |ψ i| ≤ B) :
    (∑' i : ℕ+, ψ i * ω i t) =
      (∑' i : ℕ+, ψ i * ωIn i) +
        ∫ s in (0 : ℝ)..t, weightedTriangularFlux Λ ω ψ s := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have hlim_t := (tendsto_tsum_of_bounded_mul (fun i ↦ hω.nonneg i t ht) hM1t hB).2
  have hlim_0 := (tendsto_tsum_of_bounded_mul hω.initial_nonneg hM1In hB).2
  have hlim_lhs : Tendsto (fun N : ℕ+ ↦
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i)) atTop
      (𝓝 ((∑' i : ℕ+, ψ i * ω i t) - (∑' i : ℕ+, ψ i * ωIn i))) :=
    hlim_t.sub hlim_0
  let F : ℕ+ → ℝ → ℝ := fun N s ↦
    (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
      fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
    ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
      (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)
  have hae_tendsto : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      Tendsto (fun N : ℕ+ ↦ F N s) atTop (𝓝 (weightedTriangularFlux Λ ω ψ s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
    have hsmaj := hflux.1 s hsIcc
    have hs_psi : Summable (fun p : TriangularPair ↦
        fluxCoeff ψ p.1.1 p.1.2 * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) := by
      refine Summable.of_norm_bounded (hsmaj.mul_left (3 * B)) fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hΛ.nonneg _ _), abs_of_nonneg (hω.nonneg _ s hsIcc.1),
        abs_of_nonneg (hω.nonneg _ s hsIcc.1)]
      have hfc := abs_fluxCoeff_le hB p.2
      have h1 : 0 ≤ Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
        mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω.nonneg _ s hsIcc.1)) (hω.nonneg _ s hsIcc.1)
      nlinarith
    have h1 : Tendsto (fun N : ℕ+ ↦
        ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i s * ω j s) atTop
        (𝓝 (weightedTriangularFlux Λ ω ψ s)) := by
      have hcomp := hs_psi.hasSum.comp tendsto_finsetTriangular_atTop
      refine hcomp.congr fun N ↦ ?_
      exact finsetTriangular_sum_eq N fun i j ↦ fluxCoeff ψ i j * Λ i j * ω i s * ω j s
    have h2 := boundary_merge_tendsto_zero hΛ (fun i ↦ hω.nonneg i s hsIcc.1) hB hsmaj
    have h3 := boundary_frag_tendsto_zero hΛ (fun i ↦ hω.nonneg i s hsIcc.1) hB hsmaj
    simpa [F] using (h1.sub h2).sub h3
  have hae_bound : ∀ N : ℕ+, ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      ‖F N s‖ ≤ (3 * B + 2 * B) * triangularFluxMajorant Λ ω s := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
    have hsmaj := hflux.1 s hsIcc
    have h1 : ‖∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
        fluxCoeff ψ i j * Λ i j * ω i s * ω j s‖ ≤
        3 * B * triangularFluxMajorant Λ ω s := by
      rw [← finsetTriangular_sum_eq]
      calc ‖∑ p ∈ finsetTriangular N,
              fluxCoeff ψ p.1.1 p.1.2 * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s‖
          ≤ ∑ p ∈ finsetTriangular N,
              ‖fluxCoeff ψ p.1.1 p.1.2 * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p ∈ finsetTriangular N,
              3 * B * (((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (hΛ.nonneg _ _), abs_of_nonneg (hω.nonneg _ s hsIcc.1),
              abs_of_nonneg (hω.nonneg _ s hsIcc.1)]
            have hfc := abs_fluxCoeff_le hB p.2
            have hnonneg : 0 ≤ Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
              mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω.nonneg _ s hsIcc.1))
                (hω.nonneg _ s hsIcc.1)
            nlinarith
        _ = 3 * B * ∑ p ∈ finsetTriangular N,
              ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * B * triangularFluxMajorant Λ ω s := by
            refine mul_le_mul_of_nonneg_left (hsmaj.sum_le_tsum _ fun p _ ↦ ?_) (by linarith)
            exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (hΛ.nonneg _ _)) (hω.nonneg _ s hsIcc.1)) (hω.nonneg _ s hsIcc.1)
    have h2 : ‖ψ N * mergeLossSum Λ (fun k ↦ ω k s) N‖ ≤
        B * triangularFluxMajorant Λ ω s := by
      have h2' : 0 ≤ mergeLossSum Λ (fun k ↦ ω k s) N :=
        mul_nonneg (hω.nonneg N s hsIcc.1) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg _ _))
            (hω.nonneg _ s hsIcc.1))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2']
      have hm_le : mergeLossSum Λ (fun k ↦ ω k s) N ≤ triangularFluxMajorant Λ ω s :=
        le_trans (mergeLossSum_le_sdiff_succ hΛ (fun i ↦ hω.nonneg i s hsIcc.1) N)
          (hsmaj.sum_le_tsum _ fun p _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (hΛ.nonneg _ _)) (hω.nonneg _ s hsIcc.1)) (hω.nonneg _ s hsIcc.1))
      calc |ψ N| * mergeLossSum Λ (fun k ↦ ω k s) N
          ≤ B * mergeLossSum Λ (fun k ↦ ω k s) N := mul_le_mul_of_nonneg_right (hB N) h2'
        _ ≤ B * triangularFluxMajorant Λ ω s := mul_le_mul_of_nonneg_left hm_le hB0
    have h3 : ‖∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
        (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖ ≤
        B * triangularFluxMajorant Λ ω s := by
      have hsub := sum_Icc_tail_frag_le_majorant_sub hΛ (fun i ↦ hω.nonneg i s hsIcc.1) hsmaj N
      have hfin_nonneg : 0 ≤ ∑ p ∈ finsetTriangular N,
          ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ω p.1.1 s * ω p.1.2 s :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (hΛ.nonneg _ _)) (hω.nonneg _ s hsIcc.1)) (hω.nonneg _ s hsIcc.1)
      calc ‖∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
              (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖
          ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ‖ψ i *
              (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, B *
              (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hts : 0 ≤ ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0 :=
              tsum_nonneg fun j ↦ by
                split_ifs
                · exact mul_nonneg (mul_nonneg (hΛ.nonneg _ _) (hω.nonneg _ s hsIcc.1))
                    (hω.nonneg _ s hsIcc.1)
                · exact le_rfl
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]
            exact mul_le_mul_of_nonneg_right (hB i) hts
        _ = B * ∑ i ∈ Finset.Icc (1 : ℕ+) N,
              (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by rw [← Finset.mul_sum]
        _ ≤ B * triangularFluxMajorant Λ ω s :=
            mul_le_mul_of_nonneg_left (by linarith) hB0
    calc ‖F N s‖
        ≤ ‖(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
            ψ N * mergeLossSum Λ (fun k ↦ ω k s) N‖ +
          ‖∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
              (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖ := norm_sub_le _ _
      _ ≤ ‖∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              fluxCoeff ψ i j * Λ i j * ω i s * ω j s‖ +
          ‖ψ N * mergeLossSum Λ (fun k ↦ ω k s) N‖ +
          ‖∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
              (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ (3 * B + 2 * B) * triangularFluxMajorant Λ ω s := by linarith
  have hmeas : ∀ N : ℕ+, AEStronglyMeasurable (F N) (volume.restrict (Set.Ioc 0 t)) := by
    intro N
    refine AEStronglyMeasurable.sub (AEStronglyMeasurable.sub ?_ ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
      refine (((aestronglyMeasurable_const.mul
        ((hω.continuousOn i ht).aestronglyMeasurable measurableSet_Icc)).mul
        ((hω.continuousOn j ht).aestronglyMeasurable measurableSet_Icc))).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    · exact ((aestronglyMeasurable_const.mul
        (hω.integrableOn_mergeLoss hΛ N ht).aestronglyMeasurable)).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    · refine Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦ ?_
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      have hfrag_m : AEStronglyMeasurable (fun s ↦ fragLossSum Λ (fun k ↦ ω k s) i)
          (volume.restrict (Set.Ioc 0 t)) :=
        (hω.integrableOn_fragLoss hΛ i ht).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      have hfin_m : AEStronglyMeasurable
          (fun s ↦ ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s)
          (volume.restrict (Set.Ioc 0 t)) := by
        refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        refine (((aestronglyMeasurable_const.mul
          ((hω.continuousOn i ht).aestronglyMeasurable measurableSet_Icc)).mul
          ((hω.continuousOn j ht).aestronglyMeasurable measurableSet_Icc))).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      have hae_eq : (fun s ↦ ψ i * ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)
          =ᵐ[volume.restrict (Set.Ioc 0 t)]
          fun s ↦ ψ i * (fragLossSum Λ (fun k ↦ ω k s) i -
            ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        congr 1
        have hsum := (hω.summable_fragLoss i (le_of_lt hs.1)).sum_add_tsum_compl
          (s := Finset.Ico i N)
        have hfin_eq : (∑ x ∈ Finset.Ico i N, if i ≤ x then Λ i x * ω i s * ω x s else 0) =
            ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).1]
        rw [fragLossSum_apply, ← hsum, hfin_eq, add_sub_cancel_left]
        have hcompl := tsum_subtype (Finset.Ico i N : Set ℕ+)ᶜ
          (fun j ↦ if i ≤ j then Λ i j * ω i s * ω j s else 0)
        rw [hcompl]
        refine tsum_congr fun j ↦ ?_
        by_cases hj : j ∈ Finset.Ico i N
        · rw [Finset.mem_Ico] at hj
          have hnotNj : ¬(N ≤ j) := not_le.mpr hj.2
          have hnotmem : j ∉ (Finset.Ico i N : Set ℕ+)ᶜ := by simp [hj]
          rw [Set.indicator_of_notMem hnotmem]
          simp [hnotNj]
        · have hmem : j ∈ (Finset.Ico i N : Set ℕ+)ᶜ := hj
          rw [Set.indicator_of_mem hmem]
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          rcases hj with hij | hNj
          · have hnotNj : ¬(N ≤ j) := not_le.mpr (lt_of_lt_of_le hij hiN)
            have hnotij : ¬(i ≤ j) := not_le.mpr hij
            simp [hnotNj, hnotij]
          · have hij : i ≤ j := le_trans hiN hNj
            simp [hij, hNj]
      exact (aestronglyMeasurable_const.mul (hfrag_m.sub hfin_m)).congr hae_eq.symm
  have hdom_int : Integrable (fun s ↦ (3 * B + 2 * B) * triangularFluxMajorant Λ ω s)
      (volume.restrict (Set.Ioc 0 t)) :=
    (hflux.2.mono_set Set.Ioc_subset_Icc_self).const_mul (3 * B + 2 * B)
  have hlim_rhs : Tendsto (fun N : ℕ+ ↦ ∫ s in (0 : ℝ)..t, F N s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, weightedTriangularFlux Λ ω ψ s)) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hmeas) (Eventually.of_forall hae_bound) hdom_int hae_tendsto
  have heq_seq : (fun N : ℕ+ ↦
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i)) =
      fun N : ℕ+ ↦ ∫ s in (0 : ℝ)..t, F N s := by
    ext N
    exact hω.partial_sum_eq hΛ ψ N ht
  rw [heq_seq] at hlim_lhs
  have huniq := tendsto_nhds_unique hlim_lhs hlim_rhs
  linarith

/-! ### Necessity of Weighted Flux Integrability Beyond Finite Mass -/

/-- Counterexample showing that $M_1^{\mathrm{in}} < \infty$ alone does not ensure convergence of
the triangular double sum in Lemma 2.2: for the multiplicative kernel $\Lambda_{i,j} = ij$ and
$\omega_i^{\mathrm{in}} = i^{-5/2}$, we have $M_1^{\mathrm{in}} = \sum_{i=1}^\infty i^{-3/2} <
\infty$, whereas the weighted triangular flux majorant
$\sum_{i \ge j \ge 1} i\,\Lambda_{i,j}\,\omega_i^{\mathrm{in}}\,\omega_j^{\mathrm{in}}$
diverges. -/
theorem not_summable_triangular_flux_of_finiteMass :
    let Λ : ℕ+ → ℕ+ → ℝ := fun i j ↦ ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)
    let ωIn : ℕ+ → ℝ := fun i ↦ ((i : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
    FiniteMass ωIn ∧
      ¬Summable (fun p : TriangularPair ↦
        ((p.1.1 : ℕ) : ℝ) * Λ p.1.1 p.1.2 * ωIn p.1.1 * ωIn p.1.2) := by
  intro Λ ωIn
  refine ⟨?_, ?_⟩
  · rw [finiteMass_iff]
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      refine h1.congr fun n ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    have hcomp := hnat.comp_injective PNat.coe_injective
    refine hcomp.congr fun i ↦ ?_
    dsimp only [Function.comp_apply, ωIn]
    have hi : (0 : ℝ) < (i : ℕ) := by exact_mod_cast i.pos
    calc ((i : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        = ((i : ℕ) : ℝ) ^ ((1 : ℝ) + -(5 / 2 : ℝ)) := by norm_num
      _ = ((i : ℕ) : ℝ) ^ (1 : ℝ) * ((i : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := Real.rpow_add hi _ _
      _ = ((i : ℕ) : ℝ) * ((i : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [Real.rpow_one]
  · intro hsum
    let embed : ℕ+ → TriangularPair := fun i ↦ ⟨(i, 1), one_le⟩
    have hinj : Function.Injective embed := fun i j h ↦ by
      have hv := congrArg (fun p : TriangularPair ↦ p.1.1) h
      exact hv
    have hsub : Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hcomp := hsum.comp_injective hinj
      refine hcomp.congr fun i ↦ ?_
      dsimp only [Function.comp_apply, embed, Λ, ωIn]
      have hi : (0 : ℝ) < (i : ℕ) := by exact_mod_cast i.pos
      simp only [PNat.val_ofNat, Nat.cast_one, Real.one_rpow, mul_one]
      calc ((i : ℕ) : ℝ) * ((i : ℕ) : ℝ) * ((i : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
          = ((i : ℕ) : ℝ) ^ (2 : ℝ) * ((i : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
              rw [Real.rpow_two]; ring
        _ = ((i : ℕ) : ℝ) ^ ((2 : ℝ) + -(5 / 2 : ℝ)) := (Real.rpow_add hi _ _).symm
        _ = ((i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
      have hsucc : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
        have hcomp := hsub.comp_injective (fun a b h ↦ Nat.succPNat_inj.mp h)
        refine hcomp.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        have hval : ((Nat.succPNat k : ℕ+) : ℕ) = k + 1 := rfl
        rw [hval, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
      rw [← summable_nat_add_iff 1]
      exact hsucc
    have hgt : (1 : ℝ) < 1 / 2 := Real.summable_nat_rpow_inv.mp hnat
    norm_num at hgt

end Papers.arxiv_2607_26167
