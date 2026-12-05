module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2608_25151.InformationBounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sion

/-!
# Minimax Characterization, Spin-Reversal Gauges, Nonlinear Rescaling, and Single-Coordinate Copies

This module formalizes the remaining analytical results from Stuart Hadfield, *"No Free Compression
in Quantum Relaxations for Optimization"* (`arXiv:2608.25151`):

* **Sion minimax characterization** (Main text Eq. (13), Supplemental Material §SVIII Eq.
(S31)–(S32)):
  $\delta_x(\mathbf{A}) = \min_{w \in \mathcal{P}_m} \lambda_{\max}(\sum_i w_i x_i A_i)$ and
  $\Delta(\mathbf{A}) = \min_x \min_{w \in \mathcal{P}_m} \lambda_{\max}(\sum_i w_i x_i A_i)$,
  with saddle-point attainment over the compact convex sets of density matrices and simplex weights.
* **Spin-reversal gauge family** (Main text p. 3, Supplemental Material §SV): gauge-induced
  bijection of unique Ising optima across $\{\pm 1\}^m$ preserving graph, absolute couplings, and
  spectrum, forcing any fixed robust observable family to obey Eq. (14).
* **Nonlinear decoders and rescaling** (Main text Eq. (15)–(17), Supplemental Material §SVI):
  threshold bounds for arbitrary odd monotone decoders $f_\alpha$, specialized to $\tanh(\alpha t)$
  with $\alpha \ge \mathrm{atanh}(c) \sqrt{m / (2 \ln 2 \cdot n)}$ generally and
  $\alpha \ge \mathrm{atanh}(c) \cot(\pi / (4n))$ for the complete quadratic-Majorana family.
* **Single-coordinate promise problem** (Main text p. 4, Supplemental Material §SVII Eq.
(S28)–(S29)):
  exact $N$-copy root fidelity $F(\sigma_+^{\otimes N}, \sigma_-^{\otimes N}) = (1 - \eta^2)^{N/2}$,
  Fuchs–van de Graaf + Holevo–Helstrom lower bound $N \ge (2p - 1)^2 / \eta^2$ (hence
  $N \ge (2p - 1)^2 \cot^2(\pi / (4n)) \ge (2p - 1)^2 n^2$ for worst-case Majorana targets), and
  matching direct-measurement Hoeffding/Chernoff upper bound $\exp(-N\eta^2/2)$.
* **Concrete non-degenerate witnesses**: explicit instantiations on the $2$-qubit Jordan–Wigner
  Majorana system `jordanWignerMajorana 2`.

## Main definitions

* `probSimplex`: probability simplex
  $\mathcal{P}_m = \{w \in \mathbb{R}_{\ge 0}^m : \sum_i w_i = 1\}$.
* `largestEigenvalue`: largest eigenvalue $\lambda_{\max}(H)$ of a Hermitian matrix on a nonempty
  finite index set.
* `isingEnergy`, `spinFlip`, `isingGaugeEnergy`: Ising objective and spin-reversal gauge family.
* `atanh`: inverse hyperbolic tangent $\frac{1}{2}\ln\frac{1+c}{1-c}$.
* `promiseState`: commuting single-coordinate promise states $\sigma_\pm = (I \pm \eta A) / D$.

## Main results

* `sion_minimax_targetMargin`, `sion_minimax_universalMargin`: Eq. (13), Eq. (S31)–(S32).
* `isingGauge_uniqueOpt`, `isingGauge_fixedFamily_margin_bound`: §SV gauge bijection and margin
  bound.
* `nonlinear_decoder_threshold_bound_general`, `nonlinear_decoder_threshold_bound_majorana`,
  `tanh_rescaling_bound_general`, `tanh_rescaling_bound_majorana`: §SVI, Eq. (15)–(17).
* `rootFidelity_kronPow_promiseState`, `single_coordinate_copy_lower_bound`,
  `majorana_single_coordinate_copy_lower_bound`, `direct_measurement_majority_error_le`: §SVII,
  Eq. (S28)–(S29).
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Probability simplex, density matrix compactness, and Sion minimax (Eq. (13), §SVIII) -/

/-- The probability simplex $\mathcal{P}_m = \{ w \in \mathbb{R}_{\ge 0}^m : \sum_i w_i = 1 \}$. -/
def probSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  { w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin m, w i = 1 }

theorem mem_probSimplex_iff {m : ℕ} {w : Fin m → ℝ} :
    w ∈ probSimplex m ↔ (∀ i, 0 ≤ w i) ∧ ∑ i : Fin m, w i = 1 := Iff.rfl

/-- The set of density matrices on $\mathbb{C}^\iota$. -/
def densityMatrixSet (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  { ρ | IsDensityMatrix ρ }

theorem mem_densityMatrixSet_iff {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} :
    ρ ∈ densityMatrixSet ι ↔ IsDensityMatrix ρ := Iff.rfl

private theorem probSimplex_nonempty {m : ℕ} (hm : 1 ≤ m) : (probSimplex m).Nonempty := by
  let w : Fin m → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
  refine ⟨w, fun i => by dsimp [w]; split_ifs <;> norm_num, ?_⟩
  simp [w]

private theorem probSimplex_convex (m : ℕ) : Convex ℝ (probSimplex m) := by
  intro w1 hw1 w2 hw2 a b ha hb hab
  rw [mem_probSimplex_iff] at hw1 hw2 ⊢
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hw1.1 i)) (mul_nonneg hb (hw2.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw1.2, hw2.2, mul_one, hab]

private theorem probSimplex_isCompact (m : ℕ) : IsCompact (probSimplex m) := by
  have hclosed : IsClosed (probSimplex m) := by
    have h1 : IsClosed { w : Fin m → ℝ | ∀ i, 0 ≤ w i } := by
      have hset : { w : Fin m → ℝ | ∀ i, 0 ≤ w i } =
          ⋂ i : Fin m, { w : Fin m → ℝ | 0 ≤ w i } := by
        ext w; simp
      rw [hset]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { w : Fin m → ℝ | ∑ i : Fin m, w i = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : probSimplex m ⊆ Metric.closedBall (0 : Fin m → ℝ) 1 := by
    intro w hw
    rw [mem_probSimplex_iff] at hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
    calc
      w i ≤ ∑ j : Fin m, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2
  exact (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset hclosed hsub

private theorem densityMatrixSet_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    (densityMatrixSet ι).Nonempty := by
  classical
  let ρ0 : Matrix ι ι ℂ := ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)
  refine ⟨ρ0, ?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsm : ρ0 = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [ρ0, Complex.real_smul]
    rw [hsm]
    exact Matrix.PosSemidef.one.smul hpos
  · simp only [ρ0, trace_smul, trace_one, smul_eq_mul]
    have hne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact inv_mul_cancel₀ hne

private theorem densityMatrixSet_convex (ι : Type*) [Fintype ι] :
    Convex ℝ (densityMatrixSet ι) := by
  intro ρ1 hρ1 ρ2 hρ2 a b ha hb hab
  rw [mem_densityMatrixSet_iff] at hρ1 hρ2 ⊢
  refine ⟨(hρ1.posSemidef.smul ha).add (hρ2.posSemidef.smul hb), ?_⟩
  simp only [trace_add, trace_smul, hρ1.trace_eq_one, hρ2.trace_eq_one, Complex.real_smul, mul_one]
  exact_mod_cast hab

private theorem densityMatrix_entry_norm_le_one {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i j : ι) : ‖ρ i j‖ ≤ 1 := by
  classical
  have hdiag_nn : ∀ k : ι, 0 ≤ (ρ k k).re := fun k => by
    have h := hρ.posSemidef.diag_nonneg (i := k)
    exact (Complex.nonneg_iff.mp h).1
  have hdiag_le : ∀ k : ι, (ρ k k).re ≤ 1 := fun k => by
    have htr : ∑ r : ι, (ρ r r).re = 1 := by
      have h := congrArg Complex.re hρ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
    calc
      (ρ k k).re ≤ ∑ r : ι, (ρ r r).re :=
        Finset.single_le_sum (fun r _ => hdiag_nn r) (Finset.mem_univ k)
      _ = 1 := htr
  by_cases hij : i = j
  · subst hij
    have him : (ρ i i).im = 0 :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).2.symm
    have hnorm : ‖ρ i i‖ = (ρ i i).re := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
        Real.sqrt_sq (hdiag_nn i)]
    rw [hnorm]; exact hdiag_le i
  · -- Evaluate `0 ≤ Re ⟨v, ρ v⟩` on `v = e_i - ζ e_j` with `|ζ| = 1`, `ζ * ρ i j = ‖ρ i j‖`.
    by_cases h0 : ρ i j = 0
    · simp [h0]
    · let ζ : ℂ := star (ρ i j) / (‖ρ i j‖ : ℂ)
      have hζ_mul : ζ * ρ i j = (‖ρ i j‖ : ℂ) := by
        dsimp only [ζ]
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, sq, Complex.ofReal_mul]
        have hne : (‖ρ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        exact mul_div_cancel_right₀ _ hne
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp only [ζ]
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      let v : ι → ℂ := Pi.single i (1 : ℂ) - Pi.single j ζ
      have hquad := hρ.posSemidef.dotProduct_mulVec_nonneg v
      have hre : 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re := (Complex.nonneg_iff.mp hquad).1
      have hji : ρ j i = star (ρ i j) := by
        have h := congrFun (congrFun hρ.posSemidef.isHermitian.eq j) i
        simpa [conjTranspose_apply] using h.symm
      have hexp : star v ⬝ᵥ ρ *ᵥ v = ρ i i - (‖ρ i j‖ : ℂ) - (‖ρ i j‖ : ℂ) + ρ j j := by
        have hmul_v : ρ *ᵥ v = (fun r => ρ r i - ρ r j * ζ) := by
          ext r
          simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        rw [hmul_v]
        have hdot : star v ⬝ᵥ (fun r => ρ r i - ρ r j * ζ) =
            (ρ i i - ρ i j * ζ) - star ζ * (ρ j i - ρ j j * ζ) := by
          simp only [dotProduct, Pi.star_apply, v, Pi.sub_apply, star_sub, sub_mul,
            Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Pi.single_eq_of_ne hki]
            · intro h; exact absurd (Finset.mem_univ i) h
          · rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
            · intro h; exact absurd (Finset.mem_univ j) h
        rw [hdot, hji]
        have h1 : ρ i j * ζ = (‖ρ i j‖ : ℂ) := by rw [mul_comm, hζ_mul]
        have h2 : star ζ * star (ρ i j) = (‖ρ i j‖ : ℂ) := by
          have := congrArg star hζ_mul
          simpa [star_mul, mul_comm, Complex.star_def] using this
        have h3 : star ζ * (ρ j j * ζ) = ρ j j := by
          have hzz : star ζ * ζ = 1 := by
            rw [Complex.star_def, Complex.conj_mul', hζ_norm]; norm_num
          calc
            star ζ * (ρ j j * ζ) = (star ζ * ζ) * ρ j j := by ring
            _ = ρ j j := by rw [hzz, one_mul]
        rw [h1, mul_sub, h2, h3]
        ring
      rw [hexp] at hre
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre
      linarith [hdiag_le i, hdiag_le j]

private theorem continuous_matrix_entry {ι : Type*} (i j : ι) :
    Continuous (fun ρ : Matrix ι ι ℂ => ρ i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem densityMatrixSet_isCompact (ι : Type*) [Fintype ι] :
    IsCompact (densityMatrixSet ι) := by
  have hclosed : IsClosed (densityMatrixSet ι) := by
    have h1 : IsClosed { ρ : Matrix ι ι ℂ | ρᴴ = ρ } := by
      have hconj : Continuous (fun ρ : Matrix ι ι ℂ => ρᴴ) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hfn : (fun ρ : Matrix ι ι ℂ => ρᴴ i j) =
            (starRingEnd ℂ) ∘ (fun ρ : Matrix ι ι ℂ => ρ j i) := by
          ext ρ; simp [conjTranspose_apply]
        rw [hfn]
        exact Complex.continuous_conj.comp (continuous_matrix_entry j i)
      exact isClosed_eq hconj continuous_id
    have h2 : IsClosed { ρ : Matrix ι ι ℂ | ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ ρ *ᵥ v } := by
      have hset : { ρ : Matrix ι ι ℂ | ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ ρ *ᵥ v } =
          ⋂ v : ι → ℂ, { ρ : Matrix ι ι ℂ | 0 ≤ star v ⬝ᵥ ρ *ᵥ v } := by
        ext ρ; simp
      rw [hset]
      refine isClosed_iInter fun v => ?_
      have hcont : Continuous (fun ρ : Matrix ι ι ℂ => star v ⬝ᵥ ρ *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec]
        refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
        refine continuous_finsetSum _ fun j _ =>
          (continuous_matrix_entry i j).mul continuous_const
      have hre : IsClosed { ρ : Matrix ι ι ℂ | 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re } :=
        isClosed_le continuous_const (Complex.continuous_re.comp hcont)
      have him : IsClosed { ρ : Matrix ι ι ℂ | (star v ⬝ᵥ ρ *ᵥ v).im = 0 } :=
        isClosed_eq (Complex.continuous_im.comp hcont) continuous_const
      convert hre.inter him using 1
      ext ρ
      simp [Complex.nonneg_iff, eq_comm]
    have h3 : IsClosed { ρ : Matrix ι ι ℂ | ρ.trace = 1 } := by
      have hcont : Continuous (fun ρ : Matrix ι ι ℂ => ρ.trace) := by
        simp only [Matrix.trace, Matrix.diag]
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact isClosed_eq hcont continuous_const
    have heq : densityMatrixSet ι =
        ({ ρ : Matrix ι ι ℂ | ρᴴ = ρ } ∩
         { ρ : Matrix ι ι ℂ | ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ ρ *ᵥ v }) ∩
        { ρ : Matrix ι ι ℂ | ρ.trace = 1 } := by
      ext ρ
      simp only [densityMatrixSet, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨⟨h.posSemidef.isHermitian.eq, h.posSemidef.dotProduct_mulVec_nonneg⟩,
          h.trace_eq_one⟩
      · rintro ⟨⟨hherm, hquad⟩, htr⟩
        exact ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm hquad, htr⟩
    rw [heq]
    exact (h1.inter h2).inter h3
  have hsub : densityMatrixSet ι ⊆
      Set.pi Set.univ fun _ : ι =>
        Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1 := by
    intro ρ hρ i _ j _
    rw [mem_densityMatrixSet_iff] at hρ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact densityMatrix_entry_norm_le_one hρ i j
  have hcomp : IsCompact
      (Set.pi Set.univ fun _ : ι =>
        Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  exact hcomp.of_isClosed_subset hclosed hsub

/-- Largest eigenvalue $\lambda_{\max}(H)$ of a Hermitian matrix $H$ on a nonempty finite index
type. -/
noncomputable def largestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Variational characterization of the largest eigenvalue of a Hermitian matrix:
$\mathrm{Tr}(\rho H) \le \lambda_{\max}(H)$ for all density matrices $\rho$, with equality
attained at a pure eigenstate. -/
theorem re_trace_mul_le_largestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (ρ * H).trace.re ≤ largestEigenvalue hH := by
  let lam := largestEigenvalue hH
  have hpsd : ((lam : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
    have hHerm : ((lam : ℂ) • (1 : Matrix ι ι ℂ) - H).IsHermitian := by
      have h1 : ((lam : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
          Complex.conj_ofReal]
      exact h1.sub hH
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    let b := hH.eigenvectorBasis
    have heig_lin : ∀ i : ι, H.toEuclideanLin (b i) = (hH.eigenvalues i : ℂ) • b i := fun i => by
      ext k
      exact congrFun (hH.mulVec_eigenvectorBasis i) k
    have hrepr : ∀ i : ι, inner ℂ (b i) vE = b.repr vE i := fun i =>
      (b.repr_apply_apply vE i).symm
    have hvE_eq : vE = ∑ i : ι, b.repr vE i • b i := by
      simpa [hrepr] using (b.sum_repr' vE).symm
    have hinner : star v ⬝ᵥ ((lam : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ v =
        ∑ i : ι, ((lam - hH.eigenvalues i : ℝ) : ℂ) * ((‖b.repr vE i‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : ((lam : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ v = (lam : ℂ) • v - H *ᵥ v := by
        ext k; simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hsub, dotProduct_sub, dotProduct_smul]
      have hv_norm : star v ⬝ᵥ v = ∑ i : ι, ((‖b.repr vE i‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : inner ℂ vE vE = star v ⬝ᵥ v :=
          (EuclideanSpace.inner_eq_star_dotProduct vE vE).trans (dotProduct_comm _ _)
        have h2 : inner ℂ vE vE = (‖vE‖ ^ 2 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        have h3 : ‖vE‖ ^ 2 = ∑ i : ι, ‖b.repr vE i‖ ^ 2 := by
          rw [← b.repr.norm_map vE, EuclideanSpace.norm_sq_eq]
        rw [← h1, h2, ← Complex.ofReal_pow, h3]; push_cast; rfl
      have hv_H : star v ⬝ᵥ H *ᵥ v =
          ∑ i : ι, (hH.eigenvalues i : ℂ) * ((‖b.repr vE i‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : inner ℂ vE (H.toEuclideanLin vE) = star v ⬝ᵥ H *ᵥ v :=
          (EuclideanSpace.inner_eq_star_dotProduct vE (H.toEuclideanLin vE)).trans
            (dotProduct_comm _ _)
        rw [← h1]
        conv_lhs => rw [hvE_eq]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [map_smul, heig_lin i, inner_smul_left, inner_smul_right, inner_smul_right,
            (orthonormal_iff_ite.mp b.orthonormal) i i]
          simp only [↓reduceIte, mul_one]
          have hmul : (starRingEnd ℂ) (b.repr vE i) * b.repr vE i =
              ((‖b.repr vE i‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc
            (starRingEnd ℂ) (b.repr vE i) * (b.repr vE i * (hH.eigenvalues i : ℂ))
              = (hH.eigenvalues i : ℂ) * ((starRingEnd ℂ) (b.repr vE i) * b.repr vE i) := by ring
            _ = (hH.eigenvalues i : ℂ) * ((‖b.repr vE i‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
        · intro j _ hji
          rw [map_smul, heig_lin j, inner_smul_left, inner_smul_right, inner_smul_right,
            (orthonormal_iff_ite.mp b.orthonormal) i j]
          simp only [hji.symm, ↓reduceIte, mul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [hv_norm, hv_H, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hinner, Complex.nonneg_iff]
    constructor
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (sub_nonneg.mpr (Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)))
        (sq_nonneg _)
    · rw [Complex.im_sum]
      symm
      exact Finset.sum_eq_zero fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_im]
  have htr_nn := (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hpsd)).1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, hρ.trace_eq_one,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at htr_nn
  linarith

theorem exists_densityMatrix_re_trace_mul_eq_largestEigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ (ρ * H).trace.re = largestEigenvalue hH := by
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  let ψ : EuclideanSpace ℂ ι := hH.eigenvectorBasis i0
  have hψ_norm : ‖ψ‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
  refine ⟨pureState ψ, isDensityMatrix_pureState hψ_norm, ?_⟩
  have htr : (pureState ψ * H).trace = (hH.eigenvalues i0 : ℂ) := by
    have hmul : (pureState ψ * H).trace = star ψ.ofLp ⬝ᵥ (H *ᵥ ψ.ofLp) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply,
        Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have heig : H *ᵥ ψ.ofLp = (hH.eigenvalues i0 : ℂ) • ψ.ofLp :=
      hH.mulVec_eigenvectorBasis i0
    rw [hmul, heig, dotProduct_smul, smul_eq_mul]
    have hself : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
      have h1 : inner ℂ ψ ψ = star ψ.ofLp ⬝ᵥ ψ.ofLp :=
        (EuclideanSpace.inner_eq_star_dotProduct ψ ψ).trans (dotProduct_comm _ _)
      rw [← h1, inner_self_eq_norm_sq_to_K, hψ_norm]; norm_num
    rw [hself, mul_one]
  rw [htr, Complex.ofReal_re, ← hi0]; rfl

/-- Helper: weighted signed observable Hamiltonian $H_{w,x} = \sum_i w_i x_i A_i$ is Hermitian. -/
theorem weightedObservable_isHermitian {m : ℕ} {ι : Type*}
    {A : Fin m → Matrix ι ι ℂ} (hAherm : ∀ i, (A i).IsHermitian)
    (x : Fin m → Bool) (w : Fin m → ℝ) :
    (∑ i : Fin m, ((w i * signVal (x i) : ℝ) : ℂ) • A i).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hAherm i).eq]

/-- **Sion minimax characterization of target margin** (Main text Eq. (13), Supplemental Material
§SVIII Eq. (S31)): for every target sign pattern $x$ and Hermitian observable family $\mathbf{A}$
on a nonempty finite-dimensional space, the target margin $\delta_x(\mathbf{A})$ is attained by a
density matrix $\rho^\star$ and equals the minimum over simplex weights $w \in \mathcal{P}_m$ of
$\lambda_{\max}(\sum_i w_i x_i A_i)$ (also attained at an optimal dual certificate $w^\star$). -/
theorem sion_minimax_targetMargin {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Fin m → Matrix ι ι ℂ) (hAherm : ∀ i, (A i).IsHermitian) (x : Fin m → Bool) :
    (∃ ρstar : Matrix ι ι ℂ, IsDensityMatrix ρstar ∧
      genericStateMargin hm A x ρstar = genericTargetMargin hm A x) ∧
    (∃ wstar ∈ probSimplex m,
      largestEigenvalue (weightedObservable_isHermitian hAherm x wstar) =
        genericTargetMargin hm A x ∧
      ∀ w ∈ probSimplex m,
        genericTargetMargin hm A x ≤
          largestEigenvalue (weightedObservable_isHermitian hAherm x w)) := by
  let f : (Fin m → ℝ) → Matrix ι ι ℂ → ℝ := fun w ρ =>
    ∑ i : Fin m, w i * (signVal (x i) * (ρ * A i).trace.re)
  have hf_w_cont : ∀ ρ, Continuous (fun w : Fin m → ℝ => f w ρ) := fun ρ =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hf_ρ_cont : ∀ w, Continuous (fun ρ : Matrix ι ι ℂ => f w ρ) := fun w => by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul ?_)
    have htr : Continuous (fun ρ : Matrix ι ι ℂ => (ρ * A i).trace) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ =>
        (continuous_matrix_entry r s).mul continuous_const
    exact Complex.continuous_re.comp htr
  have hf_convex : ∀ ρ ∈ densityMatrixSet ι, ConvexOn ℝ (probSimplex m) (fun w => f w ρ) := by
    intro ρ _
    refine ⟨probSimplex_convex m, fun w1 _ w2 _ a b _ _ _ => ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    exact le_of_eq (by
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring)
  have hf_concave : ∀ w ∈ probSimplex m, ConcaveOn ℝ (densityMatrixSet ι) (fun ρ => f w ρ) := by
    intro w _
    refine ⟨densityMatrixSet_convex ι, fun ρ1 _ ρ2 _ a b _ _ _ => ?_⟩
    have hlin : ∀ i : Fin m,
        (((a • ρ1 + b • ρ2) * A i).trace.re) =
          a * (ρ1 * A i).trace.re + b * (ρ2 * A i).trace.re := fun i => by
      simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
        Complex.smul_re, smul_eq_mul]
    simp only [f, hlin, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  obtain ⟨wstar, hwstar, ρstar, hρstar, hsaddle⟩ := Sion.exists_isSaddlePointOn
    (probSimplex_nonempty hm) (probSimplex_convex m) (probSimplex_isCompact m)
    (fun ρ _ => (hf_w_cont ρ).lowerSemicontinuous.lowerSemicontinuousOn (probSimplex m))
    (fun ρ hρ => (hf_convex ρ hρ).quasiconvexOn)
    (densityMatrixSet_convex ι) (densityMatrixSet_nonempty ι) (densityMatrixSet_isCompact ι)
    (fun w _ => (hf_ρ_cont w).upperSemicontinuous.upperSemicontinuousOn (densityMatrixSet ι))
    (fun w hw => (hf_concave w hw).quasiconcaveOn)
  -- Key identity: `f w ρ = (ρ * H_{w,x}).trace.re` and `min_i (...) = inf_{w ∈ P_m} f w ρ`.
  have hf_eq_trace : ∀ (w : Fin m → ℝ) (ρ : Matrix ι ι ℂ),
      f w ρ = (ρ * ∑ i : Fin m, ((w i * signVal (x i) : ℝ) : ℂ) • A i).trace.re := by
    intro w ρ
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hmin_le_f : ∀ (w : Fin m → ℝ) (_hw : w ∈ probSimplex m) (ρ : Matrix ι ι ℂ),
      genericStateMargin hm A x ρ ≤ f w ρ := by
    intro w hw ρ
    rw [mem_probSimplex_iff] at hw
    calc
      genericStateMargin hm A x ρ
        = (∑ i : Fin m, w i) * genericStateMargin hm A x ρ := by rw [hw.2, one_mul]
      _ = ∑ i : Fin m, w i * genericStateMargin hm A x ρ := Finset.sum_mul ..
      _ ≤ ∑ i : Fin m, w i * (signVal (x i) * (ρ * A i).trace.re) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hw.1 i)
  have hle_min_of_forall_w : ∀ (ρ : Matrix ι ι ℂ) (r : ℝ),
      (∀ w ∈ probSimplex m, r ≤ f w ρ) → r ≤ genericStateMargin hm A x ρ := by
    intro ρ r hr
    refine Finset.le_inf' _ _ fun i _ => ?_
    let ei : Fin m → ℝ := fun j => if j = i then 1 else 0
    have hei : ei ∈ probSimplex m := ⟨fun j => by dsimp [ei]; split_ifs <;> norm_num, by simp [ei]⟩
    have hval : f ei ρ = signVal (x i) * (ρ * A i).trace.re := by
      simp [f, ei]
    rw [← hval]
    exact hr ei hei
  -- Saddle point yields `genericStateMargin hm A x ρstar = f wstar ρstar = genericTargetMargin`.
  have hmargin_ρstar : genericStateMargin hm A x ρstar = f wstar ρstar := by
    apply le_antisymm
    · exact hmin_le_f wstar hwstar ρstar
    · exact hle_min_of_forall_w ρstar (f wstar ρstar) fun w hw => hsaddle w hw ρstar hρstar
  have hmargin_le : ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ →
      genericStateMargin hm A x ρ ≤ f wstar ρstar := fun ρ hρ =>
    le_trans (hmin_le_f wstar hwstar ρ) (hsaddle wstar hwstar ρ hρ)
  have htarget_eq : genericTargetMargin hm A x = f wstar ρstar := by
    apply le_antisymm
    · refine csSup_le ⟨f wstar ρstar, ρstar, hρstar, hmargin_ρstar.symm⟩ ?_
      rintro r ⟨ρ, hρ, rfl⟩
      exact hmargin_le ρ hρ
    · have hbdd : BddAbove { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
          r = genericStateMargin hm A x ρ } :=
        ⟨f wstar ρstar, by rintro r ⟨ρ, hρ, rfl⟩; exact hmargin_le ρ hρ⟩
      rw [← hmargin_ρstar]
      exact le_csSup hbdd ⟨ρstar, hρstar, rfl⟩
  refine ⟨⟨ρstar, hρstar, hmargin_ρstar.trans htarget_eq.symm⟩, wstar, hwstar, ?_, ?_⟩
  · rw [htarget_eq]
    apply le_antisymm
    · obtain ⟨ρ0, hρ0, hρ0_eq⟩ := exists_densityMatrix_re_trace_mul_eq_largestEigenvalue
        (weightedObservable_isHermitian hAherm x wstar)
      rw [← hρ0_eq, ← hf_eq_trace wstar ρ0]
      exact hsaddle wstar hwstar ρ0 hρ0
    · rw [hf_eq_trace wstar ρstar]
      exact re_trace_mul_le_largestEigenvalue (weightedObservable_isHermitian hAherm x wstar) hρstar
  · intro w hw
    rw [htarget_eq]
    calc
      f wstar ρstar ≤ f w ρstar := hsaddle w hw ρstar hρstar
      _ = (ρstar * ∑ i : Fin m, ((w i * signVal (x i) : ℝ) : ℂ) • A i).trace.re :=
            hf_eq_trace w ρstar
      _ ≤ largestEigenvalue (weightedObservable_isHermitian hAherm x w) :=
            re_trace_mul_le_largestEigenvalue (weightedObservable_isHermitian hAherm x w) hρstar

/-- **Sion minimax characterization of universal margin** (Supplemental Material Eq. (S32)):
$\Delta(\mathbf{A}) = \min_x \min_{w \in \mathcal{P}_m} \lambda_{\max}(\sum_i w_i x_i A_i)$. -/
theorem sion_minimax_universalMargin {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Fin m → Matrix ι ι ℂ) (hAherm : ∀ i, (A i).IsHermitian) :
    (∀ (x : Fin m → Bool) (w : Fin m → ℝ), w ∈ probSimplex m →
      genericUniversalMargin hm A ≤
        largestEigenvalue (weightedObservable_isHermitian hAherm x w)) ∧
    (∃ (xstar : Fin m → Bool) (wstar : Fin m → ℝ), wstar ∈ probSimplex m ∧
      largestEigenvalue (weightedObservable_isHermitian hAherm xstar wstar) =
        genericUniversalMargin hm A) := by
  constructor
  · intro x w hw
    have h1 : genericUniversalMargin hm A ≤ genericTargetMargin hm A x :=
      Finset.inf'_le _ (Finset.mem_univ x)
    obtain ⟨_, _, _, _, hle⟩ := sion_minimax_targetMargin hm A hAherm x
    exact le_trans h1 (hle w hw)
  · obtain ⟨xstar, _, hxstar⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (genericTargetMargin hm A)
    obtain ⟨_, wstar, hwstar, heq, _⟩ := sion_minimax_targetMargin hm A hAherm xstar
    exact ⟨xstar, wstar, hwstar, heq.trans hxstar.symm⟩

/-! ### Spin-reversal gauge family (§SV) -/

/-- Ising objective $C(x) = \sum_{i < j} J_{ij} x_i x_j + \sum_i h_i x_i$ on $x \in \{\pm 1\}^m$. -/
@[expose] def isingEnergy {m : ℕ} (J : UpperPair m → ℝ) (h : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  (∑ p : UpperPair m, J p * (signVal (x p.1.1) * signVal (x p.1.2))) +
    ∑ i : Fin m, h i * signVal (x i)

/-- Componentwise spin-reversal $s \odot x$ on $\{\pm 1\}^m$ (represented via `xor` on `Bool`). -/
@[expose] def spinFlip {m : ℕ} (s x : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (s i) (x i)

theorem signVal_xor (a b : Bool) : signVal (xor a b) = signVal a * signVal b := by
  cases a <;> cases b <;> norm_num [signVal_false, signVal_true]

theorem spinFlip_involutive {m : ℕ} (s x : Fin m → Bool) : spinFlip s (spinFlip s x) = x := by
  ext i; simp only [spinFlip]; cases s i <;> cases x i <;> rfl

theorem spinFlip_comm {m : ℕ} (s x : Fin m → Bool) : spinFlip s x = spinFlip x s := by
  ext i; simp only [spinFlip]; cases s i <;> cases x i <;> rfl

/-- Spin-reversal gauge-transformed Ising objective $C_s(x) = C(s \odot x)$ (§SV). -/
@[expose] def isingGaugeEnergy {m : ℕ} (J : UpperPair m → ℝ) (h : Fin m → ℝ)
    (s x : Fin m → Bool) : ℝ :=
  isingEnergy J h (spinFlip s x)

/-- Gauge transformation preserves the interaction graph, absolute couplings, and energy spectrum:
$C_s(x)$ is an Ising objective with $J^{(s)}_{ij} = s_i s_j J_{ij}$ and $h^{(s)}_i = s_i h_i$. -/
theorem isingGaugeEnergy_eq_reweighted {m : ℕ} (J : UpperPair m → ℝ) (h : Fin m → ℝ)
    (s x : Fin m → Bool) :
    isingGaugeEnergy J h s x =
      isingEnergy (fun p => signVal (s p.1.1) * signVal (s p.1.2) * J p)
        (fun i => signVal (s i) * h i) x ∧
    (∀ p, |signVal (s p.1.1) * signVal (s p.1.2) * J p| = |J p|) ∧
    (∀ i, |signVal (s i) * h i| = |h i|) := by
  refine ⟨?_, fun p => ?_, fun i => ?_⟩
  · simp only [isingGaugeEnergy, isingEnergy, spinFlip, signVal_xor]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => by ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  · rw [abs_mul, abs_mul, abs_signVal, abs_signVal, one_mul, one_mul]
  · rw [abs_mul, abs_signVal, one_mul]

/-- Unique-optimum bijection under spin-reversal gauges (§SV): if $x^\star$ is the unique
maximizer of $C$, then $s \odot x^\star$ is the unique maximizer of $C_s$, and
$s \mapsto s \odot x^\star$ is a bijection of $\{\pm 1\}^m$. -/
theorem isingGauge_uniqueOpt {m : ℕ} {J : UpperPair m → ℝ} {h : Fin m → ℝ}
    {xstar : Fin m → Bool} (hopt : ∀ x, x ≠ xstar → isingEnergy J h x < isingEnergy J h xstar) :
    (∀ s x, x ≠ spinFlip s xstar →
      isingGaugeEnergy J h s x < isingGaugeEnergy J h s (spinFlip s xstar)) ∧
    Function.Bijective (fun s : Fin m → Bool => spinFlip s xstar) := by
  constructor
  · intro s x hx
    simp only [isingGaugeEnergy, spinFlip_involutive]
    refine hopt (spinFlip s x) ?_
    intro heq
    apply hx
    have h1 := congrArg (spinFlip s) heq
    rwa [spinFlip_involutive] at h1
  · refine ⟨fun s1 s2 heq => ?_, fun y => ⟨spinFlip y xstar, ?_⟩⟩
    · have h1 := congrArg (fun t => spinFlip t xstar) heq
      simpa only [spinFlip_comm _ xstar, spinFlip_involutive] using h1
    · dsimp only
      rw [spinFlip_comm y xstar, spinFlip_comm _ xstar, spinFlip_involutive]

/-- **Optimization consequence of spin-reversal gauges** (Main text p. 3, Supplemental Material
§SV): if an Ising objective $C$ has unique optimum $x^\star$, and a fixed binary observable family
$\mathbf{A}$ on $n$ qubits encodes an optimizer $x_s^\star$ of every spin-reversal gauge $C_s$
with pointwise margin at least $\delta \ge 0$, then it satisfies Eq. (14). -/
theorem isingGauge_fixedFamily_margin_bound {n m : ℕ}
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1)
    {J : UpperPair m → ℝ} {h : Fin m → ℝ} {xstar : Fin m → Bool}
    (hopt : ∀ x, x ≠ xstar → isingEnergy J h x < isingEnergy J h xstar)
    {xopt : (Fin m → Bool) → (Fin m → Bool)}
    (hxopt : ∀ s x, isingGaugeEnergy J h s x ≤ isingGaugeEnergy J h s (xopt s))
    {ρ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ s, IsDensityMatrix (ρ s)) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hmargin : ∀ s i, δ ≤ signVal (xopt s i) * (ρ s * A i).trace.re) :
    ((m : ℝ) * (1 - binEntropyBits ((1 + δ) / 2)) ≤ (n : ℝ)) ∧
    (1 ≤ m → δ ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ))) := by
  have hxopt_eq : ∀ s, xopt s = spinFlip s xstar := by
    intro s
    by_contra hne
    have hlt := (isingGauge_uniqueOpt hopt).1 s (xopt s) hne
    linarith [hxopt s (spinFlip s xstar)]
  let σ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun y => ρ (spinFlip y xstar)
  have hσ : ∀ y, IsDensityMatrix (σ y) := fun y => hρ (spinFlip y xstar)
  have hσ_margin : ∀ y i, δ ≤ signVal (y i) * (σ y * A i).trace.re := by
    intro y i
    have hflip : spinFlip (spinFlip y xstar) xstar = y := by
      rw [spinFlip_comm y xstar, spinFlip_comm _ xstar, spinFlip_involutive]
    have hm := hmargin (spinFlip y xstar) i
    rwa [hxopt_eq (spinFlip y xstar), hflip] at hm
  exact generic_margin_bound_of_encoding A hAherm hAsq hσ hδ_nn hσ_margin

/-! ### Nonlinear decoders and $\tanh$ rescaling bounds (§SVI, Eq. (15)–(17)) -/

/-- Inverse hyperbolic tangent $\mathrm{atanh}(c) = \frac{1}{2}\ln\frac{1 + c}{1 - c}$. -/
@[expose] noncomputable def atanh (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + c) / (1 - c))

theorem atanh_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < atanh c := by
  have hgt : 1 < (1 + c) / (1 - c) := by
    rw [one_lt_div (by linarith)]; linarith
  exact mul_pos (by norm_num) (Real.log_pos hgt)

theorem tanh_atanh {c : ℝ} (hc_neg : -1 < c) (hc_pos : c < 1) : Real.tanh (atanh c) = c := by
  have h1 : (0 : ℝ) < 1 + c := by linarith
  have h2 : (0 : ℝ) < 1 - c := by linarith
  have hratio : (0 : ℝ) < (1 + c) / (1 - c) := div_pos h1 h2
  have hexp : Real.exp (2 * atanh c) = (1 + c) / (1 - c) := by
    have h2a : 2 * atanh c = Real.log ((1 + c) / (1 - c)) := by dsimp [atanh]; ring
    rw [h2a, Real.exp_log hratio]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp (atanh c) ≠ 0 := (Real.exp_pos _).ne'
  have hmul_num : (Real.exp (atanh c) - Real.exp (-atanh c)) * Real.exp (atanh c) =
      Real.exp (2 * atanh c) - 1 := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, two_mul]
  have hmul_den : (Real.exp (atanh c) + Real.exp (-atanh c)) * Real.exp (atanh c) =
      Real.exp (2 * atanh c) + 1 := by
    rw [add_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, two_mul]
  have hdiv :
      ((Real.exp (atanh c) - Real.exp (-atanh c)) / 2) /
        ((Real.exp (atanh c) + Real.exp (-atanh c)) / 2) =
      (Real.exp (2 * atanh c) - 1) / (Real.exp (2 * atanh c) + 1) := by
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← hmul_num, ← hmul_den, mul_div_mul_right _ _ hpos]
  rw [hdiv, hexp]
  field_simp [h2.ne']
  ring

theorem tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    Real.sinh_eq, Real.cosh_eq]
  rw [div_div_div_cancel_right₀ (by norm_num), div_div_div_cancel_right₀ (by norm_num)]
  have hda : 0 < Real.exp a + Real.exp (-a) := by positivity
  have hdb : 0 < Real.exp b + Real.exp (-b) := by positivity
  rw [div_lt_div_iff₀ hda hdb]
  have hlt : Real.exp a * Real.exp (-b) < Real.exp b * Real.exp (-a) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  have he1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

theorem tanh_neg (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
    neg_div]

/-- **General odd monotone nonlinear-decoder threshold bound** (Supplemental Material §SVI):
if $f : \mathbb{R} \to \mathbb{R}$ is odd and monotone, $r > 0$ satisfies $t < r \implies f(t) < c$,
and $x_i f(\mathrm{Tr}(\rho_x A_i)) \ge c$ for all $x, i$, then $r$ is a universal raw margin and
obeys Eq. (14). -/
theorem nonlinear_decoder_threshold_bound_general {n m : ℕ}
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1)
    {ρ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    {f : ℝ → ℝ} (hf_odd : ∀ t, f (-t) = -f t)
    {c r : ℝ} (hr_nn : 0 ≤ r) (hthresh : ∀ t, t < r → f t < c)
    (hdec : ∀ x i, c ≤ signVal (x i) * f ((ρ x * A i).trace.re)) :
    ((m : ℝ) * (1 - binEntropyBits ((1 + r) / 2)) ≤ (n : ℝ)) ∧
    (1 ≤ m → r ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ))) := by
  have hmargin : ∀ x i, r ≤ signVal (x i) * (ρ x * A i).trace.re := by
    intro x i
    by_contra hlt
    push Not at hlt
    have hf_sign : f (signVal (x i) * (ρ x * A i).trace.re) =
        signVal (x i) * f ((ρ x * A i).trace.re) := by
      cases x i <;> simp [hf_odd]
    have hlt' := hthresh _ hlt
    rw [hf_sign] at hlt'
    linarith [hdec x i]
  exact generic_margin_bound_of_encoding A hAherm hAsq hρ hr_nn hmargin

/-- **General odd monotone nonlinear-decoder bound for the complete Majorana family** (§SVI):
under the same threshold condition on the complete quadratic-Majorana family,
$r \le \tan(\pi / (4n))$. -/
theorem nonlinear_decoder_threshold_bound_majorana {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι)
    {ρ : (UpperPair (2 * n) → Bool) → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    {f : ℝ → ℝ} (hf_odd : ∀ t, f (-t) = -f t)
    {c r : ℝ} (hthresh : ∀ t, t < r → f t < c)
    (hdec : ∀ x p, c ≤ signVal (x p) * f ((ρ x * γ.quadOp p.1.1 p.1.2).trace.re)) :
    r ≤ Real.tan (Real.pi / (4 * (n : ℝ))) := by
  have hmargin : ∀ p : UpperPair (2 * n),
      r ≤ signVal (transitivePattern (2 * n) p) *
        (ρ (transitivePattern (2 * n)) * γ.quadOp p.1.1 p.1.2).trace.re := by
    intro p
    by_contra hlt
    push Not at hlt
    have hf_sign : f (signVal (transitivePattern (2 * n) p) *
          (ρ (transitivePattern (2 * n)) * γ.quadOp p.1.1 p.1.2).trace.re) =
        signVal (transitivePattern (2 * n) p) *
          f ((ρ (transitivePattern (2 * n)) * γ.quadOp p.1.1 p.1.2).trace.re) := by
      cases transitivePattern (2 * n) p <;> simp [hf_odd]
    have hlt' := hthresh _ hlt
    rw [hf_sign] at hlt'
    linarith [hdec (transitivePattern (2 * n)) p]
  have hstate : r ≤ majoranaStateMargin hn γ (transitivePattern (2 * n))
      (ρ (transitivePattern (2 * n))) :=
    Finset.le_inf' _ _ fun p _ => hmargin p
  have hbdd : BddAbove { t : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      t = majoranaStateMargin hn γ (transitivePattern (2 * n)) σ } := by
    refine ⟨1, ?_⟩
    rintro t ⟨σ, hσ, rfl⟩
    let p0 : UpperPair (2 * n) :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; norm_num⟩
    calc
      majoranaStateMargin hn γ (transitivePattern (2 * n)) σ
        ≤ signVal (transitivePattern (2 * n) p0) * (σ * γ.quadOp p0.1.1 p0.1.2).trace.re :=
            Finset.inf'_le _ (Finset.mem_univ p0)
      _ ≤ |signVal (transitivePattern (2 * n) p0) * (σ * γ.quadOp p0.1.1 p0.1.2).trace.re| :=
            le_abs_self _
      _ = |(σ * γ.quadOp p0.1.1 p0.1.2).trace.re| := by rw [abs_mul, abs_signVal, one_mul]
      _ ≤ 1 := abs_re_trace_mul_le_one_of_binary hσ
            (γ.quadOp_isHermitian (ne_of_lt p0.2)) (γ.quadOp_mul_self (ne_of_lt p0.2))
  have hle_target : r ≤ majoranaTargetMargin hn γ (transitivePattern (2 * n)) :=
    le_trans hstate (le_csSup hbdd ⟨ρ (transitivePattern (2 * n)), hρ _, rfl⟩)
  exact le_trans hle_target (majoranaTargetMargin_transitive_le hn γ)

/-- **General $\tanh$ rescaling lower bound** (Main text Eq. (16)):
if $x_i \tanh(\alpha \mathrm{Tr}(\rho_x A_i)) \ge c \in (0, 1)$ for all $x, i$ with $\alpha > 0$
and $n, m \ge 1$, then $\alpha \ge \mathrm{atanh}(c) \sqrt{m / (2 \ln 2 \cdot n)}$. -/
theorem tanh_rescaling_bound_general {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1)
    {ρ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc1 : c < 1)
    (hdec : ∀ x i, c ≤ signVal (x i) * Real.tanh (α * (ρ x * A i).trace.re)) :
    atanh c * Real.sqrt ((m : ℝ) / (2 * Real.log 2 * (n : ℝ))) ≤ α := by
  have hat_pos : 0 < atanh c := atanh_pos hc0 hc1
  have hr_le := (nonlinear_decoder_threshold_bound_general A hAherm hAsq hρ
    (f := fun t => Real.tanh (α * t)) (fun t => by rw [mul_neg, tanh_neg])
    (r := atanh c / α) (by positivity)
    (fun t ht => by
      have h1 : α * t < atanh c := (lt_div_iff₀' hα).mp ht
      have h2 := tanh_strictMono h1
      rwa [tanh_atanh (by linarith) hc1] at h2)
    hdec).2 hm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)) := by positivity
  have hinv_sqrt : Real.sqrt ((m : ℝ) / (2 * Real.log 2 * (n : ℝ))) =
      (Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hinv_sqrt]
  have h1 : atanh c ≤ α * Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)) :=
    (div_le_iff₀' hα).mp hr_le
  calc
    atanh c * (Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)))⁻¹
      ≤ (α * Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ))) *
          (Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hsqrt_pos).le
    _ = α := mul_inv_cancel_right₀ hsqrt_pos.ne' α

/-- **Majorana $\tanh$ rescaling lower bound** (Main text Eq. (17)):
for the complete quadratic-Majorana family on $n \ge 1$ modes, if
$x_{ab} \tanh(\alpha \mathrm{Tr}(\rho_x A_{ab})) \ge c \in (0, 1)$ for all $x, a < b$, then
$\alpha \ge \mathrm{atanh}(c) \cot(\pi / (4n))$. -/
theorem tanh_rescaling_bound_majorana {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι)
    {ρ : (UpperPair (2 * n) → Bool) → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc1 : c < 1)
    (hdec : ∀ x p, c ≤ signVal (x p) * Real.tanh (α * (ρ x * γ.quadOp p.1.1 p.1.2).trace.re)) :
    atanh c * Real.cot (Real.pi / (4 * (n : ℝ))) ≤ α := by
  have hr_le := nonlinear_decoder_threshold_bound_majorana hn γ hρ
    (f := fun t => Real.tanh (α * t)) (fun t => by rw [mul_neg, tanh_neg])
    (r := atanh c / α)
    (fun t ht => by
      have h1 : α * t < atanh c := (lt_div_iff₀' hα).mp ht
      have h2 := tanh_strictMono h1
      rwa [tanh_atanh (by linarith) hc1] at h2)
    hdec
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (4 * (n : ℝ)) := by positivity
  have hθ_lt : Real.pi / (4 * (n : ℝ)) < Real.pi / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (Real.pi / (4 * (n : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  rw [← Real.tan_inv_eq_cot]
  have h1 : atanh c ≤ α * Real.tan (Real.pi / (4 * (n : ℝ))) := (div_le_iff₀' hα).mp hr_le
  calc
    atanh c * (Real.tan (Real.pi / (4 * (n : ℝ))))⁻¹
      ≤ (α * Real.tan (Real.pi / (4 * (n : ℝ)))) * (Real.tan (Real.pi / (4 * (n : ℝ))))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_pos.mpr htan_pos).le
    _ = α := mul_inv_cancel_right₀ htan_pos.ne' α

/-! ### Single-coordinate promise problem (§SVII, Eq. (S28)–(S29)) -/

/-- Commuting binary-observable promise states $\sigma_\pm = (I \pm \eta A) / D$ (Eq. (S28),
`false ↦ +η`, `true ↦ -η`). -/
@[expose] noncomputable def promiseState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (η : ℝ) (b : Bool) : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + ((signVal b * η : ℝ) : ℂ) • A)

private theorem posSemidef_one_add_smul_binary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1) {t : ℝ} (ht : |t| ≤ 1) :
    ((1 : Matrix ι ι ℂ) + (t : ℂ) • A).PosSemidef := by
  have h1 : 0 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have h2 : 0 ≤ 1 - t := by linarith [(abs_le.mp ht).2]
  let a : ℝ := (Real.sqrt (1 + t) + Real.sqrt (1 - t)) / 2
  let b : ℝ := (Real.sqrt (1 + t) - Real.sqrt (1 - t)) / 2
  let R : Matrix ι ι ℂ := (a : ℂ) • (1 : Matrix ι ι ℂ) + (b : ℂ) • A
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, hA.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hR_sq : Rᴴ * R = (1 : Matrix ι ι ℂ) + (t : ℂ) • A := by
    rw [hR_herm.eq]
    simp only [R, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hA2]
    have ha2b2 : (a : ℂ) * a + (b : ℂ) * b = 1 := by
      have hr : a * a + b * b = 1 := by
        dsimp only [a, b]; nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
      exact_mod_cast hr
    have h2ab : (a : ℂ) * b + (b : ℂ) * a = (t : ℂ) := by
      have hr : a * b + b * a = t := by
        dsimp only [a, b]; nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
      exact_mod_cast hr
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix ι ι ℂ) x y * ha2b2 + A x y * h2ab
  rw [← hR_sq]
  exact Matrix.posSemidef_conjTranspose_mul_self R

theorem isDensityMatrix_promiseState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1) (hAtr : A.trace = 0)
    {η : ℝ} (hη : |η| ≤ 1) (b : Bool) : IsDensityMatrix (promiseState A η b) := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsm : promiseState A η b =
        ((Fintype.card ι : ℝ)⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + ((signVal b * η : ℝ) : ℂ) • A) := by
      ext i j; simp [promiseState, Complex.real_smul]; ring
    rw [hsm]
    refine (posSemidef_one_add_smul_binary hA hA2 ?_).smul hpos
    rwa [abs_mul, abs_signVal, one_mul]
  · simp only [promiseState, trace_smul, trace_add, trace_one, hAtr, smul_eq_mul, mul_zero,
      add_zero]
    exact inv_mul_cancel₀ hcard

theorem re_trace_mul_promiseState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA2 : A * A = 1) (hAtr : A.trace = 0) (η : ℝ) (b : Bool) :
    (promiseState A η b * A).trace.re = signVal b * η := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr : (promiseState A η b * A).trace = ((signVal b * η : ℝ) : ℂ) := by
    simp only [promiseState, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hA2, trace_smul,
      trace_add, hAtr, trace_one, zero_add, smul_eq_mul]
    rw [mul_left_comm, inv_mul_cancel₀ hcard, mul_one]
  rw [htr, Complex.ofReal_re]

private theorem kronPow_mul {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) : ∀ N : ℕ, kronPow A N * kronPow B N = kronPow (A * B) N
  | 0 => by
      ext x y
      simp only [Matrix.mul_apply, kronPow_apply, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one]
      simp [Finset.sum_const]
  | N + 1 => by
      have hih := kronPow_mul A B N
      let e : ι × (Fin N → ι) ≃ (Fin (N + 1) → ι) := Fin.consEquiv (fun _ => ι)
      ext x y
      rw [Matrix.mul_apply]
      rw [← e.sum_comp (fun z => kronPow A (N + 1) x z * kronPow B (N + 1) z y)]
      simp only [Fintype.sum_prod_type, kronPow_apply, Fin.prod_univ_succ, e,
        Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      have hfactor :
          ∑ a : ι, ∑ r : Fin N → ι,
              (A (x 0) a * ∏ k : Fin N, A (x k.succ) (r k)) *
                (B a (y 0) * ∏ k : Fin N, B (r k) (y k.succ)) =
            (∑ a : ι, A (x 0) a * B a (y 0)) *
              ∑ r : Fin N → ι,
                (∏ k : Fin N, A (x k.succ) (r k)) * (∏ k : Fin N, B (r k) (y k.succ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hfactor]
      congr 1
      have h2 := congrFun (congrFun hih (fun k => x k.succ)) (fun k => y k.succ)
      simpa [Matrix.mul_apply, kronPow_apply] using h2

private theorem posSemidef_kronPow {ι : Type*}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∀ N : ℕ, (kronPow A N).PosSemidef
  | 0 => by
      classical
      have hone : kronPow A 0 = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
        ext x y
        have hxy : x = y := funext fun k => Fin.elim0 k
        subst hxy; simp [kronPow_apply]
      rw [hone]; exact Matrix.PosSemidef.one
  | N + 1 => by
      have hih := posSemidef_kronPow hA N
      let e : ι × (Fin N → ι) ≃ (Fin (N + 1) → ι) := Fin.consEquiv (fun _ => ι)
      have hsub : kronPow A (N + 1) = (A ⊗ₖ kronPow A N).submatrix e.symm e.symm := by
        ext x y
        simp only [kronPow_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Fin.prod_univ_succ]
        rfl
      rw [hsub]
      exact (hA.kronecker hih).submatrix e.symm

/-- **Exact $N$-copy root fidelity of the commuting promise states** (Supplemental Material
Eq. (S28)): $F(\sigma_+^{\otimes N}, \sigma_-^{\otimes N}) = (1 - \eta^2)^{N/2}$. -/
theorem rootFidelity_kronPow_promiseState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (N : ℕ) :
    rootFidelity (kronPow (promiseState A η false) N) (kronPow (promiseState A η true) N) =
      (Real.sqrt (1 - η ^ 2)) ^ N := by
  have hD_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h1p : 0 ≤ 1 + η := by linarith
  have h1m : 0 ≤ 1 - η := by linarith
  let sD : ℝ := Real.sqrt (Fintype.card ι : ℝ)
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
  let a : ℝ := (Real.sqrt (1 + η) + Real.sqrt (1 - η)) / (2 * sD)
  let b : ℝ := (Real.sqrt (1 + η) - Real.sqrt (1 - η)) / (2 * sD)
  let Rp : Matrix ι ι ℂ := (a : ℂ) • (1 : Matrix ι ι ℂ) + (b : ℂ) • A
  let Rm : Matrix ι ι ℂ := (a : ℂ) • (1 : Matrix ι ι ℂ) - (b : ℂ) • A
  have ha_ge : |b| ≤ a := by
    have hsp : 0 ≤ Real.sqrt (1 + η) := Real.sqrt_nonneg _
    have hsm : 0 ≤ Real.sqrt (1 - η) := Real.sqrt_nonneg _
    have hsub : Real.sqrt (1 - η) ≤ Real.sqrt (1 + η) := Real.sqrt_le_sqrt (by linarith)
    have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.mpr hsub) (by positivity)
    rw [abs_of_nonneg hb_nn]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have ha_pos : 0 < a := by
    have h1 : 0 < Real.sqrt (1 + η) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 ≤ Real.sqrt (1 - η) := Real.sqrt_nonneg _
    exact div_pos (by linarith) (by positivity)
  have hRp_psd : Rp.PosSemidef := by
    have hsm : Rp = a • ((1 : Matrix ι ι ℂ) + ((b / a : ℝ) : ℂ) • A) := by
      ext i j; simp only [Rp, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
      push_cast; field_simp [ha_pos.ne']
    rw [hsm]
    refine (posSemidef_one_add_smul_binary hA hA2 ?_).smul ha_pos.le
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact ha_ge
  have hRm_psd : Rm.PosSemidef := by
    have hsm : Rm = a • ((1 : Matrix ι ι ℂ) + ((-(b / a) : ℝ) : ℂ) • A) := by
      ext i j; simp only [Rm, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast; field_simp [ha_pos.ne']; ring
    rw [hsm]
    refine (posSemidef_one_add_smul_binary hA hA2 ?_).smul ha_pos.le
    rw [abs_neg, abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact ha_ge
  have hRp_sq : Rp * Rp = promiseState A η false := by
    have ha2b2 : a * a + b * b = (Fintype.card ι : ℝ)⁻¹ := by
      dsimp only [a, b]
      have hs : sD ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hD_pos.le
      have hsp : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt h1p
      have hsm : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt h1m
      field_simp [hsD_pos.ne', hD_pos.ne']
      nlinarith
    have h2ab : 2 * a * b = η * (Fintype.card ι : ℝ)⁻¹ := by
      dsimp only [a, b]
      have hs : sD ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hD_pos.le
      have hsp : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt h1p
      have hsm : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt h1m
      field_simp [hsD_pos.ne', hD_pos.ne']
      nlinarith
    simp only [Rp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, hA2, promiseState, signVal_false, one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hc1 : (a : ℂ) * a + (b : ℂ) * b = (Fintype.card ι : ℂ)⁻¹ := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv] using
        congrArg Complex.ofReal ha2b2
    have hc2 : (a : ℂ) * b + (b : ℂ) * a = (η : ℂ) * (Fintype.card ι : ℂ)⁻¹ := by
      have : a * b + b * a = η * (Fintype.card ι : ℝ)⁻¹ := by linarith
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv] using
        congrArg Complex.ofReal this
    linear_combination (1 : Matrix ι ι ℂ) i j * hc1 + A i j * hc2
  have hRm_sq : Rm * Rm = promiseState A η true := by
    have ha2b2 : a * a + b * b = (Fintype.card ι : ℝ)⁻¹ := by
      dsimp only [a, b]
      have hs : sD ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hD_pos.le
      have hsp : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt h1p
      have hsm : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt h1m
      field_simp [hsD_pos.ne', hD_pos.ne']
      nlinarith
    have h2ab : 2 * a * b = η * (Fintype.card ι : ℝ)⁻¹ := by
      dsimp only [a, b]
      have hs : sD ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hD_pos.le
      have hsp : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt h1p
      have hsm : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt h1m
      field_simp [hsD_pos.ne', hD_pos.ne']
      nlinarith
    simp only [Rm, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hA2, promiseState, signVal_true, neg_one_mul, Complex.ofReal_neg]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hc1 : (a : ℂ) * a + (b : ℂ) * b = (Fintype.card ι : ℂ)⁻¹ := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv] using
        congrArg Complex.ofReal ha2b2
    have hc2 : (a : ℂ) * b + (b : ℂ) * a = (η : ℂ) * (Fintype.card ι : ℂ)⁻¹ := by
      have : a * b + b * a = η * (Fintype.card ι : ℝ)⁻¹ := by linarith
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv] using
        congrArg Complex.ofReal this
    linear_combination (1 : Matrix ι ι ℂ) i j * hc1 - A i j * hc2
  have hRpRm : Rp * Rm =
    ((Real.sqrt (1 - η ^ 2) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hdiff : a * a - b * b = Real.sqrt (1 - η ^ 2) / (Fintype.card ι : ℝ) := by
      dsimp only [a, b]
      have hs : sD ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hD_pos.le
      have hprod : Real.sqrt (1 + η) * Real.sqrt (1 - η) = Real.sqrt (1 - η ^ 2) := by
        rw [← Real.sqrt_mul h1p]; congr 1; ring
      field_simp [hsD_pos.ne', hD_pos.ne']
      nlinarith
    simp only [Rp, Rm, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hc : (a : ℂ) * a - (b : ℂ) * b =
      ((Real.sqrt (1 - η ^ 2) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hdiff
    linear_combination (1 : Matrix ι ι ℂ) i j * hc
  -- Identify `CFC.sqrt` of both `N`-copy tensor powers.
  have hsqrt_p : CFC.sqrt (kronPow (promiseState A η false) N) = kronPow Rp N :=
    CFC.sqrt_unique (by rw [kronPow_mul, hRp_sq]) (posSemidef_kronPow hRp_psd N).nonneg
  have hsqrt_m : CFC.sqrt (kronPow (promiseState A η true) N) = kronPow Rm N :=
    CFC.sqrt_unique (by rw [kronPow_mul, hRm_sq]) (posSemidef_kronPow hRm_psd N).nonneg
  have hprod_N : kronPow Rp N * kronPow Rm N =
      ((((Real.sqrt (1 - η ^ 2) / (Fintype.card ι : ℝ)) ^ N : ℝ) : ℂ)) •
        (1 : Matrix (Fin N → ι) (Fin N → ι) ℂ) := by
    rw [kronPow_mul, hRpRm]
    ext x y
    simp only [kronPow_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    · simp only [hxy, ↓reduceIte, mul_zero]
      have hex : ∃ k : Fin N, x k ≠ y k := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨k0, hk0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
  have htraceNorm_one : (1 : Matrix (Fin N → ι) (Fin N → ι) ℂ).traceNorm =
      (Fintype.card ι : ℝ) ^ N := by
    unfold Matrix.traceNorm
    have hsqrt1 : CFC.sqrt ((1 : Matrix (Fin N → ι) (Fin N → ι) ℂ)ᴴ * 1) = 1 :=
      CFC.sqrt_unique (by simp) Matrix.PosSemidef.one.nonneg
    rw [hsqrt1, Matrix.trace_one, Complex.natCast_re, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]
  rw [rootFidelity, hsqrt_p, hsqrt_m, hprod_N, Matrix.traceNorm_smul, htraceNorm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow]
  have hDN : (Fintype.card ι : ℝ) ^ N ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hDN

/-- **Single-coordinate copy complexity lower bound** (Supplemental Material §SVII):
for any traceless Hermitian binary observable $A$ ($A^2 = I$, $\mathrm{Tr}(A) = 0$) on a nonempty
finite-dimensional space, any bias $\eta \in (0, 1]$, and any collective POVM $M$ on $N$ copies
achieving average discrimination success probability at least $p \in (1/2, 1]$ between
$\sigma_\pm = (I \pm \eta A) / D$, we must have $N \ge (2p - 1)^2 / \eta^2$. -/
theorem single_coordinate_copy_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = 1) (hAtr : A.trace = 0)
    {η p : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hp0 : 1 / 2 < p)
    {N : ℕ} (M : POVM Bool (Fin N → ι))
    (hsucc : p ≤ (1 / 2 : ℝ) *
      (M.densityProb (kronPow (promiseState A η false) N) false +
       M.densityProb (kronPow (promiseState A η true) N) true)) :
    (2 * p - 1) ^ 2 / η ^ 2 ≤ (N : ℝ) := by
  have hρp := isDensityMatrix_kronPow (isDensityMatrix_promiseState hA hA2 hAtr
    (by rw [abs_of_pos hη0]; exact hη1) false) N
  have hρm := isDensityMatrix_kronPow (isDensityMatrix_promiseState hA hA2 hAtr
    (by rw [abs_of_pos hη0]; exact hη1) true) N
  have hhel := helstrom_success_le M hρp hρm
  have hfvdg := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρp hρm
  have hfid := rootFidelity_kronPow_promiseState hA hA2 hη0.le hη1 N
  have hfid_sq : rootFidelity (kronPow (promiseState A η false) N)
      (kronPow (promiseState A η true) N) ^ 2 = (1 - η ^ 2) ^ N := by
    rw [hfid, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by nlinarith)]
  rw [hfid_sq] at hfvdg
  have h2p : 2 * p - 1 ≤ Real.sqrt (1 - (1 - η ^ 2) ^ N) := by linarith
  have hsq : (2 * p - 1) ^ 2 ≤ 1 - (1 - η ^ 2) ^ N := by
    have hnn : 0 ≤ 1 - (1 - η ^ 2) ^ N := by
      have hle1 : (1 - η ^ 2) ^ N ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
      linarith
    calc
      (2 * p - 1) ^ 2 ≤ (Real.sqrt (1 - (1 - η ^ 2) ^ N)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (1 - (1 - η ^ 2) ^ N)]
      _ = 1 - (1 - η ^ 2) ^ N := Real.sq_sqrt hnn
  -- Bernoulli's inequality: `1 - N * t ≤ (1 - t) ^ N` for `t ∈ [0, 1]`.
  have hbern : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
    intro t ht0 ht1 k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 1 - ((k : ℝ) + 1) * t ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [mul_nonneg hk (sq_nonneg t)]
      linarith
  have hNη : 1 - (1 - η ^ 2) ^ N ≤ (N : ℝ) * η ^ 2 := by
    linarith [hbern (η ^ 2) (sq_nonneg η) (by nlinarith) N]
  rw [div_le_iff₀ (sq_pos_of_pos hη0)]
  linarith

/-- Elementary inequality $n \le \cot(\pi / (4n))$ for every $n \ge 1$. -/
theorem nat_le_cot_pi_div_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ Real.cot (Real.pi / (4 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (4 * (n : ℝ)) := by positivity
  have hθ_lt : Real.pi / (4 * (n : ℝ)) < Real.pi / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (Real.pi / (4 * (n : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  have htan_le : Real.tan (Real.pi / (4 * (n : ℝ))) ≤ (n : ℝ)⁻¹ := by
    simpa [one_div] using (tan_pi_div_four_mul_bounds hn).2
  rw [← Real.tan_inv_eq_cot]
  calc
    (n : ℝ) = ((n : ℝ)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (Real.tan (Real.pi / (4 * (n : ℝ))))⁻¹ := inv_anti₀ htan_pos htan_le

/-- **Worst-case Majorana single-coordinate copy lower bound** (Supplemental Material Eq. (S29)):
at the exact worst-case Majorana margin $\eta = \tan(\pi / (4n))$, discriminating the sign of any
quadratic Majorana observable $A_{ab}$ with success probability $p > 1/2$ requires
$N \ge (2p - 1)^2 \cot^2(\pi / (4n)) \ge (2p - 1)^2 n^2$ copies. -/
theorem majorana_single_coordinate_copy_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι) {a b : Fin (2 * n)} (hab : a ≠ b)
    {p : ℝ} (hp0 : 1 / 2 < p)
    {N : ℕ} (M : POVM Bool (Fin N → ι))
    (hsucc : p ≤ (1 / 2 : ℝ) *
      (M.densityProb (kronPow
          (promiseState (γ.quadOp a b) (Real.tan (Real.pi / (4 * (n : ℝ)))) false) N) false +
       M.densityProb (kronPow
          (promiseState (γ.quadOp a b) (Real.tan (Real.pi / (4 * (n : ℝ)))) true) N) true)) :
    (2 * p - 1) ^ 2 * (Real.cot (Real.pi / (4 * (n : ℝ)))) ^ 2 ≤ (N : ℝ) ∧
    (2 * p - 1) ^ 2 * (n : ℝ) ^ 2 ≤ (N : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (4 * (n : ℝ)) := by positivity
  have hθ_le : Real.pi / (4 * (n : ℝ)) ≤ Real.pi / 4 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hθ_lt : Real.pi / (4 * (n : ℝ)) < Real.pi / 2 := by linarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (Real.pi / (4 * (n : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  have htan_le1 : Real.tan (Real.pi / (4 * (n : ℝ))) ≤ 1 :=
    le_trans (tan_pi_div_four_mul_bounds hn).2
      (div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity))
  -- Every `γ.quadOp a b` ($a \ne b$) is traceless: `γ_a (i γ_a γ_b) γ_a = -i γ_a γ_b`.
  have htr0 : (γ.quadOp a b).trace = 0 := by
    have hanti := γ.op_mul_quadOp_anticomm_left hab
    have htr : (γ.quadOp a b).trace = -(γ.quadOp a b).trace := by
      calc
        (γ.quadOp a b).trace = (γ.quadOp a b * (γ.op a * γ.op a)).trace := by
            rw [γ.mul_self a, Matrix.mul_one]
        _ = (γ.op a * (γ.quadOp a b * γ.op a)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (γ.op a * -(γ.op a * γ.quadOp a b)).trace := by
            rw [neg_eq_iff_eq_neg.mp hanti.symm]
        _ = -(γ.quadOp a b).trace := by
            rw [mul_neg, ← Matrix.mul_assoc, γ.mul_self a, Matrix.one_mul, Matrix.trace_neg]
    have h2 : (2 : ℂ) * (γ.quadOp a b).trace = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hlb := single_coordinate_copy_lower_bound (γ.quadOp_isHermitian hab) (γ.quadOp_mul_self hab)
    htr0 htan_pos htan_le1 hp0 M hsucc
  rw [div_eq_mul_inv, ← inv_pow, Real.tan_inv_eq_cot] at hlb
  refine ⟨hlb, ?_⟩
  have hcot := nat_le_cot_pi_div_four_mul hn
  have hsq : (n : ℝ) ^ 2 ≤ (Real.cot (Real.pi / (4 * (n : ℝ)))) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (2 * p - 1)]

/-- **Matching direct-measurement Hoeffding/Chernoff upper bound** (Supplemental Material §SVII):
measuring a binary observable with expectation $\mu \in [\eta, 1]$ independently on $N$ copies and
taking the majority sign errs with probability at most $\exp(-N \eta^2 / 2)$. -/
theorem direct_measurement_majority_error_le {N : ℕ} {μ η : ℝ}
    (hη0 : 0 < η) (hημ : η ≤ μ) (hμ1 : μ ≤ 1) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin N → Bool => (∑ k : Fin N, signVal (s k)) ≤ 0),
      ∏ k : Fin N, (1 + signVal (s k) * μ) / 2) ≤ Real.exp (-(N : ℝ) * η ^ 2 / 2) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  by_cases hμ_eq : μ = 1
  · subst hμ_eq
    have hzero :
        ∑ s ∈ Finset.univ.filter (fun s : Fin N → Bool => (∑ k : Fin N, signVal (s k)) ≤ 0),
          ∏ k : Fin N, (1 + signVal (s k) * 1) / 2 = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hle := (Finset.mem_filter.mp hs).2
      have hex : ∃ k : Fin N, s k = true := by
        by_contra hall; push Not at hall
        have hpos : (∑ k : Fin N, signVal (s k)) = (N : ℝ) := by
          have : ∀ k, signVal (s k) = 1 := fun k => by
            cases hsk : s k
            · rfl
            · exact absurd hsk (hall k)
          simp [this]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        linarith
      obtain ⟨k0, hk0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
    exact le_trans (le_of_eq hzero) (Real.exp_pos _).le
  · have hμ_lt : μ < 1 := lt_of_le_of_ne hμ1 hμ_eq
    have h1p : 0 < 1 + μ := by linarith
    have h1m : 0 < 1 - μ := by linarith
    let r : ℝ := Real.sqrt ((1 + μ) / (1 - μ))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos h1p h1m)
    let t : ℝ := Real.log r
    have ht_pos : 0 < t := by
      apply Real.log_pos
      have hgt : 1 < (1 + μ) / (1 - μ) := by rw [one_lt_div h1m]; linarith
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((1 + μ) / (1 - μ)) := Real.sqrt_lt_sqrt zero_le_one hgt
    have hterm_nn : ∀ s : Fin N → Bool, 0 ≤ ∏ k : Fin N, (1 + signVal (s k) * μ) / 2 := fun s =>
      Finset.prod_nonneg fun k _ => by cases s k <;> simp <;> linarith
    have hmarkov :
        (∑ s ∈ Finset.univ.filter (fun s : Fin N → Bool => (∑ k : Fin N, signVal (s k)) ≤ 0),
          ∏ k : Fin N, (1 + signVal (s k) * μ) / 2) ≤
        ∑ s : Fin N → Bool,
          (∏ k : Fin N, (1 + signVal (s k) * μ) / 2) *
            Real.exp (-t * ∑ k : Fin N, signVal (s k)) := by
      calc
        ∑ s ∈ Finset.univ.filter (fun s : Fin N → Bool => (∑ k : Fin N, signVal (s k)) ≤ 0),
            ∏ k : Fin N, (1 + signVal (s k) * μ) / 2
          ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N → Bool => (∑ k : Fin N, signVal (s k)) ≤ 0),
              (∏ k : Fin N, (1 + signVal (s k) * μ) / 2) *
                Real.exp (-t * ∑ k : Fin N, signVal (s k)) := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hle := (Finset.mem_filter.mp hs).2
              have hexp1 : 1 ≤ Real.exp (-t * ∑ k : Fin N, signVal (s k)) :=
                Real.one_le_exp (by nlinarith)
              simpa using mul_le_mul_of_nonneg_left hexp1 (hterm_nn s)
        _ ≤ ∑ s : Fin N → Bool,
              (∏ k : Fin N, (1 + signVal (s k) * μ) / 2) *
                Real.exp (-t * ∑ k : Fin N, signVal (s k)) :=
              Finset.sum_le_univ_sum_of_nonneg fun s => mul_nonneg (hterm_nn s) (Real.exp_pos _).le
    have hfactor :
        ∑ s : Fin N → Bool,
            (∏ k : Fin N, (1 + signVal (s k) * μ) / 2) *
              Real.exp (-t * ∑ k : Fin N, signVal (s k)) =
          (Real.sqrt (1 - μ ^ 2)) ^ N := by
      have hrew : ∀ s : Fin N → Bool,
          (∏ k : Fin N, (1 + signVal (s k) * μ) / 2) *
            Real.exp (-t * ∑ k : Fin N, signVal (s k)) =
          ∏ k : Fin N, (((1 + signVal (s k) * μ) / 2) * Real.exp (-t * signVal (s k))) := by
        intro s
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) =>
        ((1 + signVal b * μ) / 2) * Real.exp (-t * signVal b))]
      have hone :
          ∑ b : Bool, ((1 + signVal b * μ) / 2) * Real.exp (-t * signVal b) =
            Real.sqrt (1 - μ ^ 2) := by
        rw [Fintype.sum_bool, signVal_true, signVal_false]
        have hexp_t : Real.exp t = r := Real.exp_log hr_pos
        have hexp_nt : Real.exp (-t) = r⁻¹ := by rw [Real.exp_neg, hexp_t]
        have h1 : (-t) * (-1) = t := by ring
        have h2 : (-t) * 1 = -t := by ring
        rw [h1, h2, hexp_t, hexp_nt, one_mul, neg_one_mul]
        have hr_sq : r ^ 2 = (1 + μ) / (1 - μ) := Real.sq_sqrt (div_pos h1p h1m).le
        have h1sq : (1 - μ) * r = Real.sqrt (1 - μ ^ 2) := by
          have hnn : 0 ≤ (1 - μ) * r := mul_nonneg h1m.le hr_pos.le
          have hsq : ((1 - μ) * r) ^ 2 = 1 - μ ^ 2 := by
            rw [mul_pow, hr_sq]; field_simp [h1m.ne']; ring
          rw [← Real.sqrt_sq hnn, hsq]
        have h2sq : (1 + μ) * r⁻¹ = Real.sqrt (1 - μ ^ 2) := by
          have hnn : 0 ≤ (1 + μ) * r⁻¹ := mul_nonneg h1p.le (inv_pos.mpr hr_pos).le
          have hsq : ((1 + μ) * r⁻¹) ^ 2 = 1 - μ ^ 2 := by
            rw [mul_pow, inv_pow, hr_sq]; field_simp [h1p.ne', h1m.ne']; ring
          rw [← Real.sqrt_sq hnn, hsq]
        linarith
      simp_rw [hone]; simp
    have hsqrt_le : Real.sqrt (1 - μ ^ 2) ≤ Real.exp (-(η ^ 2 / 2)) := by
      have h1 : 1 - μ ^ 2 ≤ 1 - η ^ 2 := by nlinarith
      have h2 : 1 - η ^ 2 ≤ Real.exp (-(η ^ 2)) := by
        have := Real.add_one_le_exp (-(η ^ 2)); linarith
      calc
        Real.sqrt (1 - μ ^ 2) ≤ Real.sqrt (Real.exp (-(η ^ 2))) :=
          Real.sqrt_le_sqrt (le_trans h1 h2)
        _ = Real.exp (-(η ^ 2 / 2)) := by
          rw [← Real.sqrt_sq (Real.exp_pos (-(η ^ 2 / 2))).le, ← Real.exp_nat_mul]
          congr 2; ring
    have hpow : (Real.sqrt (1 - μ ^ 2)) ^ N ≤ Real.exp (-(N : ℝ) * η ^ 2 / 2) := by
      calc
        (Real.sqrt (1 - μ ^ 2)) ^ N ≤ (Real.exp (-(η ^ 2 / 2))) ^ N :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le N
        _ = Real.exp (-(N : ℝ) * η ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    linarith

/-! ### Concrete non-degenerate joint-hypothesis witnesses on $2$ qubits -/

open scoped Matrix.Norms.L2Operator in
/-- Non-degenerate concrete instantiation of Proposition 1, Theorem 1, and Proposition 2 on the
concrete $2$-qubit Jordan–Wigner Majorana system (`jordanWignerMajorana 2`, Hilbert space
`Fin 2 → Bool` of dimension $4$, $m = 6$ quadratic observables):
$\Delta_{\mathrm{Maj}}(2) = \tan(\pi / 8) = \sqrt{2} - 1$ and the worst-case transitive pattern
is attained by a concrete fermionic Gaussian density matrix. -/
theorem concrete_two_qubit_majorana_witness :
    let γ := jordanWignerMajorana 2
    universalMajoranaMargin (by omega : 1 ≤ 2) γ = Real.sqrt 2 - 1 ∧
    (∃ σ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      IsFermionicGaussian γ σ ∧ IsDensityMatrix σ ∧
      ∀ p : UpperPair 4,
        (σ * γ.quadOp p.1.1 p.1.2).trace.re = Real.sqrt 2 - 1) := by
  intro γ
  have hthm := exact_majorana_margin (by omega : 1 ≤ 2) γ
  have hsmall := exact_majorana_margin_small.2.1
  have huniv : universalMajoranaMargin (by omega : 1 ≤ 2) γ = Real.sqrt 2 - 1 := by
    rw [hthm.1]
    simpa [show (4 : ℝ) * (2 : ℕ) = 8 by norm_num] using hsmall
  refine ⟨huniv, ?_⟩
  let Γstar : Matrix (Fin 4) (Fin 4) ℝ := (Real.sqrt 2 - 1) • transitiveTournament 4
  have hnorm_tr : ‖transitiveTournament 4‖ = Real.sqrt 2 + 1 := by
    rw [transitiveTournament_opNorm (by norm_num : 2 ≤ 4), ← Real.tan_inv_eq_cot]
    push_cast
    have htan : Real.tan (Real.pi / (2 * (4 : ℝ))) = Real.sqrt 2 - 1 := by
      simpa [show (2 : ℝ) * 4 = 4 * 2 by norm_num] using hsmall
    rw [htan]
    have hmul : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_eq_of_mul_eq_one_right hmul
  have hΓ_mem : Γstar ∈ covarianceBody 2 := by
    rw [mem_covarianceBody_iff]
    refine ⟨?_, ?_⟩
    · simp only [Γstar, transpose_smul, transitiveTournament_transpose, smul_neg]
    · rw [norm_smul, Real.norm_eq_abs, hnorm_tr]
      have hs2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [abs_of_nonneg (by linarith)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨σ, hσ_g, hσ_cov⟩ := exists_fermionicGaussian_covarianceMatrix_eq γ hΓ_mem
  refine ⟨σ, hσ_g, hσ_g.isDensityMatrix, fun p => ?_⟩
  have h := congrFun (congrFun hσ_cov p.1.1) p.1.2
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [covarianceMatrix_apply_of_ne γ σ hne] at h
  simp only [Γstar, Matrix.smul_apply, smul_eq_mul, transitiveTournament_apply_of_lt p.2,
    mul_one] at h
  exact h

end Papers.arxiv_2608_25151
