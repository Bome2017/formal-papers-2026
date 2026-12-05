module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12230.ChannelResolvability
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Classical-Quantum Channel Resolvability for i.i.d. Inputs (Theorem 4)

This module formalizes Section V-C of `arXiv:2601.12230v1`:

1. **Continuity of Holevo information on the probability simplex
   (`exists_delta_holevoInfo_le_add`)**:
   Using `Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le`
   (`TauCeti.Analysis.Matrix.Eigenvalues.Basic`) and uniform continuity of `Real.negMulLog` on
   `[0, 1]`, for any C-Q channel `W`, single-letter input distribution `p`, and $\eta > 0$,
   there exists $\delta > 0$ such that $I(T, W) \le I(p, W) + \eta$ whenever
   $\max_x |T(x) - p(x)| \le \delta$.
2. **Chebyshev type-concentration bound (`iid_type_tail_bound`)**:
   Using `sum_piProd_filter_ge_le` (`TypesAndChebyshev`), for an i.i.d. distribution $p^n$, the
   probability of drawing a sequence whose empirical type deviates by more than $\delta$ in any
   coordinate is at most $|\mathcal{X}| / (4 n \delta^2)$.
3. **Theorem 4 (`quantum_channel_resolvability_iid`)**:
   Applying `exists_typeMixtureCodebook_of_subset` to the $\delta$-typical type neighborhood
   around $p$ yields an MMWU codebook $\mathcal{C}_n$ of size $L_n \ge \exp(n(I(p, W) + \kappa))$
   satisfying $d_{\mathrm{tr}}(W_{p^n}, W_{\mathcal{C}_n}) \le \xi$ for sufficiently large $n$.

## Main declarations

- `Papers.arxiv_2601_12230.exists_delta_holevoInfo_le_add`
- `Papers.arxiv_2601_12230.iid_type_tail_bound`
- `Papers.arxiv_2601_12230.quantum_channel_resolvability_iid`

## Source correspondence

- Section V-C (Theorem 4).
-/

public section

noncomputable section

open Filter Matrix ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

section IIDInput

/-- Entrywise bound on a density matrix: every entry `ρ i j` satisfies `‖ρ i j‖ ≤ 1`. -/
private lemma entry_norm_le_one_of_isDensityMatrix {d : Type*} [Fintype d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (i j : d) : ‖ρ i j‖ ≤ 1 := by
  classical
  have hdiag_nn : ∀ k : d, 0 ≤ (ρ k k).re := fun k ↦ by
    have h := hρ.posSemidef.re_dotProduct_nonneg (Pi.single k 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hdiag_le : ∀ k : d, (ρ k k).re ≤ 1 := fun k ↦ by
    have htr : ∑ m : d, (ρ m m).re = 1 := by
      simpa [Matrix.trace, Matrix.diag] using hρ.re_trace
    calc (ρ k k).re ≤ ∑ m : d, (ρ m m).re :=
          Finset.single_le_sum (fun m _ ↦ hdiag_nn m) (Finset.mem_univ k)
      _ = 1 := htr
  by_cases hij : i = j
  · subst hij
    have him : (ρ i i).im = 0 :=
      Complex.conj_eq_iff_im.mp
        (by simpa only [RCLike.star_def] using hρ.isHermitian.apply i i)
    have hnorm : ‖ρ i i‖ = (ρ i i).re := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (hdiag_nn i)]
    linarith [hdiag_le i]
  by_cases h0 : ρ i j = 0
  · simp [h0]
  have hn_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr h0
  let u : ℂ := star (ρ i j) / (‖ρ i j‖ : ℂ)
  let v : d → ℂ := fun k ↦ (if k = i then 1 else 0) - (if k = j then u else 0)
  have hv_supp : ∀ k, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj ↦ by simp [v, hki, hkj]
  have hsum_pair : ∀ f : d → ℂ, (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k : d, f k = f i + f j := by
    intro f hf
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
    rw [hrest, add_zero]
  have hpsd := hρ.posSemidef.re_dotProduct_nonneg v
  have hquad :
      star v ⬝ᵥ ρ.mulVec v =
        ρ i i - u * ρ i j - star u * ρ j i + star u * u * ρ j j := by
    have houter :
        star v ⬝ᵥ ρ.mulVec v = star (v i) * ρ.mulVec v i + star (v j) * ρ.mulVec v j :=
      hsum_pair (fun k ↦ star (v k) * ρ.mulVec v k) fun k hki hkj ↦ by
        rw [hv_supp k hki hkj, star_zero, zero_mul]
    have hinner : ∀ x : d, ρ.mulVec v x = ρ x i * v i + ρ x j * v j := fun x ↦
      hsum_pair (fun y ↦ ρ x y * v y) fun y hyi hyj ↦ by rw [hv_supp y hyi hyj, mul_zero]
    rw [houter, hinner i, hinner j]
    have hvi : v i = 1 := by simp [v, hij]
    have hvj : v j = -u := by simp [v, Ne.symm hij]
    rw [hvi, hvj]
    simp only [star_one, star_neg]
    ring
  have hji : ρ j i = star (ρ i j) := (hρ.isHermitian.apply j i).symm
  have hn_ne : (‖ρ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have h1 : u * ρ i j = (‖ρ i j‖ : ℂ) := by
    dsimp only [u]
    rw [div_mul_eq_mul_div, mul_comm (star (ρ i j)), RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, sq]
    push_cast
    exact mul_div_cancel_right₀ _ hn_ne
  have h2 : star u * ρ j i = (‖ρ i j‖ : ℂ) := by
    calc star u * ρ j i = star (ρ i j * u) := by rw [star_mul, hji]
      _ = star (u * ρ i j) := by rw [mul_comm]
      _ = star ((‖ρ i j‖ : ℂ)) := by rw [h1]
      _ = (‖ρ i j‖ : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
  have h3 : star u * u = 1 := by
    dsimp only [u]
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
      starRingEnd_self_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
    push_cast
    exact div_self (mul_ne_zero hn_ne hn_ne)
  rw [hquad, h1, h2, h3, one_mul] at hpsd
  simp only [map_add, map_sub, RCLike.re_to_complex, Complex.ofReal_re] at hpsd
  linarith [hdiag_le i, hdiag_le j]

/-- **Upper semicontinuity / uniform continuity of Holevo information on the simplex**:
given a C-Q channel `W`, a distribution `p`, and `η > 0`, there exists `δ > 0` such that
`holevoInfo T W ≤ holevoInfo p W + η` whenever `IsProbDist T` and `∀ x, |T x - p x| ≤ δ`. -/
theorem exists_delta_holevoInfo_le_add {X d : Type*} [Fintype X]
    [Fintype d] [DecidableEq d]
    {W : X → Matrix d d ℂ} (hW : IsCQChannel W) {p : X → ℝ} (hp : IsProbDist p)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : X → ℝ}, IsProbDist T → (∀ x, |T x - p x| ≤ δ) →
      holevoInfo T W ≤ holevoInfo p W + η := by
  have hW' := isCQChannel_iff.mp hW
  rcases isEmpty_or_nonempty X with hX0 | hX0
  · refine ⟨1, zero_lt_one, fun {T} hT _ ↦ ?_⟩
    exfalso; exact hX0.false hT.nonempty.some
  rcases isEmpty_or_nonempty d with hd0 | hd0
  · refine ⟨1, zero_lt_one, fun {T} _ _ ↦ ?_⟩
    have h0 : ∀ q : X → ℝ, holevoInfo q W = 0 := fun q ↦ by
      simp [holevoInfo_def, condVonNeumannEntropy_def, vonNeumannEntropy_def]
    rw [h0 T, h0 p]; linarith
  have hunif : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  have hd_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif (η / (2 * (Fintype.card d : ℝ))) (by positivity)
  let logd_p1 : ℝ := Real.log (Fintype.card d) + 1
  have hlogd_pos : 0 < logd_p1 := by
    have : 0 ≤ Real.log (Fintype.card d) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    dsimp only [logd_p1]; linarith
  let δ : ℝ := min (δ₀ / (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ)))
    (η / (2 * (Fintype.card X : ℝ) * logd_p1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ_pos, fun {T} hT hclose ↦ ?_⟩
  have hWT_dm : (typeChannelOutput W T).IsDensityMatrix := by
    rw [typeChannelOutput_def]; exact isDensityMatrix_channelOutput hW hT
  have hWp_dm : (typeChannelOutput W p).IsDensityMatrix := by
    rw [typeChannelOutput_def]; exact isDensityMatrix_channelOutput hW hp
  have hentry_diff : ∀ i j : d, ‖(typeChannelOutput W T - typeChannelOutput W p) i j‖ ≤
      (Fintype.card X : ℝ) * δ := by
    intro i j
    rw [Matrix.sub_apply, typeChannelOutput_def, typeChannelOutput_def, channelOutput_def,
      channelOutput_def, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_sub_distrib]
    calc ‖∑ x : X, ((T x • W x) i j - (p x • W x) i j)‖
        ≤ ∑ x : X, ‖(T x • W x) i j - (p x • W x) i j‖ := norm_sum_le _ _
      _ ≤ ∑ _x : X, δ := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Matrix.sub_apply, ← sub_smul, Matrix.smul_apply, Complex.real_smul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs]
          calc |T x - p x| * ‖W x i j‖ ≤ δ * 1 :=
                mul_le_mul (hclose x) (entry_norm_le_one_of_isDensityMatrix (hW' x) i j)
                  (norm_nonneg _) hδ_pos.le
            _ = δ := mul_one _
      _ = (Fintype.card X : ℝ) * δ := by simp
  have heig_diff : ∀ k : Fin (Fintype.card d),
      |hWT_dm.isHermitian.eigenvalues₀ k - hWp_dm.isHermitian.eigenvalues₀ k| ≤
        (Fintype.card d : ℝ) * ((Fintype.card X : ℝ) * δ) := fun k ↦
    hWT_dm.isHermitian.abs_eigenvalues₀_sub_le_of_entry_le hWp_dm.isHermitian hentry_diff k
  have heig_mem_Icc : ∀ {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (k : Fin (Fintype.card d)),
      hρ.isHermitian.eigenvalues₀ k ∈ Set.Icc (0 : ℝ) 1 := by
    intro ρ hρ k
    refine ⟨hρ.posSemidef.eigenvalues₀_nonneg k, ?_⟩
    have htr := hρ.re_trace
    rw [hρ.isHermitian.trace_eq_sum_eigenvalues, map_sum] at htr
    simp only [RCLike.ofReal_re] at htr
    have hperm : ∑ i : d, hρ.isHermitian.eigenvalues i =
        ∑ j : Fin (Fintype.card d), hρ.isHermitian.eigenvalues₀ j :=
      Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm _ _
        fun _ ↦ rfl
    have hle := Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues₀_nonneg j)
      (Finset.mem_univ k)
    linarith
  have hS_diff :
      (typeChannelOutput W T).vonNeumannEntropy - (typeChannelOutput W p).vonNeumannEntropy ≤
        η / 2 := by
    have hST : (typeChannelOutput W T).vonNeumannEntropy =
        ∑ k : Fin (Fintype.card d), Real.negMulLog (hWT_dm.isHermitian.eigenvalues₀ k) := by
      rw [hWT_dm.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
      exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm _ _
        fun _ ↦ rfl
    have hSp : (typeChannelOutput W p).vonNeumannEntropy =
        ∑ k : Fin (Fintype.card d), Real.negMulLog (hWp_dm.isHermitian.eigenvalues₀ k) := by
      rw [hWp_dm.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
      exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm _ _
        fun _ ↦ rfl
    rw [hST, hSp, ← Finset.sum_sub_distrib]
    calc ∑ k : Fin (Fintype.card d),
          (Real.negMulLog (hWT_dm.isHermitian.eigenvalues₀ k) -
            Real.negMulLog (hWp_dm.isHermitian.eigenvalues₀ k))
        ≤ ∑ _k : Fin (Fintype.card d), (η / (2 * (Fintype.card d : ℝ))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hdist : dist (hWT_dm.isHermitian.eigenvalues₀ k)
                (hWp_dm.isHermitian.eigenvalues₀ k) < δ₀ := by
              rw [Real.dist_eq]
              have hle1 : (Fintype.card d : ℝ) * ((Fintype.card X : ℝ) * δ) ≤ δ₀ / 2 := by
                have hδ1 : δ ≤ δ₀ / (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ)) :=
                  min_le_left _ _
                calc (Fintype.card d : ℝ) * ((Fintype.card X : ℝ) * δ)
                    ≤ (Fintype.card d : ℝ) * ((Fintype.card X : ℝ) *
                        (δ₀ / (2 * (Fintype.card d : ℝ) * (Fintype.card X : ℝ)))) := by gcongr
                  _ = δ₀ / 2 := by field_simp [hd_pos.ne', hX_pos.ne']
              linarith [heig_diff k]
            have hnm := hδ₀ _ (heig_mem_Icc hWT_dm k) _ (heig_mem_Icc hWp_dm k) hdist
            rw [Real.dist_eq] at hnm
            exact (le_abs_self _).trans hnm.le
      _ = η / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_pos.ne']
  have hcond_diff :
      condVonNeumannEntropy W p - condVonNeumannEntropy W T ≤ η / 2 := by
    rw [condVonNeumannEntropy_def, condVonNeumannEntropy_def, ← Finset.sum_sub_distrib]
    calc ∑ x : X, (p x * (W x).vonNeumannEntropy - T x * (W x).vonNeumannEntropy)
        ≤ ∑ _x : X, (η / (2 * (Fintype.card X : ℝ))) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [← sub_mul]
            have hS_nn : 0 ≤ (W x).vonNeumannEntropy := (hW' x).vonNeumannEntropy_nonneg
            have hS_le : (W x).vonNeumannEntropy ≤ logd_p1 := by
              dsimp only [logd_p1]; linarith [(hW' x).vonNeumannEntropy_le_log_card]
            have hpx : p x - T x ≤ δ :=
              (le_abs_self _).trans ((abs_sub_comm (p x) (T x)).le.trans (hclose x))
            have hδ2 : δ ≤ η / (2 * (Fintype.card X : ℝ) * logd_p1) := min_le_right _ _
            calc (p x - T x) * (W x).vonNeumannEntropy
                ≤ δ * logd_p1 := mul_le_mul hpx hS_le hS_nn hδ_pos.le
              _ ≤ (η / (2 * (Fintype.card X : ℝ) * logd_p1)) * logd_p1 := by gcongr
              _ = η / (2 * (Fintype.card X : ℝ)) := by field_simp [hX_pos.ne', hlogd_pos.ne']
      _ = η / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hX_pos.ne']
  rw [holevoInfo_def, holevoInfo_def]
  simp only [typeChannelOutput_def] at hS_diff
  linarith

/-- **Chebyshev type-tail bound for i.i.d. inputs**: for `p : X → ℝ` (`IsProbDist p`), `n ≥ 1`,
and `δ > 0`, the probability under `p^n` that `seqType xSeq` deviates from `p` by more than `δ` in
at least one coordinate is at most `|X| / (4 * n * δ^2)`. -/
theorem iid_type_tail_bound {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬∀ x, |T.1 x - p x| ≤ δ),
        typeMarginal (iidDist p n) T ≤
      (Fintype.card X : ℝ) / (4 * (n : ℝ) * δ ^ 2) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsingle : ∀ x : X,
      ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|),
        iidDist p n xSeq ≤ 1 / (4 * (n : ℝ) * δ ^ 2) := by
    intro x
    let f : Fin n → X → ℝ := fun _ y ↦ if y = x then 1 else 0
    have hmean : ∀ k : Fin n, ∑ y : X, p y * f k y = p x := fun _ ↦ by
      simp [f, mul_ite, mul_one, mul_zero]
    have hcheb := sum_piProd_filter_ge_le (fun _ : Fin n ↦ p)
      (fun _ y ↦ hp.nonneg y) (fun _ ↦ hp.sum_eq_one) f (t := (n : ℝ) * δ) (by positivity)
    have hfilt_eq :
        Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|) =
          Finset.univ.filter (fun xSeq : Fin n → X ↦
            (n : ℝ) * δ ≤ |∑ k : Fin n, (f k (xSeq k) - ∑ y : X, p y * f k y)|) := by
      ext xSeq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmean]
      have hsum_f :
          ∑ k : Fin n, (f k (xSeq k) - p x) = (n : ℝ) * (seqType xSeq x - p x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, seqType_def]
        have hcnt : ∑ k : Fin n, f k (xSeq k) =
            ((Finset.univ.filter fun k : Fin n ↦ xSeq k = x).card : ℝ) := by
          simp [f, Finset.sum_boole]
        rw [hcnt]
        field_simp [hn_pos.ne']
      rw [hsum_f, abs_mul, abs_of_pos hn_pos, mul_le_mul_iff_of_pos_left hn_pos]
    rw [hfilt_eq]
    have hvar_le :
        (∑ k : Fin n, ∑ y : X, p y * (f k y - ∑ z : X, p z * f k z) ^ 2) / ((n : ℝ) * δ) ^ 2 ≤
          1 / (4 * (n : ℝ) * δ ^ 2) := by
      have hvar_k : ∀ k : Fin n,
          ∑ y : X, p y * (f k y - ∑ z : X, p z * f k z) ^ 2 ≤ 1 / 4 := by
        intro k
        simp_rw [hmean k]
        have hbern :
            ∑ y : X, p y * (f k y - p x) ^ 2 = p x * (1 - p x) := by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun y : X ↦ p y * (f k y - p x) ^ 2) (Finset.mem_univ x)
          have herase :
              ∑ y ∈ Finset.univ.erase x, p y * (f k y - p x) ^ 2 = (1 - p x) * (p x) ^ 2 := by
            have hcong :
                ∑ y ∈ Finset.univ.erase x, p y * (f k y - p x) ^ 2 =
                  ∑ y ∈ Finset.univ.erase x, p y * (p x) ^ 2 := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
              simp [f, hyx]
            rw [hcong, ← Finset.sum_mul]
            have hsum_er : ∑ y ∈ Finset.univ.erase x, p y = 1 - p x := by
              linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ x), hp.sum_eq_one]
            rw [hsum_er]
          rw [← hsplit, herase]
          simp only [f, ↓reduceIte]
          ring
        rw [hbern]
        nlinarith [sq_nonneg (p x - 1 / 2)]
      calc (∑ k : Fin n, ∑ y : X, p y * (f k y - ∑ z : X, p z * f k z) ^ 2) / ((n : ℝ) * δ) ^ 2
          ≤ (∑ _k : Fin n, (1 / 4 : ℝ)) / ((n : ℝ) * δ) ^ 2 := by
              gcongr with k _
              exact hvar_k k
        _ = 1 / (4 * (n : ℝ) * δ ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne', hδ.ne']
    simp only [iidDist_def]
    exact hcheb.trans hvar_le
  let φ : (Fin n → X) → NType X n := fun xSeq ↦ ⟨seqType xSeq, isNType_seqType xSeq⟩
  have hfib :
      ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬∀ x, |T.1 x - p x| ≤ δ),
        typeMarginal (iidDist p n) T =
      ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ ¬∀ x, |seqType xSeq x - p x| ≤ δ),
        iidDist p n xSeq := by
    have h1 : ∀ T : NType X n,
        typeMarginal (iidDist p n) T =
          ∑ xSeq ∈ Finset.univ.filter (fun xSeq ↦ φ xSeq = T), iidDist p n xSeq := fun T ↦ by
      rw [typeMarginal_def]; congr 1; ext xSeq; simp [φ, Subtype.ext_iff]
    simp_rw [h1]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext xSeq
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨T, hT, rfl⟩; exact hT
      · intro hx; exact ⟨φ xSeq, hx, rfl⟩
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro xSeq h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib]
  have hunion_sub :
      Finset.univ.filter (fun xSeq : Fin n → X ↦ ¬∀ x, |seqType xSeq x - p x| ≤ δ) ⊆
        Finset.univ.biUnion fun x : X ↦
          Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|) := by
    intro xSeq hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hx
    obtain ⟨x, hx⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ xSeq, hx.le⟩⟩
  have hbiUnion_le :
      ∀ s : Finset X,
        ∑ xSeq ∈ s.biUnion (fun x : X ↦
              Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|)),
            iidDist p n xSeq ≤
          ∑ x ∈ s, ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|),
            iidDist p n xSeq := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hui := Finset.sum_union_inter
        (s₁ := Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq a - p a|))
        (s₂ := s.biUnion (fun x : X ↦
          Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|)))
        (f := iidDist p n)
      have hinter_nn :
          0 ≤ ∑ xSeq ∈
            Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq a - p a|) ∩
              s.biUnion (fun x : X ↦
                Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|)),
            iidDist p n xSeq :=
        Finset.sum_nonneg fun xSeq _ ↦ (isProbDist_iidDist hp n).nonneg xSeq
      linarith
  calc ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ ¬∀ x, |seqType xSeq x - p x| ≤ δ),
          iidDist p n xSeq
      ≤ ∑ xSeq ∈ Finset.univ.biUnion (fun x : X ↦
            Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|)),
          iidDist p n xSeq :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
            fun xSeq _ _ ↦ (isProbDist_iidDist hp n).nonneg xSeq
    _ ≤ ∑ x : X, ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ δ ≤ |seqType xSeq x - p x|),
          iidDist p n xSeq := hbiUnion_le Finset.univ
    _ ≤ ∑ _x : X, (1 / (4 * (n : ℝ) * δ ^ 2)) :=
          Finset.sum_le_sum fun x _ ↦ hsingle x
    _ = (Fintype.card X : ℝ) / (4 * (n : ℝ) * δ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- **Theorem 4 (C-Q channel resolvability for i.i.d. input distribution)**: for any stationary
memoryless C-Q channel `W`, single-letter input distribution `p`, and arbitrary $\xi, \kappa > 0$,
for sufficiently large $n$ there exists an MMWU codebook $\mathcal{C}_n$ of size $L_n$
satisfying $d_{\mathrm{tr}}(W_{p^n}, W_{\mathcal{C}_n}) \le \xi$ whenever
$L_n \ge \exp(n(I(p, W) + \kappa))$. -/
theorem quantum_channel_resolvability_iid {X d : Type*} [Fintype X]
    [Fintype d] [DecidableEq d]
    {W : X → Matrix d d ℂ} (hW : IsCQChannel W)
    {p : X → ℝ} (hp : IsProbDist p)
    {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {L : ℕ}, Real.exp ((n : ℝ) * (holevoInfo p W + κ)) ≤ L →
        ∃ C : Fin L → (Fin n → X),
          Matrix.traceDist (channelOutput (channelTensorState W) (iidDist p n))
            (codebookOutput (channelTensorState W) C) ≤ ξ := by
  classical
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := exists_delta_holevoInfo_le_add hW hp (half_pos hκ)
  let u : ℝ := min (1 / 16 : ℝ) (min (ξ / 40) ((ξ / 16) ^ 2))
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le16 : u ≤ 1 / 16 := min_le_left _ _
  have hu_le40 : u ≤ ξ / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have hu_lesq : u ≤ (ξ / 16) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_u : Real.sqrt u ≤ ξ / 16 := by
    have h1 := Real.sqrt_le_sqrt hu_lesq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hβ_const :
      (3 * u + 3 * u + (7 / 2 : ℝ) * u + Real.sqrt (2 * u + u + u) +
        2 * Real.sqrt u + Real.sqrt (2 * u)) + (2 * u + u) ≤ (3 / 4 : ℝ) * ξ := by
    have h4u : Real.sqrt (2 * u + u + u) = 2 * Real.sqrt u := by
      have : 2 * u + u + u = 2 ^ 2 * u := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have h2u : Real.sqrt (2 * u) ≤ 2 * Real.sqrt u := by
      calc Real.sqrt (2 * u) ≤ Real.sqrt (2 ^ 2 * u) := by gcongr; norm_num
        _ = 2 * Real.sqrt u := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    linarith
  let c_subexp : ℝ :=
    (Real.sqrt 2 / (Real.exp 1 * Real.sqrt u)) *
      ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
      ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2))
  let k_deg : ℕ := Fintype.card X + 2
  let C_const : ℝ :=
    (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
      ((Fintype.card d : ℝ) / (u ^ 2 * u) + 2)
  have htend := tendsto_poly_mul_exp_subexp_sub_linear k_deg c_subexp (half_pos hκ)
  have hev : ∀ᶠ n : ℕ in atTop,
      C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - (κ / 2) * n)) ≤
        min (ξ / 8) 1 := by
    have hlim : Tendsto (fun n : ℕ ↦
        C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - (κ / 2) * n)))
        atTop (nhds 0) := by
      simpa using htend.const_mul C_const
    exact ((tendsto_order.mp hlim).2 (min (ξ / 8) 1) (by positivity)).mono fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((Fintype.card X : ℝ) / (4 * δ ^ 2 * (ξ / 8)))
  refine ⟨max 1 (max N₁ N₂), fun n hn {L} hL ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hn_pos : 0 < n := hn1
  have hX_ne : Nonempty X := hp.nonempty
  let R_rate : ℝ := holevoInfo p W + κ / 2
  let S : Finset (NType X n) :=
    Finset.univ.filter fun T : NType X n ↦ ∀ x, |T.1 x - p x| ≤ δ
  have hR_S : ∀ T ∈ S, holevoInfo T.1 W ≤ R_rate := by
    intro T hTS
    have hclose : ∀ x, |T.1 x - p x| ≤ δ := (Finset.mem_filter.mp hTS).2
    exact hδ_cont (T.2.isProbDist hn_pos) hclose
  have htail_le :
      ∑ T ∈ Finset.univ \ S, typeMarginal (iidDist p n) T ≤ ξ / 8 := by
    have hsdiff : Finset.univ \ S =
        Finset.univ.filter (fun T : NType X n ↦ ¬∀ x, |T.1 x - p x| ≤ δ) := by
      ext T; simp [S]
    rw [hsdiff]
    have hcheb := iid_type_tail_bound hp hn_pos hδ_pos
    have hn_gt : (Fintype.card X : ℝ) / (4 * δ ^ 2 * (ξ / 8)) < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right N₁ N₂)
        (le_trans (le_max_right 1 _) hn)))
    have hcheb_le : (Fintype.card X : ℝ) / (4 * (n : ℝ) * δ ^ 2) ≤ ξ / 8 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hn_gt
      linarith
    exact hcheb.trans hcheb_le
  let A' : ℝ := ((n + 1 : ℝ) ^ Fintype.card X) *
      ((Fintype.card X : ℝ) * Real.log (n + 1)) / (u ^ 2 * u)
  let A_T : ℝ := Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n) *
      ((n : ℝ) * Real.log (Fintype.card d) / (u ^ 2 * u))
  let L' : ℕ := Nat.ceil A' + 1
  let L_T : ℕ := Nat.ceil A_T + 1
  have hL'0 : 0 < L' := Nat.succ_pos _
  have hLT0 : 0 < L_T := Nat.succ_pos _
  have hL'_ge : A' ≤ L' := (Nat.le_ceil A').trans (by exact_mod_cast Nat.le_succ _)
  have hLT_ge : A_T ≤ L_T := (Nat.le_ceil A_T).trans (by exact_mod_cast Nat.le_succ _)
  have hA'_nn : 0 ≤ A' := by
    have : 0 ≤ Real.log (n + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have hAT_nn : 0 ≤ A_T := by
    have : 0 ≤ Real.log (Fintype.card d) := by
      by_cases hd0 : Fintype.card d = 0
      · simp [hd0]
      · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0))
    positivity
  have hL'_bound : (L' : ℝ) ≤
      (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
        (n : ℝ) ^ (Fintype.card X + 1) := by
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have hpow_le : (n + 1 : ℝ) ^ Fintype.card X ≤ (2 * (n : ℝ)) ^ Fintype.card X := by gcongr
    have hlog_nn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (n + 1) ≤ (n : ℝ) := by
      calc Real.log (n + 1) ≤ (n + 1 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = (n : ℝ) := by ring
    have hL'_ceil : (L' : ℝ) ≤ A' + 2 := by
      have : (Nat.ceil A' : ℝ) ≤ A' + 1 := (Nat.ceil_lt_add_one hA'_nn).le
      dsimp only [L']; push_cast; linarith
    have hA'_le : A' ≤ (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
        (n : ℝ) ^ (Fintype.card X + 1) := by
      dsimp only [A']
      calc ((n + 1 : ℝ) ^ Fintype.card X) * ((Fintype.card X : ℝ) * Real.log (n + 1)) / (u ^ 2 * u)
          ≤ ((2 * (n : ℝ)) ^ Fintype.card X) * ((Fintype.card X : ℝ) * (n : ℝ)) / (u ^ 2 * u) := by
              gcongr
        _ = (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
              (n : ℝ) ^ (Fintype.card X + 1) := by
              rw [mul_pow, pow_succ]; ring
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (Fintype.card X + 1) := one_le_pow₀ hn_ge1
    have h2pow : (2 : ℝ) ^ Fintype.card X ≤ 2 ^ (Fintype.card X + 1) := by
      rw [pow_succ]; linarith [pow_nonneg (zero_le_two (α := ℝ)) (Fintype.card X)]
    calc (L' : ℝ) ≤ A' + 2 := hL'_ceil
      _ ≤ (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
            (n : ℝ) ^ (Fintype.card X + 1) + 2 * (n : ℝ) ^ (Fintype.card X + 1) := by
            linarith
      _ ≤ (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
            (n : ℝ) ^ (Fintype.card X + 1) := by
            have : (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
                (n : ℝ) ^ (Fintype.card X + 1) ≤
              (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
                (n : ℝ) ^ (Fintype.card X + 1) := by gcongr
            linarith
  have hLT_bound : (L_T : ℝ) ≤
      ((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
        ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n)) := by
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n) := by
      rw [Real.one_le_exp_iff]
      have hI_nn := holevoInfo_nonneg hp hW
      have hc_nn : 0 ≤ c_subexp := by dsimp only [c_subexp]; positivity
      dsimp only [R_rate]
      positivity
    have hlog_d : Real.log (Fintype.card d) ≤ (Fintype.card d : ℝ) := by
      by_cases hd0 : Fintype.card d = 0
      · simp [hd0]
      · have hd1 : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
        calc Real.log (Fintype.card d) ≤ (Fintype.card d : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ (Fintype.card d : ℝ) := by linarith
    have hLT_ceil : (L_T : ℝ) ≤ A_T + 2 := by
      have : (Nat.ceil A_T : ℝ) ≤ A_T + 1 := (Nat.ceil_lt_add_one hAT_nn).le
      dsimp only [L_T]; push_cast; linarith
    have hAT_le : A_T ≤ ((Fintype.card d : ℝ) / (u ^ 2 * u)) *
        ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n)) := by
      dsimp only [A_T]
      calc Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n) *
              ((n : ℝ) * Real.log (Fintype.card d) / (u ^ 2 * u))
          ≤ Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n) *
              ((n : ℝ) * (Fintype.card d : ℝ) / (u ^ 2 * u)) := by gcongr
        _ = ((Fintype.card d : ℝ) / (u ^ 2 * u)) *
              ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n)) := by ring
    have h1_le : (1 : ℝ) ≤ (n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n) :=
      one_le_mul_of_one_le_of_one_le hn_ge1 hexp_ge1
    calc (L_T : ℝ) ≤ A_T + 2 := hLT_ceil
      _ ≤ ((Fintype.card d : ℝ) / (u ^ 2 * u)) *
            ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n)) +
          2 * ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n)) := by
            linarith
      _ = ((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
            ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n)) := by ring
  have hprod_div_L : ((L' * L_T : ℝ) / L) ≤ min (ξ / 8) 1 := by
    have hL_pos : (0 : ℝ) < Real.exp ((n : ℝ) * (holevoInfo p W + κ)) := Real.exp_pos _
    have hprod_le : (L' : ℝ) * (L_T : ℝ) ≤
        C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - (κ / 2) * n)) *
          Real.exp ((n : ℝ) * (holevoInfo p W + κ)) := by
      have h1 : (L' : ℝ) * (L_T : ℝ) ≤
          ((2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
            (n : ℝ) ^ (Fintype.card X + 1)) *
          (((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
            ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n))) :=
        mul_le_mul hL'_bound hLT_bound (Nat.cast_nonneg _) (by positivity)
      have hexp_split :
          Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n) =
            Real.exp (c_subexp * Real.sqrt n - (κ / 2) * n) *
              Real.exp ((n : ℝ) * (holevoInfo p W + κ)) := by
        rw [← Real.exp_add]
        dsimp only [R_rate]
        congr 1; ring
      calc (L' : ℝ) * (L_T : ℝ)
          ≤ ((2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
              (n : ℝ) ^ (Fintype.card X + 1)) *
            (((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
              ((n : ℝ) * Real.exp ((n : ℝ) * R_rate + c_subexp * Real.sqrt n))) := h1
        _ = C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - (κ / 2) * n)) *
              Real.exp ((n : ℝ) * (holevoInfo p W + κ)) := by
            rw [hexp_split]
            dsimp only [C_const, k_deg]
            rw [pow_succ]
            ring
    calc ((L' * L_T : ℝ) / L)
        ≤ ((L' * L_T : ℝ) / Real.exp ((n : ℝ) * (holevoInfo p W + κ))) :=
            div_le_div_of_nonneg_left (by positivity) hL_pos hL
      _ ≤ C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - (κ / 2) * n)) := by
            rw [div_le_iff₀ hL_pos]
            exact hprod_le
      _ ≤ min (ξ / 8) 1 := hN₁ n (le_trans (le_max_left N₁ N₂) (le_trans (le_max_right 1 _) hn))
  have hL_ge_nat : L' * L_T ≤ L := by
    have hreal : ((L' * L_T : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have hdiv_le : ((L' * L_T : ℝ) / L) ≤ 1 := hprod_div_L.trans (min_le_right _ _)
      have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hL
      rwa [div_le_one hL_pos] at hdiv_le
    exact Nat.cast_le.mp hreal
  refine ⟨typeMixtureCodebook W (iidDist p n) u u u u u L' L_T L, ?_⟩
  have hmix := exists_typeMixtureCodebook_of_subset hW (isProbDist_iidDist hp n) S
    (R := R_rate) (η_tail := ξ / 8) hR_S htail_le
    ⟨hu_pos, by linarith⟩ ⟨hu_pos, by linarith⟩ ⟨hu_pos, by linarith⟩
    hu_pos (by linarith) hu_pos (by linarith)
    hL'0 hLT0 hL_ge_nat hL'_ge hLT_ge
  have hprod_xi : ((L' * L_T : ℝ) / L) ≤ ξ / 8 := hprod_div_L.trans (min_le_left _ _)
  linarith

end IIDInput

end Papers.arxiv_2601_12230
