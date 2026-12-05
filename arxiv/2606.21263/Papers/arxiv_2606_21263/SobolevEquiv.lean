module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.Operators

/-!
# Bidirectional Sobolev–Spectral Equivalence and Operator Domain Characterization

This module proves the bidirectional equivalence between 1D Sobolev weak-derivative chains
satisfying Dirichlet or Neumann boundary conditions (`HasWeakDerivChain`, `SatisfiesBoundaryCond`
from `SobolevChain`) and spectral Fourier decay in the sine/cosine Hilbert bases of $L^2(0, 1)$
(Section 2 of `arXiv:2606.21263v1`):

1. **Forward spectral decay & energy identities** (`exists_spectral_of_weakDerivChain`,
   `inner_weakDeriv_eq_spectral`, `norm_sq_weakDeriv_eq_spectral`,
   `inner_weakDeriv_k_eq_inner_even`, `norm_sq_weakDeriv_le_add_norm_sq`,
   `sum_norm_sq_weakDeriv_le`).
2. **Reverse construction & bidirectional equivalence** (`exists_weakDerivChain_of_spectral`,
   `exists_weakDerivChain_iff_spectral`, `modeEigenLp_hasWeakDerivChain`).
3. **Exact identification of $\mathfrak{D}(\mathcal{A})$, $\mathcal{A}u = (-1)^k u^{(2k)}$,
   $\mathfrak{D}(\mathfrak{h}^\alpha)$, and $\mathfrak{h}^\alpha(u, v)$**
   (`mem_unperturbedOpDomain_iff_exists_weakDerivChain`, `unperturbedOp_eq_of_weakDerivChain`,
   `mem_formDomain_iff_exists_weakDerivChain`, `delaySesquilinearForm_eq_of_weakDerivChain`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

/-! ### Section 1: Forward Spectral Decay, Energy Identities, and Interpolation -/

private lemma integrableOn_coeFn_L2' (f : L2UnitInterval) :
    IntegrableOn (f : ℝ → ℂ) (Set.Ioo (0 : ℝ) 1) volume := by
  have h1 : Integrable (f : ℝ → ℂ) unitIntervalMeasure := (Lp.memLp f).integrable one_le_two
  simpa only [IntegrableOn, unitIntervalMeasure_def] using h1

private lemma inner_modeEigenLp_eq_intervalIntegral' (bc : BoundaryType) (m : ℕ)
    (f : L2UnitInterval) :
    ⟪modeEigenLp bc m, f⟫_ℂ =
      ∫ x in (0 : ℝ)..1, modeEigenfun bc m x * (f : ℝ → ℂ) x := by
  rw [L2.inner_def]
  simp only [unitIntervalMeasure_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hcoe : (modeEigenLp bc m : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      modeEigenfun bc m := by
    simpa only [unitIntervalMeasure_def] using coeFn_modeEigenLp bc m
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with x hx
  rw [RCLike.inner_apply, hx]
  have hreal : (starRingEnd ℂ) (modeEigenfun bc m x) = modeEigenfun bc m x := by
    cases bc
    · rw [modeEigenfun_dirichlet, dirichletEigenfun_apply]
      exact Complex.conj_ofReal _
    · rw [modeEigenfun_neumann, neumannEigenfun_def]
      exact Complex.conj_ofReal _
  rw [hreal, mul_comm]

private lemma summable_conj_mul_inner (bc : BoundaryType) (v u : L2UnitInterval) :
    Summable (fun m : ℕ ↦
      starRingEnd ℂ ⟪modeEigenLp bc m, v⟫_ℂ * ⟪modeEigenLp bc m, u⟫_ℂ) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) ((eigenHilbertBasis bc).repr v)
    ((eigenHilbertBasis bc).repr u)).summable
  refine h.congr fun m ↦ ?_
  simp only [RCLike.inner_apply, eigenHilbertBasis_repr_apply]
  ring

/-- Forward direction: any $u \in L^2(0, 1)$ admitting an $n$-th order weak-derivative chain
satisfying `SatisfiesBoundaryCond bc n` has square-summable weighted Fourier coefficients
$(\pi \cdot \mathrm{idx}(m))^n \langle e_m, u \rangle$. -/
theorem exists_spectral_of_weakDerivChain (bc : BoundaryType) (n : ℕ)
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain n u d rep)
    (hbc : SatisfiesBoundaryCond bc n rep) :
    ∃ w : L2UnitInterval, ∀ m : ℕ,
      ⟪modeEigenLp bc m, w⟫_ℂ =
        ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := by
  have hd0 : d 0 = u := ((hasWeakDerivChain_def ..).mp hchain).1
  have hsumm_dn : Summable (fun m : ℕ ↦
      ‖⟪modeEigenLp (shiftedBoundaryType bc n) m, d n⟫_ℂ‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num)
      ((eigenHilbertBasis (shiftedBoundaryType bc n)).repr (d n))
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
      LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] using h.summable
  have hcoeff_norm : ∀ m : ℕ,
      ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 ≤
        ‖⟪modeEigenLp (shiftedBoundaryType bc n) m, d n⟫_ℂ‖ ^ 2 +
          ‖⟪modeEigenLp (shiftedBoundaryType bc n) (m + 1), d n⟫_ℂ‖ ^ 2 +
            ‖⟪modeEigenLp (shiftedBoundaryType bc n) (m - 1), d n⟫_ℂ‖ ^ 2 := by
    intro m
    cases bc with
    | dirichlet =>
      have hdir := inner_modeEigenLp_weakDerivChain_dirichlet hchain hbc n le_rfl
      by_cases hn : Even n
      · have hsh : shiftedBoundaryType .dirichlet n = .dirichlet := by
          simp [shiftedBoundaryType_def, hn]
        rw [hsh, hdir.1 hn m, modeNatIndex_dirichlet]
        have hnorm : ‖(-1 : ℂ) ^ (n / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ n : ℂ) *
            ⟪modeEigenLp .dirichlet m, u⟫_ℂ‖ =
            ‖((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ n : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ‖ := by
          rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [hnorm]
        linarith [sq_nonneg ‖⟪modeEigenLp .dirichlet (m + 1), d n⟫_ℂ‖,
          sq_nonneg ‖⟪modeEigenLp .dirichlet (m - 1), d n⟫_ℂ‖]
      · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
        have hsh : shiftedBoundaryType .dirichlet n = .neumann := by
          simp [shiftedBoundaryType_def, hn]
        rw [hsh, (hdir.2 hodd).2 m, modeNatIndex_dirichlet]
        have hnorm : ‖(-1 : ℂ) ^ (n / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ n : ℂ) *
            ⟪modeEigenLp .dirichlet m, u⟫_ℂ‖ =
            ‖((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ n : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ‖ := by
          rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [hnorm]
        linarith [sq_nonneg ‖⟪modeEigenLp .neumann m, d n⟫_ℂ‖,
          sq_nonneg ‖⟪modeEigenLp .neumann (m - 1), d n⟫_ℂ‖]
    | neumann =>
      have hneu := inner_modeEigenLp_weakDerivChain_neumann hchain hbc n le_rfl
      cases m with
      | zero =>
        rw [modeNatIndex_neumann, Nat.cast_zero]
        cases n with
        | zero =>
          simp only [shiftedBoundaryType_zero, pow_zero, one_mul, hd0]
          linarith [sq_nonneg ‖⟪modeEigenLp .neumann 1, u⟫_ℂ‖,
            sq_nonneg ‖⟪modeEigenLp .neumann 0, u⟫_ℂ‖]
        | succ n' =>
          have h0 : ‖((Real.pi * (0 : ℝ)) ^ (n' + 1) : ℂ) *
              ⟪modeEigenLp .neumann 0, u⟫_ℂ‖ ^ 2 = 0 := by
            simp [zero_pow (Nat.succ_ne_zero n')]
          rw [h0]
          positivity
      | succ m' =>
        by_cases hn : Even n
        · have hsh : shiftedBoundaryType .neumann n = .neumann := by
            simp [shiftedBoundaryType_def, hn]
          rw [hsh, (hneu.1 hn).2 m', modeNatIndex_neumann]
          have hnorm : ‖(-1 : ℂ) ^ (n / 2) * ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ n : ℂ) *
              ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ‖ =
              ‖((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ n : ℂ) *
                ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ‖ := by
            rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          rw [hnorm]
          linarith [sq_nonneg ‖⟪modeEigenLp .neumann (m' + 1 + 1), d n⟫_ℂ‖,
            sq_nonneg ‖⟪modeEigenLp .neumann (m' + 1 - 1), d n⟫_ℂ‖]
        · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
          have hsh : shiftedBoundaryType .neumann n = .dirichlet := by
            simp [shiftedBoundaryType_def, hn]
          rw [hsh, modeNatIndex_neumann, Nat.add_sub_cancel, hneu.2 hodd m']
          have hnorm : ‖(-1 : ℂ) ^ (n / 2 + 1) * ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ n : ℂ) *
              ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ‖ =
              ‖((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ n : ℂ) *
                ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ‖ := by
            rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          rw [hnorm]
          linarith [sq_nonneg ‖⟪modeEigenLp .dirichlet (m' + 1), d n⟫_ℂ‖,
            sq_nonneg ‖⟪modeEigenLp .dirichlet (m' + 1 + 1), d n⟫_ℂ‖]
  have hsumm_shift : Summable (fun m : ℕ ↦
      ‖⟪modeEigenLp (shiftedBoundaryType bc n) (m + 1), d n⟫_ℂ‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hsumm_dn
  have hsumm_pred : Summable (fun m : ℕ ↦
      ‖⟪modeEigenLp (shiftedBoundaryType bc n) (m - 1), d n⟫_ℂ‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using hsumm_dn
  have hsumm : Summable (fun m : ℕ ↦
      ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcoeff_norm
      ((hsumm_dn.add hsumm_shift).add hsumm_pred)
  have hmem : Memℓp (fun m : ℕ ↦
      ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ) 2 := by
    refine memℓp_gen' (C := ∑' m : ℕ,
      ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) fun s ↦ ?_
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
      hsumm.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  refine ⟨(eigenHilbertBasis bc).repr.symm ⟨_, hmem⟩, fun m ↦ ?_⟩
  rw [← eigenHilbertBasis_repr_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Spectral inner-product formula for the $r$-th weak derivatives ($r \le n$) of two Sobolev
chains satisfying `SatisfiesBoundaryCond bc n`:
$$\langle v^{(r)}, u^{(r)} \rangle_{L^2(0, 1)} =
  \sum_{m=0}^\infty \mu_{m,r}\,\overline{\langle e_m, v \rangle}\,\langle e_m, u \rangle.$$ -/
theorem inner_weakDeriv_eq_spectral (bc : BoundaryType) {n r : ℕ} (hr : r ≤ n)
    {u v : L2UnitInterval} {du dv : ℕ → L2UnitInterval} {rep_u rep_v : ℕ → ℝ → ℂ}
    (hu_chain : HasWeakDerivChain n u du rep_u) (hu_bc : SatisfiesBoundaryCond bc n rep_u)
    (hv_chain : HasWeakDerivChain n v dv rep_v) (hv_bc : SatisfiesBoundaryCond bc n rep_v) :
    ⟪dv r, du r⟫_ℂ =
      ∑' m : ℕ, (modeEigenvalue bc r m : ℂ) *
        (starRingEnd ℂ ⟪modeEigenLp bc m, v⟫_ℂ * ⟪modeEigenLp bc m, u⟫_ℂ) := by
  have hu_r := hasWeakDerivChain_mono hr hu_chain
  have hu_bcr := satisfiesBoundaryCond_mono hr hu_bc
  have hv_r := hasWeakDerivChain_mono hr hv_chain
  have hv_bcr := satisfiesBoundaryCond_mono hr hv_bc
  obtain ⟨wu, hwu⟩ := exists_spectral_of_weakDerivChain bc r hu_r hu_bcr
  obtain ⟨wv, hwv⟩ := exists_spectral_of_weakDerivChain bc r hv_r hv_bcr
  have hdu0 : du 0 = u := ((hasWeakDerivChain_def ..).mp hu_chain).1
  have hdv0 : dv 0 = v := ((hasWeakDerivChain_def ..).mp hv_chain).1
  have hspec_eq : ⟪wv, wu⟫_ℂ =
      ∑' m : ℕ, (modeEigenvalue bc r m : ℂ) *
        (starRingEnd ℂ ⟪modeEigenLp bc m, v⟫_ℂ * ⟪modeEigenLp bc m, u⟫_ℂ) := by
    rw [← (eigenHilbertBasis bc).repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [RCLike.inner_apply, eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
      hwu m, hwv m, modeEigenvalue_def, unperturbedEigenvalue_def,
      show (((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ)) =
        (((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℝ) : ℂ) by push_cast; rfl,
      map_mul, Complex.conj_ofReal]
    push_cast
    rw [pow_mul, sq]
    ring
  rw [← hspec_eq]
  have hL : ⟪dv r, du r⟫_ℂ =
      ∑' m : ℕ, starRingEnd ℂ ⟪modeEigenLp (shiftedBoundaryType bc r) m, dv r⟫_ℂ *
        ⟪modeEigenLp (shiftedBoundaryType bc r) m, du r⟫_ℂ := by
    rw [← (eigenHilbertBasis (shiftedBoundaryType bc r)).repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [RCLike.inner_apply, eigenHilbertBasis_repr_apply]
    ring
  have hR : ⟪wv, wu⟫_ℂ =
      ∑' m : ℕ, starRingEnd ℂ
        (((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) * ⟪modeEigenLp bc m, v⟫_ℂ) *
        (((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ) := by
    rw [← (eigenHilbertBasis bc).repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [RCLike.inner_apply, eigenHilbertBasis_repr_apply, hwu m, hwv m]
    ring
  rw [hL, hR]
  have hsign : ∀ s : ℕ, starRingEnd ℂ ((-1 : ℂ) ^ s) * (-1 : ℂ) ^ s = 1 := fun s ↦ by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    norm_num
  cases bc with
  | dirichlet =>
    have hu_dir := inner_modeEigenLp_weakDerivChain_dirichlet hu_chain hu_bc r hr
    have hv_dir := inner_modeEigenLp_weakDerivChain_dirichlet hv_chain hv_bc r hr
    by_cases hev : Even r
    · have hsh : shiftedBoundaryType .dirichlet r = .dirichlet := by
        simp [shiftedBoundaryType_def, hev]
      rw [hsh]
      refine tsum_congr fun m ↦ ?_
      rw [hu_dir.1 hev m, hv_dir.1 hev m, modeNatIndex_dirichlet]
      simp only [map_mul, mul_assoc]
      have hs := hsign (r / 2)
      calc starRingEnd ℂ ((-1 : ℂ) ^ (r / 2)) *
              (starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .dirichlet m, v⟫_ℂ *
                  ((-1 : ℂ) ^ (r / 2) * (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .dirichlet m, u⟫_ℂ))))
          = (starRingEnd ℂ ((-1 : ℂ) ^ (r / 2)) * (-1 : ℂ) ^ (r / 2)) *
              (starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .dirichlet m, v⟫_ℂ *
                  (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .dirichlet m, u⟫_ℂ))) := by ring
        _ = starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
              (starRingEnd ℂ ⟪modeEigenLp .dirichlet m, v⟫_ℂ *
                (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                  ⟪modeEigenLp .dirichlet m, u⟫_ℂ)) := by rw [hs, one_mul]
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      have hsh : shiftedBoundaryType .dirichlet r = .neumann := by
        simp [shiftedBoundaryType_def, hev]
      rw [hsh]
      have hsumm_L := summable_conj_mul_inner .neumann (dv r) (du r)
      rw [hsumm_L.tsum_eq_zero_add, (hv_dir.2 hodd).1, map_zero, zero_mul, zero_add]
      refine tsum_congr fun m ↦ ?_
      rw [(hu_dir.2 hodd).2 m, (hv_dir.2 hodd).2 m, modeNatIndex_dirichlet]
      simp only [map_mul, mul_assoc]
      have hs := hsign (r / 2)
      calc starRingEnd ℂ ((-1 : ℂ) ^ (r / 2)) *
              (starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .dirichlet m, v⟫_ℂ *
                  ((-1 : ℂ) ^ (r / 2) * (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .dirichlet m, u⟫_ℂ))))
          = (starRingEnd ℂ ((-1 : ℂ) ^ (r / 2)) * (-1 : ℂ) ^ (r / 2)) *
              (starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .dirichlet m, v⟫_ℂ *
                  (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .dirichlet m, u⟫_ℂ))) := by ring
        _ = starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
              (starRingEnd ℂ ⟪modeEigenLp .dirichlet m, v⟫_ℂ *
                (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                  ⟪modeEigenLp .dirichlet m, u⟫_ℂ)) := by rw [hs, one_mul]
  | neumann =>
    have hu_neu := inner_modeEigenLp_weakDerivChain_neumann hu_chain hu_bc r hr
    have hv_neu := inner_modeEigenLp_weakDerivChain_neumann hv_chain hv_bc r hr
    by_cases hev : Even r
    · have hsh : shiftedBoundaryType .neumann r = .neumann := by
        simp [shiftedBoundaryType_def, hev]
      rw [hsh]
      refine tsum_congr fun m ↦ ?_
      cases m with
      | zero =>
        rw [modeNatIndex_neumann, Nat.cast_zero]
        cases r with
        | zero =>
          rw [hdu0, hdv0]
          simp
        | succ r' =>
          rw [(hv_neu.1 hev).1 (Nat.succ_pos r')]
          simp
      | succ m' =>
        rw [(hu_neu.1 hev).2 m', (hv_neu.1 hev).2 m', modeNatIndex_neumann]
        simp only [map_mul, mul_assoc]
        have hs := hsign (r / 2)
        calc starRingEnd ℂ ((-1 : ℂ) ^ (r / 2)) *
                (starRingEnd ℂ ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                  (starRingEnd ℂ ⟪modeEigenLp .neumann (m' + 1), v⟫_ℂ *
                    ((-1 : ℂ) ^ (r / 2) * (((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                      ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ))))
            = (starRingEnd ℂ ((-1 : ℂ) ^ (r / 2)) * (-1 : ℂ) ^ (r / 2)) *
                (starRingEnd ℂ ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                  (starRingEnd ℂ ⟪modeEigenLp .neumann (m' + 1), v⟫_ℂ *
                    (((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                      ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ))) := by ring
          _ = starRingEnd ℂ ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .neumann (m' + 1), v⟫_ℂ *
                  (((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ)) := by rw [hs, one_mul]
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      have hr_pos : 0 < r := by
        rcases hodd with ⟨j, rfl⟩
        omega
      have hsh : shiftedBoundaryType .neumann r = .dirichlet := by
        simp [shiftedBoundaryType_def, hev]
      rw [hsh]
      have hsumm_R : Summable (fun m : ℕ ↦
          starRingEnd ℂ (((Real.pi * (modeNatIndex .neumann m : ℝ)) ^ r : ℂ) *
              ⟪modeEigenLp .neumann m, v⟫_ℂ) *
            (((Real.pi * (modeNatIndex .neumann m : ℝ)) ^ r : ℂ) *
              ⟪modeEigenLp .neumann m, u⟫_ℂ)) := by
        have h := summable_conj_mul_inner .neumann wv wu
        refine h.congr fun m ↦ ?_
        rw [hwu m, hwv m]
      rw [hsumm_R.tsum_eq_zero_add]
      have h0_R : starRingEnd ℂ (((Real.pi * (modeNatIndex .neumann 0 : ℝ)) ^ r : ℂ) *
            ⟪modeEigenLp .neumann 0, v⟫_ℂ) *
          (((Real.pi * (modeNatIndex .neumann 0 : ℝ)) ^ r : ℂ) *
            ⟪modeEigenLp .neumann 0, u⟫_ℂ) = 0 := by
        simp [modeNatIndex_neumann, zero_pow hr_pos.ne']
      rw [h0_R, zero_add]
      refine tsum_congr fun m ↦ ?_
      rw [hu_neu.2 hodd m, hv_neu.2 hodd m, modeNatIndex_neumann]
      simp only [map_mul, mul_assoc]
      have hs := hsign (r / 2 + 1)
      calc starRingEnd ℂ ((-1 : ℂ) ^ (r / 2 + 1)) *
              (starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .neumann (m + 1), v⟫_ℂ *
                  ((-1 : ℂ) ^ (r / 2 + 1) * (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ))))
          = (starRingEnd ℂ ((-1 : ℂ) ^ (r / 2 + 1)) * (-1 : ℂ) ^ (r / 2 + 1)) *
              (starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                (starRingEnd ℂ ⟪modeEigenLp .neumann (m + 1), v⟫_ℂ *
                  (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                    ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ))) := by ring
        _ = starRingEnd ℂ ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
              (starRingEnd ℂ ⟪modeEigenLp .neumann (m + 1), v⟫_ℂ *
                (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
                  ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ)) := by rw [hs, one_mul]

/-- Spectral $L^2$-norm formula for the $r$-th weak derivative ($r \le n$):
$\|d_r\|^2 = \sum_{m=0}^\infty \mu_{m,r} |\langle e_m, u \rangle|^2$. -/
theorem norm_sq_weakDeriv_eq_spectral (bc : BoundaryType) {n r : ℕ} (hr : r ≤ n)
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain n u d rep) (hbc : SatisfiesBoundaryCond bc n rep) :
    ‖d r‖ ^ 2 =
      ∑' m : ℕ, modeEigenvalue bc r m * ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
  have h := inner_weakDeriv_eq_spectral bc hr hchain hbc hchain hbc
  have hterm : ∀ m : ℕ,
      (modeEigenvalue bc r m : ℂ) *
        (starRingEnd ℂ ⟪modeEigenLp bc m, u⟫_ℂ * ⟪modeEigenLp bc m, u⟫_ℂ) =
        ((modeEigenvalue bc r m * ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
    rw [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  simp_rw [hterm] at h
  rw [← Complex.ofReal_tsum] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (d r)).symm.trans hre

/-- Higher-order integration by parts between a $2k$-chain and a $k$-chain with matching boundary
conditions: $\langle v^{(k)}, u^{(k)} \rangle = \langle v, (-1)^k u^{(2k)} \rangle$. -/
theorem inner_weakDeriv_k_eq_inner_even (bc : BoundaryType) (k : ℕ)
    {u v : L2UnitInterval} {du dv : ℕ → L2UnitInterval} {rep_u rep_v : ℕ → ℝ → ℂ}
    (hu_chain : HasWeakDerivChain (2 * k) u du rep_u)
    (hu_bc : SatisfiesBoundaryCond bc (2 * k) rep_u)
    (hv_chain : HasWeakDerivChain k v dv rep_v)
    (hv_bc : SatisfiesBoundaryCond bc k rep_v) :
    ⟪dv k, du k⟫_ℂ = ⟪v, (-1 : ℂ) ^ k • du (2 * k)⟫_ℂ := by
  have hu_k := hasWeakDerivChain_mono (by omega : k ≤ 2 * k) hu_chain
  have hu_bck := satisfiesBoundaryCond_mono (by omega : k ≤ 2 * k) hu_bc
  rw [inner_weakDeriv_eq_spectral bc le_rfl hu_k hu_bck hv_chain hv_bc]
  rw [← (eigenHilbertBasis bc).repr.inner_map_map, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [RCLike.inner_apply, eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_even_weakDeriv bc k hu_chain hu_bc m]
  ring

private lemma summable_modeEigenvalue_mul_norm_sq_of_weakDerivChain (bc : BoundaryType)
    {n r : ℕ} (hr : r ≤ n) {u : L2UnitInterval} {d : ℕ → L2UnitInterval}
    {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain n u d rep) (hbc : SatisfiesBoundaryCond bc n rep) :
    Summable (fun m : ℕ ↦ modeEigenvalue bc r m * ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) := by
  obtain ⟨w, hw⟩ := exists_spectral_of_weakDerivChain bc r
    (hasWeakDerivChain_mono hr hchain) (satisfiesBoundaryCond_mono hr hbc)
  have hsumm_w : Summable (fun m : ℕ ↦ ‖⟪modeEigenLp bc m, w⟫_ℂ‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr w)
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
      LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] using h.summable
  refine hsumm_w.congr fun m ↦ ?_
  rw [hw m, norm_mul, mul_pow, modeEigenvalue_def, unperturbedEigenvalue_def]
  have hnonneg : 0 ≤ Real.pi * (modeNatIndex bc m : ℝ) := by positivity
  have hnorm : ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ)‖ ^ 2 =
      (Real.pi * (modeNatIndex bc m : ℝ)) ^ (2 * r) := by
    rw [show ((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) =
        (((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hnonneg r), ← pow_mul, mul_comm r 2]
  rw [hnorm]

/-- Sobolev interpolation inequality along a $k$-th order chain satisfying `SatisfiesBoundaryCond`:
for every $r \le k$, $\|d_r\|^2 \le \|u\|^2 + \|d_k\|^2$. -/
theorem norm_sq_weakDeriv_le_add_norm_sq (bc : BoundaryType) {k r : ℕ} (hr : r ≤ k)
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain k u d rep) (hbc : SatisfiesBoundaryCond bc k rep) :
    ‖d r‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖d k‖ ^ 2 := by
  have hd0 : d 0 = u := ((hasWeakDerivChain_def ..).mp hchain).1
  have h0 : ‖u‖ ^ 2 = ∑' m : ℕ, modeEigenvalue bc 0 m * ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 := by
    have h := norm_sq_weakDeriv_eq_spectral bc (Nat.zero_le k) hchain hbc
    rwa [hd0] at h
  rw [norm_sq_weakDeriv_eq_spectral bc hr hchain hbc,
    norm_sq_weakDeriv_eq_spectral bc le_rfl hchain hbc, h0]
  have hs_r := summable_modeEigenvalue_mul_norm_sq_of_weakDerivChain bc hr hchain hbc
  have hs_0 := summable_modeEigenvalue_mul_norm_sq_of_weakDerivChain bc (Nat.zero_le k) hchain hbc
  have hs_k := summable_modeEigenvalue_mul_norm_sq_of_weakDerivChain bc le_rfl hchain hbc
  rw [← hs_0.tsum_add hs_k]
  refine hs_r.tsum_le_tsum (fun m ↦ ?_) (hs_0.add hs_k)
  have hnonneg : 0 ≤ Real.pi * (modeNatIndex bc m : ℝ) := by positivity
  have hpow : modeEigenvalue bc r m ≤ modeEigenvalue bc 0 m + modeEigenvalue bc k m := by
    rw [modeEigenvalue_def, modeEigenvalue_def, modeEigenvalue_def,
      unperturbedEigenvalue_def, unperturbedEigenvalue_def, unperturbedEigenvalue_def,
      mul_zero, pow_zero]
    by_cases h1 : Real.pi * (modeNatIndex bc m : ℝ) ≤ 1
    · have hle : (Real.pi * (modeNatIndex bc m : ℝ)) ^ (2 * r) ≤ 1 := pow_le_one₀ hnonneg h1
      linarith [pow_nonneg hnonneg (2 * k)]
    · have hgt : 1 ≤ Real.pi * (modeNatIndex bc m : ℝ) := le_of_not_ge h1
      have hle : (Real.pi * (modeNatIndex bc m : ℝ)) ^ (2 * r) ≤
          (Real.pi * (modeNatIndex bc m : ℝ)) ^ (2 * k) :=
        pow_le_pow_right₀ hgt (by omega)
      linarith
  have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖⟪modeEigenLp bc m, u⟫_ℂ‖)
  linarith

/-- Full $W_2^k$ Sobolev norm bound: $\sum_{r=0}^k \|d_r\|^2 \le (k + 1)(\|u\|^2 + \|d_k\|^2)$. -/
theorem sum_norm_sq_weakDeriv_le (bc : BoundaryType) (k : ℕ)
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain k u d rep) (hbc : SatisfiesBoundaryCond bc k rep) :
    ∑ r ∈ Finset.range (k + 1), ‖d r‖ ^ 2 ≤ (k + 1 : ℝ) * (‖u‖ ^ 2 + ‖d k‖ ^ 2) := by
  calc ∑ r ∈ Finset.range (k + 1), ‖d r‖ ^ 2
      ≤ ∑ _r ∈ Finset.range (k + 1), (‖u‖ ^ 2 + ‖d k‖ ^ 2) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact norm_sq_weakDeriv_le_add_norm_sq bc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          hchain hbc
    _ = (k + 1 : ℝ) * (‖u‖ ^ 2 + ‖d k‖ ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### Section 2: Reverse Direction and Bidirectional Sobolev–Spectral Equivalence -/

private lemma primitive_of_L2 (w : L2UnitInterval) :
    let F : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t
    ContinuousOn F (Set.Icc (0 : ℝ) 1) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ F (w : ℝ → ℂ) 1 ∧
    F 0 = 0 ∧
    F 1 = ⟪modeEigenLp .neumann 0, w⟫_ℂ ∧
    MemLp F 2 unitIntervalMeasure := by
  have hint : IntegrableOn (w : ℝ → ℂ) (Set.Ioo (0 : ℝ) 1) volume := integrableOn_coeFn_L2' w
  have hint_iv : IntervalIntegrable (w : ℝ → ℂ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
  have hcont : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t) (Set.Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint_iv
      (by simp : (0 : ℝ) ∈ Set.uIcc 0 1)
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t) (w : ℝ → ℂ) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint
  have hF0 : (∫ t in (0 : ℝ)..(0 : ℝ), (w : ℝ → ℂ) t) = 0 := intervalIntegral.integral_same
  have hF1 : (∫ t in (0 : ℝ)..1, (w : ℝ → ℂ) t) = ⟪modeEigenLp .neumann 0, w⟫_ℂ := by
    rw [inner_modeEigenLp_eq_intervalIntegral' .neumann 0 w]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [modeEigenfun_neumann, neumannEigenfun_zero, one_mul]
  have hmemLp : MemLp (fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t) 2 unitIntervalMeasure := by
    let C : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, ‖(w : ℝ → ℂ) t‖
    simp only [unitIntervalMeasure_def]
    have haesm : AEStronglyMeasurable (fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hint_ioc : IntegrableOn (fun t ↦ ‖(w : ℝ → ℂ) t‖) (Set.Ioc (0 : ℝ) 1) volume :=
      (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hint.norm
    have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t‖ ≤ C := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hx' := Set.Ioo_subset_Icc_self hx
      have h1 : ‖∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t‖ ≤ ∫ t in (0 : ℝ)..x, ‖(w : ℝ → ℂ) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx'.1
      have h2 : (∫ t in (0 : ℝ)..x, ‖(w : ℝ → ℂ) t‖) = ∫ t in Set.Ioc 0 x, ‖(w : ℝ → ℂ) t‖ :=
        intervalIntegral.integral_of_le hx'.1
      have h3 : ∫ t in Set.Ioc 0 x, ‖(w : ℝ → ℂ) t‖ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖(w : ℝ → ℂ) t‖ :=
        setIntegral_mono_set hint_ioc (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right hx'.2))
      have h4 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖(w : ℝ → ℂ) t‖ = C :=
        integral_Ioc_eq_integral_Ioo
      linarith
    exact MemLp.of_bound haesm C hbound
  exact ⟨hcont, hw, hF0, hF1, hmemLp⟩

private lemma exists_weakDeriv_dirichlet_step {u w : L2UnitInterval}
    (hw0 : ⟪modeEigenLp .neumann 0, w⟫_ℂ = 0)
    (hwm : ∀ m : ℕ, ⟪modeEigenLp .neumann (m + 1), w⟫_ℂ =
      ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ) :
    ∃ rep : ℝ → ℂ, ContinuousOn rep (Set.Icc (0 : ℝ) 1) ∧
      (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ rep (w : ℝ → ℂ) 1 ∧
      rep 0 = 0 ∧ rep 1 = 0 := by
  let F : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t
  obtain ⟨hcont, hweak, hF0, hF1, hF_memLp⟩ := primitive_of_L2 w
  rw [hw0] at hF1
  let FLp : L2UnitInterval := hF_memLp.toLp F
  have hFLp_ae : (FLp : ℝ → ℂ) =ᵐ[unitIntervalMeasure] F := hF_memLp.coeFn_toLp
  have hFLp_eq : FLp = u := by
    refine (eigenHilbertBasis .dirichlet).repr.injective ?_
    ext m
    rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply]
    have hstep := inner_neumann_succ_weakDeriv hcont hFLp_ae hweak ⟨hF0, hF1⟩ m
    rw [hwm m] at hstep
    have hpi : ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_left_cancel₀ hpi hstep.symm
  refine ⟨F, hcont, ?_, hweak, hF0, hF1⟩
  rwa [← hFLp_eq]

private lemma exists_weakDeriv_neumann_step {u w : L2UnitInterval}
    (hwm : ∀ m : ℕ, ⟪modeEigenLp .dirichlet m, w⟫_ℂ =
      -((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ) :
    ∃ rep : ℝ → ℂ, ContinuousOn rep (Set.Icc (0 : ℝ) 1) ∧
      (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ rep (w : ℝ → ℂ) 1 := by
  let F0 : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → ℂ) t
  obtain ⟨hcont0, hweak0, _, _, hF0_memLp⟩ := primitive_of_L2 w
  let F0Lp : L2UnitInterval := hF0_memLp.toLp F0
  have hF0Lp_ae : (F0Lp : ℝ → ℂ) =ᵐ[unitIntervalMeasure] F0 := hF0_memLp.coeFn_toLp
  let c : ℂ := ⟪modeEigenLp .neumann 0, u⟫_ℂ - ⟪modeEigenLp .neumann 0, F0Lp⟫_ℂ
  let F : ℝ → ℂ := fun x ↦ c + F0 x
  have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_const.add hcont0
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      F (w : ℝ → ℂ) 1 := by
    have hc : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (fun _ : ℝ ↦ c) (0 : ℝ → ℂ) 1 := TauCeti.hasWeakLineDerivOn_const c
    exact (hc.add hweak0).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  let FLp : L2UnitInterval := c • modeEigenLp .neumann 0 + F0Lp
  have hFLp_ae : (FLp : ℝ → ℂ) =ᵐ[unitIntervalMeasure] F := by
    filter_upwards [Lp.coeFn_add (c • modeEigenLp .neumann 0) F0Lp,
      Lp.coeFn_smul c (modeEigenLp .neumann 0), coeFn_modeEigenLp .neumann 0, hF0Lp_ae]
      with x hadd hsmul he0 hF0
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, he0, modeEigenfun_neumann, neumannEigenfun_zero,
      smul_eq_mul, mul_one, hF0]
  have hFLp_eq : FLp = u := by
    refine (eigenHilbertBasis .neumann).repr.injective ?_
    ext m
    rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply]
    cases m with
    | zero =>
      dsimp only [FLp, c]
      rw [inner_add_right, inner_smul_right, inner_modeEigenLp_self, mul_one, sub_add_cancel]
    | succ m' =>
      have hstep := inner_dirichlet_weakDeriv hcont hFLp_ae hweak m'
      rw [hwm m'] at hstep
      have hpi : -((Real.pi * ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity))
      exact mul_left_cancel₀ hpi hstep.symm
  refine ⟨F, hcont, ?_, hweak⟩
  rwa [← hFLp_eq]

private lemma memℓp_subpower_of_spectral (bc : BoundaryType) {n r : ℕ} (hr : r ≤ n)
    {u w : L2UnitInterval}
    (hw : ∀ m : ℕ, ⟪modeEigenLp bc m, w⟫_ℂ =
      ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ) :
    Memℓp (fun m : ℕ ↦ ((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) *
      ⟪modeEigenLp bc m, u⟫_ℂ) 2 := by
  have hsumm_w : Summable (fun m : ℕ ↦ ‖⟪modeEigenLp bc m, w⟫_ℂ‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr w)
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
      LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] using h.summable
  have hsumm_u : Summable (fun m : ℕ ↦ ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr u)
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
      LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] using h.summable
  have hle : ∀ m : ℕ,
      ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 ≤
        ‖⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2 + ‖⟪modeEigenLp bc m, w⟫_ℂ‖ ^ 2 := by
    intro m
    rw [hw m, norm_mul, norm_mul,
      mul_pow ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ)‖,
      mul_pow ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ)‖]
    have hbase : ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ)‖ ^ 2 ≤
        1 + ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ)‖ ^ 2 := by
      have hnonneg : 0 ≤ Real.pi * (modeNatIndex bc m : ℝ) := by positivity
      have hnorm : ∀ s : ℕ, ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ s : ℂ)‖ =
          (Real.pi * (modeNatIndex bc m : ℝ)) ^ s := fun s ↦ by
        rw [show ((Real.pi * (modeNatIndex bc m : ℝ)) ^ s : ℂ) =
            (((Real.pi * (modeNatIndex bc m : ℝ)) ^ s : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hnonneg s)]
      rw [hnorm r, hnorm n]
      by_cases h1 : Real.pi * (modeNatIndex bc m : ℝ) ≤ 1
      · have : (Real.pi * (modeNatIndex bc m : ℝ)) ^ r ≤ 1 := pow_le_one₀ hnonneg h1
        have hsq : ((Real.pi * (modeNatIndex bc m : ℝ)) ^ r) ^ 2 ≤ 1 := by
          nlinarith [pow_nonneg hnonneg r]
        linarith [sq_nonneg ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n)]
      · have hgt : 1 ≤ Real.pi * (modeNatIndex bc m : ℝ) := le_of_not_ge h1
        have hp : (Real.pi * (modeNatIndex bc m : ℝ)) ^ r ≤
            (Real.pi * (modeNatIndex bc m : ℝ)) ^ n := pow_le_pow_right₀ hgt hr
        have hsq : ((Real.pi * (modeNatIndex bc m : ℝ)) ^ r) ^ 2 ≤
            ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hnonneg r) hp 2
        linarith
    have hmul := mul_le_mul_of_nonneg_right hbase (sq_nonneg ‖⟪modeEigenLp bc m, u⟫_ℂ‖)
    linarith
  have hsumm : Summable (fun m : ℕ ↦
      ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hsumm_u.add hsumm_w)
  refine memℓp_gen' (C := ∑' m : ℕ,
    ‖((Real.pi * (modeNatIndex bc m : ℝ)) ^ r : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ‖ ^ 2) fun s ↦ ?_
  simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
    hsumm.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)

/-- Reverse direction: any $u \in L^2(0, 1)$ with square-summable weighted Fourier coefficients
of order $n$ admits an $n$-th order weak-derivative chain $(d, \mathrm{rep})$ in $L^2(0, 1)$
satisfying `SatisfiesBoundaryCond bc n rep`. -/
theorem exists_weakDerivChain_of_spectral (bc : BoundaryType) (n : ℕ)
    {u : L2UnitInterval}
    (hspec : ∃ w : L2UnitInterval, ∀ m : ℕ,
      ⟪modeEigenLp bc m, w⟫_ℂ =
        ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ) :
    ∃ d : ℕ → L2UnitInterval, ∃ rep : ℕ → ℝ → ℂ,
      HasWeakDerivChain n u d rep ∧ SatisfiesBoundaryCond bc n rep := by
  obtain ⟨w, hw⟩ := hspec
  let coeff : ℕ → ℕ → ℂ := fun r m ↦
    if r ≤ n then weakDerivFourierCoeff bc r u m else 0
  have hcoeff_mem : ∀ r : ℕ, Memℓp (coeff r) 2 := fun r ↦ by
    by_cases hr : r ≤ n
    · have hbase := memℓp_subpower_of_spectral bc hr hw
      cases bc with
      | dirichlet =>
        have hsumm_base : Summable (fun m : ℕ ↦
            ‖((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ‖ ^ 2) := by
          have h := lp.hasSum_norm (p := 2) (by norm_num) (⟨_, hbase⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
          simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
            modeNatIndex_dirichlet] using h.summable
        by_cases hev : Even r
        · have hsumm : Summable (fun m : ℕ ↦ ‖coeff r m‖ ^ 2) := by
            refine hsumm_base.congr fun m ↦ ?_
            simp only [coeff, weakDerivFourierCoeff_def, hr, hev, ↓reduceIte, mul_assoc,
              norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine memℓp_gen' (C := ∑' m : ℕ, ‖coeff r m‖ ^ 2) fun s ↦ ?_
          simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
            hsumm.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
        · have hsumm : Summable (fun m : ℕ ↦ ‖coeff r m‖ ^ 2) := by
            rw [← summable_nat_add_iff 1]
            refine hsumm_base.congr fun m ↦ ?_
            simp only [coeff, weakDerivFourierCoeff_def, hr, hev, ↓reduceIte, mul_assoc,
              norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine memℓp_gen' (C := ∑' m : ℕ, ‖coeff r m‖ ^ 2) fun s ↦ ?_
          simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
            hsumm.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
      | neumann =>
        have hsumm_base : Summable (fun m : ℕ ↦
            ‖((Real.pi * (m : ℝ)) ^ r : ℂ) * ⟪modeEigenLp .neumann m, u⟫_ℂ‖ ^ 2) := by
          have h := lp.hasSum_norm (p := 2) (by norm_num) (⟨_, hbase⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
          simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two,
            modeNatIndex_neumann] using h.summable
        have hsumm_shift : Summable (fun m : ℕ ↦
            ‖((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
              ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ‖ ^ 2) :=
          (summable_nat_add_iff 1).mpr hsumm_base
        by_cases hev : Even r
        · have hsumm : Summable (fun m : ℕ ↦ ‖coeff r m‖ ^ 2) := by
            rw [← summable_nat_add_iff 1]
            refine hsumm_shift.congr fun m ↦ ?_
            simp only [coeff, weakDerivFourierCoeff_def, hr, hev, ↓reduceIte, mul_assoc,
              norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine memℓp_gen' (C := ∑' m : ℕ, ‖coeff r m‖ ^ 2) fun s ↦ ?_
          simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
            hsumm.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
        · have hsumm : Summable (fun m : ℕ ↦ ‖coeff r m‖ ^ 2) := by
            refine hsumm_shift.congr fun m ↦ ?_
            simp only [coeff, weakDerivFourierCoeff_def, hr, hev, ↓reduceIte, mul_assoc,
              norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine memℓp_gen' (C := ∑' m : ℕ, ‖coeff r m‖ ^ 2) fun s ↦ ?_
          simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
            hsumm.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    · have hzero : coeff r = 0 := by
        ext m; simp [coeff, hr]
      rw [hzero]
      exact (0 : lp (fun _ : ℕ ↦ ℂ) 2).2
  let d : ℕ → L2UnitInterval := fun r ↦
    (eigenHilbertBasis (shiftedBoundaryType bc r)).repr.symm ⟨coeff r, hcoeff_mem r⟩
  have hd_inner : ∀ r m, ⟪modeEigenLp (shiftedBoundaryType bc r) m, d r⟫_ℂ =
      coeff r m := fun r m ↦ by
    rw [← eigenHilbertBasis_repr_apply, LinearIsometryEquiv.apply_symm_apply]
  cases bc with
  | dirichlet =>
    have hd0 : d 0 = u := by
      refine (eigenHilbertBasis .dirichlet).repr.injective ?_
      ext m
      rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply]
      have h := hd_inner 0 m
      simp only [shiftedBoundaryType_zero, coeff, weakDerivFourierCoeff_def, Nat.zero_le,
        Even.zero, ↓reduceIte, Nat.zero_div, pow_zero, one_mul] at h
      exact h
    have hstep : ∀ r < n, ∃ rep_r : ℝ → ℂ,
        ContinuousOn rep_r (Set.Icc (0 : ℝ) 1) ∧
        (d r : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep_r ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          rep_r (d (r + 1) : ℝ → ℂ) 1 ∧
        (Even r → rep_r 0 = 0 ∧ rep_r 1 = 0) := by
      intro r hr
      by_cases hev : Even r
      · have hodd1 : ¬ Even (r + 1) := fun h ↦ Nat.even_add_one.mp h hev
        have hsh_r : shiftedBoundaryType .dirichlet r = .dirichlet := by
          simp [shiftedBoundaryType_def, hev]
        have hsh_r1 : shiftedBoundaryType .dirichlet (r + 1) = .neumann := by
          simp [shiftedBoundaryType_def, hodd1]
        have hw0 : ⟪modeEigenLp .neumann 0, d (r + 1)⟫_ℂ = 0 := by
          rw [← hsh_r1, hd_inner]
          simp [coeff, weakDerivFourierCoeff_def, Nat.succ_le_of_lt hr, hodd1]
        have hwm : ∀ m : ℕ, ⟪modeEigenLp .neumann (m + 1), d (r + 1)⟫_ℂ =
            ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .dirichlet m, d r⟫_ℂ := by
          intro m
          have h1 := hd_inner (r + 1) (m + 1)
          have h2 := hd_inner r m
          rw [hsh_r1] at h1
          rw [hsh_r] at h2
          rw [h1, h2]
          simp only [coeff, weakDerivFourierCoeff_def, Nat.succ_le_of_lt hr, hr.le, hev, hodd1,
            ↓reduceIte]
          rcases hev with ⟨j, rfl⟩
          have hd1 : (j + j + 1) / 2 = j := by omega
          have hd2 : (j + j) / 2 = j := by omega
          rw [hd1, hd2, pow_succ]
          push_cast
          ring
        obtain ⟨rep_r, hcont, hae, hwk, h0, h1⟩ := exists_weakDeriv_dirichlet_step hw0 hwm
        exact ⟨rep_r, hcont, hae, hwk, fun _ ↦ ⟨h0, h1⟩⟩
      · have hev1 : Even (r + 1) := Nat.even_add_one.mpr hev
        have hsh_r : shiftedBoundaryType .dirichlet r = .neumann := by
          simp [shiftedBoundaryType_def, hev]
        have hsh_r1 : shiftedBoundaryType .dirichlet (r + 1) = .dirichlet := by
          simp [shiftedBoundaryType_def, hev1]
        have hwm : ∀ m : ℕ, ⟪modeEigenLp .dirichlet m, d (r + 1)⟫_ℂ =
            -((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .neumann (m + 1), d r⟫_ℂ := by
          intro m
          have h1 := hd_inner (r + 1) m
          have h2 := hd_inner r (m + 1)
          rw [hsh_r1] at h1
          rw [hsh_r] at h2
          rw [h1, h2]
          simp only [coeff, weakDerivFourierCoeff_def, Nat.succ_le_of_lt hr, hr.le, hev, hev1,
            ↓reduceIte]
          rcases Nat.not_even_iff_odd.mp hev with ⟨j, rfl⟩
          have hd1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
          have hd2 : (2 * j + 1) / 2 = j := by omega
          rw [hd1, hd2, pow_succ, pow_succ]
          push_cast
          ring
        obtain ⟨rep_r, hcont, hae, hwk⟩ := exists_weakDeriv_neumann_step hwm
        exact ⟨rep_r, hcont, hae, hwk, fun h ↦ (hev h).elim⟩
    let rep : ℕ → ℝ → ℂ := fun r ↦
      if hr : r < n then Classical.choose (hstep r hr) else fun _ ↦ 0
    refine ⟨d, rep, ?_, ?_⟩
    · rw [hasWeakDerivChain_def]
      refine ⟨hd0, fun r hr ↦ ?_⟩
      simp only [rep, hr, ↓reduceDIte]
      have hspec := Classical.choose_spec (hstep r hr)
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    · rw [satisfiesBoundaryCond_def]
      intro j hj
      simp only [rep, hj, ↓reduceDIte]
      exact (Classical.choose_spec (hstep (2 * j) hj)).2.2.2 (even_two_mul j)
  | neumann =>
    have hd0 : d 0 = u := by
      refine (eigenHilbertBasis .neumann).repr.injective ?_
      ext m
      rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply]
      have h := hd_inner 0 m
      cases m with
      | zero =>
        simp only [shiftedBoundaryType_zero, coeff, weakDerivFourierCoeff_def, Nat.zero_le,
          Even.zero, ↓reduceIte] at h
        exact h
      | succ m' =>
        simp only [shiftedBoundaryType_zero, coeff, weakDerivFourierCoeff_def, Nat.zero_le,
          Even.zero, ↓reduceIte, Nat.zero_div, pow_zero, one_mul] at h
        exact h
    have hstep : ∀ r < n, ∃ rep_r : ℝ → ℂ,
        ContinuousOn rep_r (Set.Icc (0 : ℝ) 1) ∧
        (d r : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep_r ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          rep_r (d (r + 1) : ℝ → ℂ) 1 ∧
        (Odd r → rep_r 0 = 0 ∧ rep_r 1 = 0) := by
      intro r hr
      by_cases hev : Even r
      · have hodd1 : ¬ Even (r + 1) := fun h ↦ Nat.even_add_one.mp h hev
        have hsh_r : shiftedBoundaryType .neumann r = .neumann := by
          simp [shiftedBoundaryType_def, hev]
        have hsh_r1 : shiftedBoundaryType .neumann (r + 1) = .dirichlet := by
          simp [shiftedBoundaryType_def, hodd1]
        have hwm : ∀ m : ℕ, ⟪modeEigenLp .dirichlet m, d (r + 1)⟫_ℂ =
            -((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .neumann (m + 1), d r⟫_ℂ := by
          intro m
          have h1 := hd_inner (r + 1) m
          have h2 := hd_inner r (m + 1)
          rw [hsh_r1] at h1
          rw [hsh_r] at h2
          rw [h1, h2]
          simp only [coeff, weakDerivFourierCoeff_def, Nat.succ_le_of_lt hr, hr.le, hev, hodd1,
            ↓reduceIte]
          rcases hev with ⟨j, rfl⟩
          have hd1 : (j + j + 1) / 2 = j := by omega
          have hd2 : (j + j) / 2 = j := by omega
          rw [hd1, hd2, pow_succ, pow_succ]
          push_cast
          ring
        obtain ⟨rep_r, hcont, hae, hwk⟩ := exists_weakDeriv_neumann_step hwm
        exact ⟨rep_r, hcont, hae, hwk, fun hodd ↦ (Nat.not_even_iff_odd.mpr hodd hev).elim⟩
      · have hodd_r : Odd r := Nat.not_even_iff_odd.mp hev
        have hev1 : Even (r + 1) := Nat.even_add_one.mpr hev
        have hsh_r : shiftedBoundaryType .neumann r = .dirichlet := by
          simp [shiftedBoundaryType_def, hev]
        have hsh_r1 : shiftedBoundaryType .neumann (r + 1) = .neumann := by
          simp [shiftedBoundaryType_def, hev1]
        have hw0 : ⟪modeEigenLp .neumann 0, d (r + 1)⟫_ℂ = 0 := by
          rw [← hsh_r1, hd_inner]
          simp [coeff, weakDerivFourierCoeff_def, Nat.succ_le_of_lt hr, hev1]
        have hwm : ∀ m : ℕ, ⟪modeEigenLp .neumann (m + 1), d (r + 1)⟫_ℂ =
            ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .dirichlet m, d r⟫_ℂ := by
          intro m
          have h1 := hd_inner (r + 1) (m + 1)
          have h2 := hd_inner r m
          rw [hsh_r1] at h1
          rw [hsh_r] at h2
          rw [h1, h2]
          simp only [coeff, weakDerivFourierCoeff_def, Nat.succ_le_of_lt hr, hr.le, hev, hev1,
            ↓reduceIte]
          rcases hodd_r with ⟨j, rfl⟩
          have hd1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
          have hd2 : (2 * j + 1) / 2 = j := by omega
          rw [hd1, hd2, pow_succ]
          push_cast
          ring
        obtain ⟨rep_r, hcont, hae, hwk, h0, h1⟩ := exists_weakDeriv_dirichlet_step hw0 hwm
        exact ⟨rep_r, hcont, hae, hwk, fun _ ↦ ⟨h0, h1⟩⟩
    let rep : ℕ → ℝ → ℂ := fun r ↦
      if hr : r < n then Classical.choose (hstep r hr) else fun _ ↦ 0
    refine ⟨d, rep, ?_, ?_⟩
    · rw [hasWeakDerivChain_def]
      refine ⟨hd0, fun r hr ↦ ?_⟩
      simp only [rep, hr, ↓reduceDIte]
      have hspec := Classical.choose_spec (hstep r hr)
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    · rw [satisfiesBoundaryCond_def]
      intro j hj
      simp only [rep, hj, ↓reduceDIte]
      exact (Classical.choose_spec (hstep (2 * j + 1) hj)).2.2.2 ⟨j, rfl⟩

/-- Exact bidirectional equivalence between existence of an $n$-th order Sobolev weak-derivative
chain satisfying `SatisfiesBoundaryCond bc n` and square-summable Fourier decay of order $n$. -/
theorem exists_weakDerivChain_iff_spectral (bc : BoundaryType) (n : ℕ)
    (u : L2UnitInterval) :
    (∃ d : ℕ → L2UnitInterval, ∃ rep : ℕ → ℝ → ℂ,
      HasWeakDerivChain n u d rep ∧ SatisfiesBoundaryCond bc n rep) ↔
      ∃ w : L2UnitInterval, ∀ m : ℕ,
        ⟪modeEigenLp bc m, w⟫_ℂ =
          ((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ :=
  ⟨fun ⟨_, _, hchain, hbc⟩ ↦ exists_spectral_of_weakDerivChain bc n hchain hbc,
    exists_weakDerivChain_of_spectral bc n⟩

/-- Every eigenmode $e_m$ admits an $n$-th order weak-derivative chain satisfying
`SatisfiesBoundaryCond bc n`. -/
theorem modeEigenLp_hasWeakDerivChain (bc : BoundaryType) (n m : ℕ) :
    ∃ d : ℕ → L2UnitInterval, ∃ rep : ℕ → ℝ → ℂ,
      HasWeakDerivChain n (modeEigenLp bc m) d rep ∧ SatisfiesBoundaryCond bc n rep := by
  rw [exists_weakDerivChain_iff_spectral]
  refine ⟨((Real.pi * (modeNatIndex bc m : ℝ)) ^ n : ℂ) • modeEigenLp bc m, fun l ↦ ?_⟩
  rw [inner_smul_right]
  by_cases hlm : l = m
  · subst hlm; rfl
  · rw [inner_modeEigenLp_of_ne bc hlm, mul_zero, mul_zero]

/-! ### Section 3: Exact Identification of $\mathfrak{D}(\mathcal{A})$, $\mathcal{A}$, and
$\mathfrak{D}(\mathfrak{h}^\alpha)$ -/

/-- The operator domain $\mathfrak{D}(\mathcal{A})$ (`unperturbedOpDomain bc k`) coincides
with the $2k$-th order Sobolev space $W_2^{2k}(0, 1)$ subject to the Dirichlet or Neumann
boundary conditions of order $< 2k$ (Section 2, lines 135–141). -/
theorem mem_unperturbedOpDomain_iff_exists_weakDerivChain (bc : BoundaryType) (k : ℕ)
    (u : L2UnitInterval) :
    u ∈ unperturbedOpDomain bc k ↔
      ∃ d : ℕ → L2UnitInterval, ∃ rep : ℕ → ℝ → ℂ,
        HasWeakDerivChain (2 * k) u d rep ∧ SatisfiesBoundaryCond bc (2 * k) rep := by
  rw [mem_unperturbedOpDomain_iff, exists_weakDerivChain_iff_spectral]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, fun m ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, fun m ↦ ?_⟩⟩
  · rw [hw m, modeEigenvalue_def, unperturbedEigenvalue_def]
    push_cast
    rfl
  · rw [hw m, modeEigenvalue_def, unperturbedEigenvalue_def]
    push_cast
    rfl

/-- For every $2k$-th order weak-derivative chain $(d, \mathrm{rep})$ of $u \in L^2(0, 1)$
satisfying `SatisfiesBoundaryCond bc (2 * k)`, $u \in \mathfrak{D}(\mathcal{A})$ and
$\mathcal{A} u = (-1)^k u^{(2k)}$ (Section 2, line 134). -/
theorem unperturbedOp_eq_of_weakDerivChain (bc : BoundaryType) (k : ℕ)
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain (2 * k) u d rep)
    (hbc : SatisfiesBoundaryCond bc (2 * k) rep) :
    ∃ hu : u ∈ (unperturbedOp bc k).domain,
      unperturbedOp bc k ⟨u, hu⟩ = (-1 : ℂ) ^ k • d (2 * k) := by
  have hu : u ∈ (unperturbedOp bc k).domain := by
    rw [unperturbedOp_domain, mem_unperturbedOpDomain_iff_exists_weakDerivChain]
    exact ⟨d, rep, hchain, hbc⟩
  refine ⟨hu, ?_⟩
  rw [unperturbedOp_eq_iff]
  exact inner_modeEigenLp_even_weakDeriv bc k hchain hbc

/-- The form domain $\mathfrak{D}(\mathfrak{h}^\alpha)$ (`formDomain bc k`) coincides with the
$k$-th order Sobolev space $W_2^k(0, 1)$ subject to the essential boundary conditions of order
$< k$. -/
theorem mem_formDomain_iff_exists_weakDerivChain (bc : BoundaryType) (k : ℕ)
    (u : L2UnitInterval) :
    u ∈ formDomain bc k ↔
      ∃ d : ℕ → L2UnitInterval, ∃ rep : ℕ → ℝ → ℂ,
        HasWeakDerivChain k u d rep ∧ SatisfiesBoundaryCond bc k rep := by
  rw [mem_formDomain_iff, exists_weakDerivChain_iff_spectral]

/-- On $k$-th order weak-derivative chains $(d_u, \mathrm{rep}_u)$ and $(d_v, \mathrm{rep}_v)$
satisfying `SatisfiesBoundaryCond bc k`, the sesquilinear form `delaySesquilinearForm` equals
$(u^{(k)}, v^{(k)})_{L^2(0, 1)} + (V\mathcal{L}(\alpha) u, v)_{L^2(0, 1)}$ (Equation `(2.3)`,
line 182). -/
theorem delaySesquilinearForm_eq_of_weakDerivChain (bc : BoundaryType) (k : ℕ)
    (V : ℝ → ℂ) (α : ℝ)
    {u v : L2UnitInterval} {du dv : ℕ → L2UnitInterval} {rep_u rep_v : ℕ → ℝ → ℂ}
    (hu_chain : HasWeakDerivChain k u du rep_u) (hu_bc : SatisfiesBoundaryCond bc k rep_u)
    (hv_chain : HasWeakDerivChain k v dv rep_v) (hv_bc : SatisfiesBoundaryCond bc k rep_v) :
    ∃ (hu : u ∈ formDomain bc k) (hv : v ∈ formDomain bc k),
      delaySesquilinearForm bc k V α ⟨u, hu⟩ ⟨v, hv⟩ =
        ⟪dv k, du k⟫_ℂ - ⟪v, perturbationOp V α u⟫_ℂ := by
  have hu : u ∈ formDomain bc k :=
    (mem_formDomain_iff_exists_weakDerivChain bc k u).mpr ⟨du, rep_u, hu_chain, hu_bc⟩
  have hv : v ∈ formDomain bc k :=
    (mem_formDomain_iff_exists_weakDerivChain bc k v).mpr ⟨dv, rep_v, hv_chain, hv_bc⟩
  refine ⟨hu, hv, ?_⟩
  rw [delaySesquilinearForm_def,
    inner_weakDeriv_eq_spectral bc le_rfl hu_chain hu_bc hv_chain hv_bc,
    ← (eigenHilbertBasis bc).repr.inner_map_map, lp.inner_eq_tsum]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [RCLike.inner_apply, eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_formDerivMap, inner_modeEigenLp_formDerivMap,
    modeEigenvalue_def, unperturbedEigenvalue_def,
    show (((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ)) =
      (((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℝ) : ℂ) by push_cast; rfl,
    map_mul, Complex.conj_ofReal]
  push_cast
  rw [pow_mul, sq]
  ring

end Papers.arxiv_2606_21263
