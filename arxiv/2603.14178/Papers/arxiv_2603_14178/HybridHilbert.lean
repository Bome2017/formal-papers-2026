module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.EnergySpace

/-!
# Hilbert Space Structure on $\mathcal{H}_\alpha(\mathbb{T})$ and Product-Norm Equivalence

This module endows $\mathcal{H}_\alpha(\mathbb{T})$ (`HybridSpace N α`) with the real Hilbert
space structure induced by the inner product
$\langle u, \varphi \rangle_{\mathcal{H}_\alpha(\mathbb{T})} =
\langle u, \varphi \rangle_{L^2(\mathbb{T}, \mu)} + \mathfrak{a}(u, \varphi)$ and proves Lemma 2.2
(equivalence of $\|u\|_{\mathcal{H}_\alpha(\mathbb{T})}^2$ with the product norm
$\|v\|_{H^\alpha(0, 1)}^2 + \sum_{k=2}^{N+1} |a_k|^2$ and completeness) from Section 2.1 of
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional
variational problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).

## Main declarations

- **Energy positivity and bilinearity**:
  - `Papers.«arxiv-2603.14178».hybridEnergy_nonneg`,
    `Papers.«arxiv-2603.14178».hybridBilin_comm`,
    `Papers.«arxiv-2603.14178».hybridBilin_add_left`,
    `Papers.«arxiv-2603.14178».hybridBilin_smul_left`,
    `Papers.«arxiv-2603.14178».hybridEnergy_le_product_all`,
    `Papers.«arxiv-2603.14178».hybridEnergy_le_product`.
- **Hilbert space structure and Lemma 2.2**:
  - `Papers.«arxiv-2603.14178».HybridSpace.instInner`,
    `Papers.«arxiv-2603.14178».HybridSpace.instNormedAddCommGroup`,
    `Papers.«arxiv-2603.14178».HybridSpace.instInnerProductSpace`,
    `Papers.«arxiv-2603.14178».HybridSpace.inner_eq`,
    `Papers.«arxiv-2603.14178».HybridSpace.norm_sq_eq`.
  - `Papers.«arxiv-2603.14178».product_norm_equiv`,
    `Papers.«arxiv-2603.14178».HybridSpace.toProductHilbertLinearEquiv`,
    `Papers.«arxiv-2603.14178».HybridSpace.toProductHilbertCLE`,
    `Papers.«arxiv-2603.14178».HybridSpace.instCompleteSpace`.

## Source correspondence

Formalizes Definition 2.1 (`\label{eq:def-Hnorm}`, `A_non_local_transmission.tex`, lines 149–159)
and Lemma 2.2 (`\label{lem:product-norm}`, `A_non_local_transmission.tex`, lines 165–176) of
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional
variational problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Nonnegativity, bilinearity, and upper product bound for $\mathcal{E}_\alpha$ -/

theorem hybridEnergy_nonneg {N : ℕ} (α : ℝ) (u : HybridSpace N α) : 0 ≤ hybridEnergy α u := by
  have hcc : 0 ≤ energyCC α u.cont := by
    rw [energyCC_def]
    exact gagliardoSeminormSq_nonneg α _ u.cont
  have hcd : 0 ≤ energyCD α u := by
    rw [energyCD_def]
    exact Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  have hdd : 0 ≤ energyDD α u.disc := by
    rw [energyDD_def]
    exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  rw [hybridEnergy_decomposition]
  linarith

theorem hybridBilin_comm {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    hybridBilin α u φ = hybridBilin α φ u := by
  rw [hybridBilin_def, hybridBilin_def]
  congr 1 with p
  ring

theorem hybridBilin_add_left {N : ℕ} (α : ℝ) (u₁ u₂ φ : HybridSpace N α) :
    hybridBilin α (u₁ + u₂) φ = hybridBilin α u₁ φ + hybridBilin α u₂ φ := by
  rw [hybridBilin_def, hybridBilin_def, hybridBilin_def,
    ← integral_add (integrable_hybridBilin_kernel α u₁ φ) (integrable_hybridBilin_kernel α u₂ φ)]
  refine integral_congr_ae ?_
  have hsum_ae : ((u₁ + u₂).toHybridL2 : ℝ → ℝ) =ᵐ[hybridMeasure N]
      (u₁.toHybridL2 : ℝ → ℝ) + (u₂.toHybridL2 : ℝ → ℝ) := by
    rw [HybridSpace.toHybridL2_add]
    exact Lp.coeFn_add u₁.toHybridL2 u₂.toHybridL2
  have hp1 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := hybridMeasure N) (ν := hybridMeasure N)) hsum_ae
  have hp2 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd (μ := hybridMeasure N) (ν := hybridMeasure N)) hsum_ae
  filter_upwards [hp1, hp2] with p h1 h2
  rw [h1, h2, Pi.add_apply, Pi.add_apply, ← mul_add]
  congr 1
  ring

theorem hybridBilin_smul_left {N : ℕ} (α : ℝ) (c : ℝ) (u φ : HybridSpace N α) :
    hybridBilin α (c • u) φ = c * hybridBilin α u φ := by
  rw [hybridBilin_def, hybridBilin_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hsmul_ae : ((c • u).toHybridL2 : ℝ → ℝ) =ᵐ[hybridMeasure N]
      c • (u.toHybridL2 : ℝ → ℝ) := by
    rw [HybridSpace.toHybridL2_smul]
    exact Lp.coeFn_smul c u.toHybridL2
  have hp1 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := hybridMeasure N) (ν := hybridMeasure N)) hsmul_ae
  have hp2 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd (μ := hybridMeasure N) (ν := hybridMeasure N)) hsmul_ae
  filter_upwards [hp1, hp2] with p h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma inv_rpow_le_max {N : ℕ} (α : ℝ) {d : ℝ} (h1 : 1 ≤ d) (hle : d ≤ (N : ℝ) + 1) :
    (d ^ (1 + 2 * α))⁻¹ ≤ max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α))) := by
  rcases le_total (0 : ℝ) (1 + 2 * α) with hnonneg | hnonpos
  · exact (inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hnonneg)).trans (le_max_left _ _)
  · have hpos : 0 < d := zero_lt_one.trans_le h1
    have hrpow : ((N : ℝ) + 1) ^ (1 + 2 * α) ≤ d ^ (1 + 2 * α) :=
      Real.rpow_le_rpow_of_nonpos hpos hle hnonpos
    have hinv : (d ^ (1 + 2 * α))⁻¹ ≤ (((N : ℝ) + 1) ^ (1 + 2 * α))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hrpow
    exact (hinv.trans_eq (Real.rpow_neg (by positivity) _).symm).trans (le_max_right _ _)

private lemma energyCD_le_mul_sum_integral {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    energyCD α u ≤
      max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α))) *
        ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 := by
  let K : ℝ := max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α)))
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  rw [energyCD_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq_int : Integrable (fun x : ℝ ↦ |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀ := by
    have hlp : MemLp (fun x : ℝ ↦ u.disc i - (u.cont.toLp : ℝ → ℝ) x) 2 μ₀ :=
      (memLp_const _).sub (Lp.memLp u.cont.toLp)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
      hlp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hk := hybridNodeNat_mem_hybridDiscreteNodes i
  have hdiv_int : Integrable
      (fun x : ℝ ↦
        |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α)) μ₀ := by
    refine (integrable_interface_fiber hk u u).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [u.coeff_hybridNodeNat i, natCast_hybridNodeNat, ← hybridNode_def, ← sq, sq_abs]
  rw [← integral_const_mul]
  refine integral_mono_ae hdiv_int (hsq_int.const_mul K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxIcc := Set.Ioo_subset_Icc_self hx
  have hinv : (|hybridNode i - x| ^ (1 + 2 * α))⁻¹ ≤ K :=
    inv_rpow_le_max α (one_le_abs_hybridNode_sub i hxIcc) (abs_hybridNode_sub_le i hxIcc)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- General upper bound for the hybrid energy in terms of the product norm, valid for all
`α : ℝ`. -/
theorem hybridEnergy_le_product_all {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    hybridEnergy α u ≤
      energyCC α u.cont +
        max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α))) *
          (4 * (N : ℝ) * ‖u.cont.toLp‖ ^ 2 + 8 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2) := by
  let K : ℝ := max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α)))
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hcd_le := energyCD_le_mul_sum_integral α u
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hcd_quad :
      (∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) ≤
        2 * ∑ i : Fin N, |u.disc i| ^ 2 + 2 * (N : ℝ) * ‖u.cont.toLp‖ ^ 2 := by
    have hpt : ∀ i : Fin N,
        (∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) ≤
          2 * |u.disc i| ^ 2 + 2 * ‖u.cont.toLp‖ ^ 2 := by
      intro i
      have h_int1 : Integrable (fun _ : ℝ ↦ 2 * |u.disc i| ^ 2) μ₀ := integrable_const _
      have h_int2 : Integrable (fun x : ℝ ↦ 2 * |(u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀ := by
        have hlp_int : Integrable (fun x : ℝ ↦ |(u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀ := by
          simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
            (Lp.memLp u.cont.toLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        exact hlp_int.const_mul 2
      have h_int_lhs : Integrable (fun x : ℝ ↦ |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀ := by
        have hlp : MemLp (fun x : ℝ ↦ u.disc i - (u.cont.toLp : ℝ → ℝ) x) 2 μ₀ :=
          (memLp_const _).sub (Lp.memLp u.cont.toLp)
        simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
          hlp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have h_bound : ∀ x : ℝ, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 ≤
          2 * |u.disc i| ^ 2 + 2 * |(u.cont.toLp : ℝ → ℝ) x| ^ 2 := by
        intro x
        rw [sq_abs, sq_abs, sq_abs]
        nlinarith [sq_nonneg (u.disc i + (u.cont.toLp : ℝ → ℝ) x)]
      calc ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2
          ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
              (2 * |u.disc i| ^ 2 + 2 * |(u.cont.toLp : ℝ → ℝ) x| ^ 2) :=
            integral_mono h_int_lhs (h_int1.add h_int2) h_bound
        _ = (∫ _ in Set.Ioo (0 : ℝ) 1, 2 * |u.disc i| ^ 2) +
              ∫ x in Set.Ioo (0 : ℝ) 1, 2 * |(u.cont.toLp : ℝ → ℝ) x| ^ 2 :=
            integral_add h_int1 h_int2
        _ = 2 * |u.disc i| ^ 2 + 2 * ‖u.cont.toLp‖ ^ 2 := by
            dsimp only [μ₀]
            rw [setIntegral_const, Measure.real, Real.volume_Ioo]
            norm_num
            rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    calc (∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2)
        ≤ ∑ i : Fin N, (2 * |u.disc i| ^ 2 + 2 * ‖u.cont.toLp‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * ∑ i : Fin N, |u.disc i| ^ 2 + 2 * (N : ℝ) * ‖u.cont.toLp‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdd_le : energyDD α u.disc ≤ K * (4 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2) := by
    rw [energyDD_def]
    calc ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
            |u.disc p.1 - u.disc p.2| ^ 2 / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)
        ≤ ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
            K * (2 * |u.disc p.1| ^ 2 + 2 * |u.disc p.2| ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have hgap : 1 ≤ |hybridNode p.1 - hybridNode p.2| := by
            have hne_nat : (p.1 : ℕ) ≠ (p.2 : ℕ) := Fin.val_ne_of_ne hne
            have habs_int : (1 : ℝ) ≤ |((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)| := by
              rcases Nat.lt_or_gt_of_ne hne_nat with hlt | hgt
              · have hneg : ((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) < 0 :=
                  sub_lt_zero.mpr (Nat.cast_lt.mpr hlt)
                rw [abs_of_neg hneg]
                have h1 : ((p.1 : ℕ) : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
                linarith
              · have hpos : (0 : ℝ) < ((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) :=
                  sub_pos.mpr (Nat.cast_lt.mpr hgt)
                rw [abs_of_pos hpos]
                have h1 : ((p.2 : ℕ) : ℝ) + 1 ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast hgt
                linarith
            simpa only [hybridNode_def, add_sub_add_right_eq_sub] using habs_int
          have hgap_le : |hybridNode p.1 - hybridNode p.2| ≤ (N : ℝ) + 1 := by
            have h21 := two_le_hybridNode p.1
            have h22 := two_le_hybridNode p.2
            have hN1 := hybridNode_le p.1
            have hN2 := hybridNode_le p.2
            rw [abs_le]
            constructor <;> linarith
          have hinv : (|hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α))⁻¹ ≤ K :=
            inv_rpow_le_max α hgap hgap_le
          have hsq : |u.disc p.1 - u.disc p.2| ^ 2 ≤
              2 * |u.disc p.1| ^ 2 + 2 * |u.disc p.2| ^ 2 := by
            rw [sq_abs, sq_abs, sq_abs]
            nlinarith [sq_nonneg (u.disc p.1 + u.disc p.2)]
          rw [div_eq_mul_inv, mul_comm]
          exact mul_le_mul hinv hsq (sq_nonneg _) hK0
      _ ≤ ∑ p ∈ Finset.univ ×ˢ (Finset.univ : Finset (Fin N)),
            K * (2 * |u.disc p.1| ^ 2 + 2 * |u.disc p.2| ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
      _ = K * (4 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_product]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hdisc_bound : (4 + 4 * (N : ℝ)) * ∑ i : Fin N, |u.disc i| ^ 2 ≤
      8 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hNpos
      have hd0 : 0 ≤ ∑ i : Fin N, |u.disc i| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact mul_le_mul_of_nonneg_right (by linarith) hd0
  have hcd_scaled : 2 * energyCD α u ≤
      K * (4 * ∑ i : Fin N, |u.disc i| ^ 2 + 4 * (N : ℝ) * ‖u.cont.toLp‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcd_quad hK0
    linarith
  have hdisc_scaled :
      K * ((4 + 4 * (N : ℝ)) * ∑ i : Fin N, |u.disc i| ^ 2) ≤
        K * (8 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2) :=
    mul_le_mul_of_nonneg_left hdisc_bound hK0
  rw [hybridEnergy_decomposition]
  linarith

/-- Upper bound for the hybrid energy in terms of the product norm. -/
theorem hybridEnergy_le_product {N : ℕ} {α : ℝ} (hα : 0 < α) (u : HybridSpace N α) :
    hybridEnergy α u ≤
      energyCC α u.cont + 4 * (N : ℝ) * ‖u.cont.toLp‖ ^ 2 +
        8 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2 := by
  have hall := hybridEnergy_le_product_all α u
  have hle1 : ((N : ℝ) + 1) ^ (-(1 + 2 * α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)
  have hmax : max (1 : ℝ) (((N : ℝ) + 1) ^ (-(1 + 2 * α))) = 1 := max_eq_left hle1
  rw [hmax, one_mul] at hall
  linarith

/-! ### 2. Real Hilbert space structure on $\mathcal{H}_\alpha(\mathbb{T})$ and Lemma 2.2 -/

namespace HybridSpace

/-- Inner product on `HybridSpace N α` (`\eqref{eq:def-Hnorm}`):
$\langle u, \varphi \rangle_{\mathcal{H}_\alpha(\mathbb{T})} =
\langle u, \varphi \rangle_{L^2(\mathbb{T}, \mu)} + \mathfrak{a}(u, \varphi)$. -/
instance instInner {N : ℕ} {α : ℝ} : Inner ℝ (HybridSpace N α) where
  inner u φ := ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ + hybridBilin α u φ

theorem inner_eq {N : ℕ} {α : ℝ} (u φ : HybridSpace N α) :
    ⟪u, φ⟫_ℝ = ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ + hybridBilin α u φ := rfl

/-- Real inner product space core on `HybridSpace N α`. -/
@[instance_reducible]
def innerProductSpaceCore {N : ℕ} {α : ℝ} :
    InnerProductSpace.Core ℝ (HybridSpace N α) where
  inner u φ := ⟪u, φ⟫_ℝ
  conj_inner_symm u φ := by
    simp only [inner_eq, RCLike.conj_to_real, real_inner_comm, hybridBilin_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, inner_eq, real_inner_self_eq_norm_sq, hybridBilin_self]
    exact add_nonneg (sq_nonneg _) (hybridEnergy_nonneg α u)
  definite u hu := by
    simp only [inner_eq, real_inner_self_eq_norm_sq, hybridBilin_self, norm_sq_toHybridL2] at hu
    have hE0 : 0 ≤ hybridEnergy α u := hybridEnergy_nonneg α u
    have hd0 : 0 ≤ ∑ i : Fin N, |u.disc i| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlp0 : 0 ≤ ‖u.cont.toLp‖ ^ 2 := sq_nonneg _
    have h1 : ‖u.cont.toLp‖ ^ 2 = 0 := by linarith
    have h2 : ∑ i : Fin N, |u.disc i| ^ 2 = 0 := by linarith
    ext i
    · rw [zero_cont]
      have hlp_eq : u.cont.toLp = (0 : GagliardoH α (Set.Ioo (0 : ℝ) 1)).toLp := by
        rw [GagliardoH.toLp_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
      have hcont_eq : u.cont = 0 := GagliardoH.toLp_injective hlp_eq
      rw [hcont_eq]
    · rw [zero_disc]
      have hi : |u.disc i| ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h2 i (Finset.mem_univ i)
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp hi)
  add_left u₁ u₂ φ := by
    simp only [inner_eq, toHybridL2_add, inner_add_left, hybridBilin_add_left]
    ring
  smul_left u φ c := by
    simp only [inner_eq, toHybridL2_smul, real_inner_smul_left, hybridBilin_smul_left,
      RCLike.conj_to_real]
    ring

instance instNormedAddCommGroup {N : ℕ} {α : ℝ} :
    NormedAddCommGroup (HybridSpace N α) :=
  innerProductSpaceCore.toNormedAddCommGroup

instance instInnerProductSpace {N : ℕ} {α : ℝ} :
    InnerProductSpace ℝ (HybridSpace N α) :=
  InnerProductSpace.ofCore innerProductSpaceCore.toCore

/-- Norm squared identity (`\eqref{eq:def-Hnorm}`):
$\|u\|_{\mathcal{H}_\alpha(\mathbb{T})}^2 = \|u\|_{L^2(\mathbb{T}, \mu)}^2 + \mathcal{E}_\alpha(u)$.
-/
theorem norm_sq_eq {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    ‖u‖ ^ 2 = ‖u.toHybridL2‖ ^ 2 + hybridEnergy α u := by
  rw [← real_inner_self_eq_norm_sq,
    show (⟪u, u⟫_ℝ : ℝ) = ⟪u.toHybridL2, u.toHybridL2⟫_ℝ + hybridBilin α u u from rfl,
    real_inner_self_eq_norm_sq, hybridBilin_self]

end HybridSpace

/-- Lemma 2.2 (`\label{lem:product-norm}`): equivalence of the hybrid norm
$\|u\|_{\mathcal{H}_\alpha(\mathbb{T})}^2$ with the product norm
$\|v\|_{H^\alpha(0, 1)}^2 + \sum_{k=2}^{N+1} |a_k|^2$, with explicit constants $c_0, C_0 > 0$
depending only on $\alpha$ and $N$. -/
theorem product_norm_equiv {N : ℕ} {α : ℝ} (hα : 0 < α) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∀ u : HybridSpace N α,
      c₀ * (‖u.cont‖ ^ 2 + ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ C₀ * (‖u.cont‖ ^ 2 + ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2) := by
  refine ⟨1, zero_lt_one, 1 + 8 * (N : ℝ), by positivity, fun u ↦ ?_⟩
  rw [u.sum_hybridDiscreteNodes_coeff_sq, u.norm_sq_eq, u.norm_sq_toHybridL2,
    GagliardoH.norm_sq_eq, ← energyCC_def]
  refine ⟨?_, ?_⟩
  · rw [one_mul]
    have hcd : 0 ≤ energyCD α u := by
      rw [energyCD_def]
      exact Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)
    have hdd : 0 ≤ energyDD α u.disc := by
      rw [energyDD_def]
      exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
    rw [hybridEnergy_decomposition]
    linarith
  · have hE := hybridEnergy_le_product hα u
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hcc0 : 0 ≤ energyCC α u.cont := by
      rw [energyCC_def]
      exact gagliardoSeminormSq_nonneg α _ u.cont
    have hlp0 : 0 ≤ ‖u.cont.toLp‖ ^ 2 := sq_nonneg _
    have hNcc : 0 ≤ (N : ℝ) * energyCC α u.cont := mul_nonneg hN0 hcc0
    have hNlp : 0 ≤ (N : ℝ) * ‖u.cont.toLp‖ ^ 2 := mul_nonneg hN0 hlp0
    have hdist : (1 + 8 * (N : ℝ)) *
          (‖u.cont.toLp‖ ^ 2 + energyCC α u.cont + ∑ i : Fin N, |u.disc i| ^ 2) =
        ‖u.cont.toLp‖ ^ 2 + energyCC α u.cont + ∑ i : Fin N, |u.disc i| ^ 2 +
          2 * (4 * (N : ℝ) * ‖u.cont.toLp‖ ^ 2) + 8 * ((N : ℝ) * energyCC α u.cont) +
          8 * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2 := by ring
    rw [hdist]
    linarith

/-- Linear equivalence between `HybridSpace N α` and the product Hilbert space
$H^\alpha(0, 1) \times_{\ell^2} \mathbb{R}^N$. -/
def HybridSpace.toProductHilbertLinearEquiv (N : ℕ) (α : ℝ) :
    HybridSpace N α ≃ₗ[ℝ]
      WithLp 2 (GagliardoH α (Set.Ioo (0 : ℝ) 1) × EuclideanSpace ℝ (Fin N)) where
  toFun u := WithLp.toLp 2 (u.cont, u.disc)
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear equivalence between `HybridSpace N α` and the product Hilbert space
$H^\alpha(0, 1) \times_{\ell^2} \mathbb{R}^N$. -/
def HybridSpace.toProductHilbertCLE (N : ℕ) (α : ℝ) :
    HybridSpace N α ≃L[ℝ]
      WithLp 2 (GagliardoH α (Set.Ioo (0 : ℝ) 1) × EuclideanSpace ℝ (Fin N)) :=
  let fwd := AddMonoidHomClass.continuous_of_bound
    (HybridSpace.toProductHilbertLinearEquiv N α).toLinearMap.toAddMonoidHom 1 fun u ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖WithLp.toLp 2 (u.cont, u.disc)‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
        u.norm_sq_eq, u.norm_sq_toHybridL2, GagliardoH.norm_sq_eq, ← energyCC_def,
        hybridEnergy_decomposition]
      simp only [Real.norm_eq_abs]
      change ‖u.cont.toLp‖ ^ 2 + energyCC α u.cont + ∑ i : Fin N, |u.disc i| ^ 2 ≤
        ‖u.cont.toLp‖ ^ 2 + ∑ i : Fin N, |u.disc i| ^ 2 +
          (energyCC α u.cont + 2 * energyCD α u + energyDD α u.disc)
      have hcd : 0 ≤ energyCD α u := by
        rw [energyCD_def]
        exact Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)
      have hdd : 0 ≤ energyDD α u.disc := by
        rw [energyDD_def]
        exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
      linarith
  let K : ℝ := max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α)))
  let C : ℝ := √(1 + 8 * K * (N : ℝ))
  let inv := AddMonoidHomClass.continuous_of_bound
    (HybridSpace.toProductHilbertLinearEquiv N α).symm.toLinearMap.toAddMonoidHom C fun p ↦ by
      have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
      have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq]
      let u : HybridSpace N α := (HybridSpace.toProductHilbertLinearEquiv N α).symm p
      change ‖u‖ ^ 2 ≤ (1 + 8 * K * (N : ℝ)) * (‖u.cont‖ ^ 2 + ∑ i : Fin N, |u.disc i| ^ 2)
      rw [u.norm_sq_eq, u.norm_sq_toHybridL2, GagliardoH.norm_sq_eq, ← energyCC_def]
      have hE := hybridEnergy_le_product_all α u
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hcc0 : 0 ≤ energyCC α u.cont := by
        rw [energyCC_def]
        exact gagliardoSeminormSq_nonneg α _ u.cont
      have hlp0 : 0 ≤ ‖u.cont.toLp‖ ^ 2 := sq_nonneg _
      have hKNcc : 0 ≤ K * (N : ℝ) * energyCC α u.cont := mul_nonneg (mul_nonneg hK0 hN0) hcc0
      have hKNlp : 0 ≤ K * (N : ℝ) * ‖u.cont.toLp‖ ^ 2 := mul_nonneg (mul_nonneg hK0 hN0) hlp0
      have hdist : (1 + 8 * K * (N : ℝ)) *
            (‖u.cont.toLp‖ ^ 2 + energyCC α u.cont + ∑ i : Fin N, |u.disc i| ^ 2) =
          ‖u.cont.toLp‖ ^ 2 + energyCC α u.cont + ∑ i : Fin N, |u.disc i| ^ 2 +
            2 * (4 * (K * (N : ℝ) * ‖u.cont.toLp‖ ^ 2)) + 8 * (K * (N : ℝ) * energyCC α u.cont) +
            8 * K * (N : ℝ) * ∑ i : Fin N, |u.disc i| ^ 2 := by ring
      rw [hdist]
      linarith
  { HybridSpace.toProductHilbertLinearEquiv N α with
    continuous_toFun := fwd
    continuous_invFun := inv }

/-- Lemma 2.2 (`\label{lem:product-norm}`): completeness of `HybridSpace N α` (hence
`HybridSpace N α` is a real Hilbert space). -/
instance HybridSpace.instCompleteSpace {N : ℕ} {α : ℝ} :
    CompleteSpace (HybridSpace N α) := by
  let e := HybridSpace.toProductHilbertCLE N α
  let ue : HybridSpace N α ≃ᵤ
      WithLp 2 (GagliardoH α (Set.Ioo (0 : ℝ) 1) × EuclideanSpace ℝ (Fin N)) :=
    { toEquiv := e.toLinearEquiv.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact ue.completeSpace_iff.mpr inferInstance

end Papers.arxiv_2603_14178
