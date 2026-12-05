module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries
public import PaperLib.Analysis.OrthogonalPolynomials.BernsteinSzego
public import Papers.arxiv_2606_06661.Defs
public import Papers.arxiv_2606_06661.L2Orthogonality

/-!
# Normalizing Products and Almost-Everywhere Convergence for Sparse NLFT

Convergence of the $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$ normalizing products, along with
almost-everywhere convergence of the truncated $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$
nonlinear Fourier transforms (Corollaries `\label{c0}` and `\label{t6}`) from Sergey A. Denisov,
*Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`,
`NLFT-sparse-corrected.tex`).

## Main declarations

* `su11NormProd`, `su2NormProd`, `su11NormProd_eq_prod_range`, `one_le_su11NormProd`,
  `tendsto_su11NormProd`, `tendsto_su2NormProd`.
* `su11Nlft_ae_tendsto`, `su11Nlft_ae_tendsto_circle` (Corollary `\label{c0}`).
* `su2Nlft_ae_tendsto`, `su2Nlft_ae_tendsto_circle` (Corollary `\label{t6}`).

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - Corollary `\label{c0}` (`lines 284–295`): `su11NormProd`, `tendsto_su11NormProd`,
    `su11Nlft_ae_tendsto`, `su11Nlft_ae_tendsto_circle`.
  - Corollary `\label{t6}` (`lines 348–357`): `su2NormProd`, `tendsto_su2NormProd`,
    `su2Nlft_ae_tendsto`, `su2Nlft_ae_tendsto_circle`.
-/

public section

namespace Papers.arxiv_2606_06661

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

variable {n : ℕ → ℕ} {q : ℝ}

/-! ### Normalizing Products -/

/-- Partial $\mathrm{SU}(1,1)$ normalizing product
`∏ k ∈ Finset.Icc (0 : ℤ) N, (Real.sqrt (1 - ‖F k‖ ^ 2))⁻¹`. -/
noncomputable def su11NormProd (F : ℤ → ℂ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (Real.sqrt (1 - ‖F k‖ ^ 2))⁻¹

/-- Definitional equation for `su11NormProd`. -/
theorem su11NormProd_def (F : ℤ → ℂ) (N : ℕ) :
    su11NormProd F N = ∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (Real.sqrt (1 - ‖F k‖ ^ 2))⁻¹ := by rfl

/-- Partial $\mathrm{SU}(2)$ normalizing product
`∏ k ∈ Finset.Icc (0 : ℤ) N, (Real.sqrt (1 + ‖G k‖ ^ 2))⁻¹`. -/
noncomputable def su2NormProd (G : ℤ → ℂ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (Real.sqrt (1 + ‖G k‖ ^ 2))⁻¹

/-- Definitional equation for `su2NormProd`. -/
theorem su2NormProd_def (G : ℤ → ℂ) (N : ℕ) :
    su2NormProd G N = ∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), (Real.sqrt (1 + ‖G k‖ ^ 2))⁻¹ := by rfl

/-- Reindexing `su11NormProd` over `Finset.range (N + 1)` on `ℕ`. -/
theorem su11NormProd_eq_prod_range (F : ℤ → ℂ) (N : ℕ) :
    su11NormProd F N = ∏ k ∈ Finset.range (N + 1), (Real.sqrt (1 - ‖F k‖ ^ 2))⁻¹ := by
  rw [su11NormProd_def]
  let emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hmap : (Finset.range (N + 1)).map emb = Finset.Icc (0 : ℤ) (N : ℤ) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨m, hm, rfl⟩
      omega
    · intro ⟨h0, hN⟩
      exact ⟨k.toNat, by omega, Int.toNat_of_nonneg h0⟩
  rw [← hmap, Finset.prod_map]
  rfl

/-- Lower bound `1 ≤ su11NormProd F N` whenever `‖F k‖ < 1` for all `k`. -/
theorem one_le_su11NormProd {F : ℤ → ℂ} (hF : ∀ k, ‖F k‖ < 1) (N : ℕ) :
    1 ≤ su11NormProd F N := by
  rw [su11NormProd_def]
  refine Finset.one_le_prod₀ fun k _ ↦ one_le_inv_iff₀.mpr ⟨?_, ?_⟩
  · exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (F k), hF k])
  · exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖F k‖])

/-- Strict positivity `0 < su11NormProd F N` whenever `‖F k‖ < 1` for all `k`. -/
theorem su11NormProd_pos {F : ℤ → ℂ} (hF : ∀ k, ‖F k‖ < 1) (N : ℕ) :
    0 < su11NormProd F N :=
  zero_lt_one.trans_le (one_le_su11NormProd hF N)

private theorem prod_Icc_sparseSeq_eq (hn : IsLacunarySeq n q) (f : ℂ → ℝ) (hf0 : f 0 = 1)
    (δ : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), f (sparseSeq n δ k)) =
      ∏ j ∈ Finset.range (lacunaryIdx n N + 1), f (δ j) := by
  let emb : ℕ ↪ ℤ := ⟨fun j ↦ (n j : ℤ), fun _ _ h ↦ hn.injective (Nat.cast_injective h)⟩
  have hsub : (Finset.range (lacunaryIdx n N + 1)).map emb ⊆ Finset.Icc (0 : ℤ) (N : ℤ) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    have hj_le : j ≤ lacunaryIdx n N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj_le : n j ≤ N := (hn.strictMono.monotone hj_le).trans (lacunaryIdx_spec hn hN).1
    change (n j : ℤ) ∈ Finset.Icc (0 : ℤ) (N : ℤ)
    rw [Finset.mem_Icc]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hnj_le⟩
  rw [← Finset.prod_subset hsub (fun k hk_mem hk_not ↦ ?_), Finset.prod_map]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    change f (sparseSeq n δ (n j)) = f (δ j)
    rw [sparseSeq_apply hn.injective]
  · have hother : sparseSeq n δ k = 0 := sparseSeq_other n δ fun j hj ↦ by
      apply hk_not
      refine Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_), hj⟩
      by_contra hgt
      push Not at hgt
      have hspec : N < n (lacunaryIdx n N + 1) := (lacunaryIdx_spec hn hN).2
      have hle : n (lacunaryIdx n N + 1) ≤ n j := hn.strictMono.monotone (by omega)
      have hmem := Finset.mem_Icc.mp hk_mem
      omega
    rw [hother, hf0]

private theorem su11NormProd_sparseSeq_eq (hn : IsLacunarySeq n q) (δ : ℕ → ℂ) {N : ℕ}
    (hN : 1 ≤ N) :
    su11NormProd (sparseSeq n δ) N =
      ∏ j ∈ Finset.range (lacunaryIdx n N + 1), (Real.sqrt (1 - ‖δ j‖ ^ 2))⁻¹ :=
  prod_Icc_sparseSeq_eq hn (fun c ↦ (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) (by simp) δ hN

private theorem su2NormProd_sparseSeq_eq (hn : IsLacunarySeq n q) (δ : ℕ → ℂ) {N : ℕ}
    (hN : 1 ≤ N) :
    su2NormProd (sparseSeq n δ) N =
      ∏ j ∈ Finset.range (lacunaryIdx n N + 1), (Real.sqrt (1 + ‖δ j‖ ^ 2))⁻¹ :=
  prod_Icc_sparseSeq_eq hn (fun c ↦ (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹) (by simp) δ hN

private theorem inv_sqrt_one_sub_sq_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (Real.sqrt (1 - x))⁻¹ ≤ Real.exp x := by
  have h1x : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hsq : ((Real.sqrt (1 - x))⁻¹) ^ 2 ≤ (Real.exp x) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt h1x.le, ← Real.exp_nat_mul, Nat.cast_ofNat]
    have hmul : (1 - x) * Real.exp (2 * x) ≥ (1 - x) * (1 + 2 * x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) h1x.le
    have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have h1le : 1 ≤ (1 - x) * Real.exp (2 * x) := hquad.trans hmul
    rw [inv_le_comm₀ h1x (Real.exp_pos _)]
    calc (Real.exp (2 * x))⁻¹ = (Real.exp (2 * x))⁻¹ * 1 := by ring
      _ ≤ (Real.exp (2 * x))⁻¹ * ((1 - x) * Real.exp (2 * x)) :=
          mul_le_mul_of_nonneg_left h1le (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 - x := by field_simp [(Real.exp_pos (2 * x)).ne']
  nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (1 - x)), hexp_pos]

/-- Convergence of the $\mathrm{SU}(1,1)$ normalizing product `su11NormProd (sparseSeq n δ) N`
as `N → ∞` to a positive limit `≥ 1` when `δ ∈ ℓ²` and `‖δ j‖ < 1`. -/
theorem tendsto_su11NormProd (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ Tendsto (su11NormProd (sparseSeq n δ)) atTop (𝓝 C) := by
  let a : ℕ → ℝ := fun j ↦ (Real.sqrt (1 - ‖δ j‖ ^ 2))⁻¹
  have ha_ge : ∀ j, 1 ≤ a j := fun j ↦ one_le_inv_iff₀.mpr
    ⟨Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (δ j), hδ_lt j]),
     Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖δ j‖])⟩
  let P : ℕ → ℝ := fun J ↦ ∏ j ∈ Finset.range J, a j
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun J ↦ by
    dsimp [P]
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ Finset.range J, a j :=
      Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (ha_ge j)
    nlinarith [ha_ge J]
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hδ_l2.tendsto_atTop_zero (1 / 2) (by norm_num)
  have hJ₀_le : ∀ j ≥ J₀, ‖δ j‖ ^ 2 ≤ 1 / 2 := fun j hj ↦ by
    have h := hJ₀ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
    exact h.le
  let B : ℝ := P J₀ * Real.exp (∑' j, ‖δ j‖ ^ 2)
  have hP_bdd : BddAbove (Set.range P) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨J, rfl⟩
    rcases le_or_gt J J₀ with hJ | hJ
    · have h1 : P J ≤ P J₀ := hP_mono hJ
      have h2 : 1 ≤ Real.exp (∑' j, ‖δ j‖ ^ 2) :=
        Real.one_le_exp (tsum_nonneg fun j ↦ sq_nonneg ‖δ j‖)
      have hP0_nn : 0 ≤ P J₀ := Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (ha_ge j)
      calc P J ≤ P J₀ := h1
        _ = P J₀ * 1 := (mul_one _).symm
        _ ≤ P J₀ * Real.exp (∑' j, ‖δ j‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hP0_nn
    · have hsplit : Finset.range J = Finset.range J₀ ∪ Finset.Ico J₀ J := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range J₀) (Finset.Ico J₀ J) :=
        Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
      have htail : (∏ j ∈ Finset.Ico J₀ J, a j) ≤ Real.exp (∑' j, ‖δ j‖ ^ 2) := by
        calc (∏ j ∈ Finset.Ico J₀ J, a j)
            ≤ ∏ j ∈ Finset.Ico J₀ J, Real.exp (‖δ j‖ ^ 2) :=
              Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one.trans (ha_ge j)) fun j hj ↦
                inv_sqrt_one_sub_sq_le_exp (sq_nonneg _) (hJ₀_le j (Finset.mem_Ico.mp hj).1)
          _ = Real.exp (∑ j ∈ Finset.Ico J₀ J, ‖δ j‖ ^ 2) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑' j, ‖δ j‖ ^ 2) :=
              Real.exp_le_exp.mpr (hδ_l2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
      have hP0_nn : 0 ≤ P J₀ := Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (ha_ge j)
      dsimp [P, B]
      rw [hsplit, Finset.prod_union hdisj]
      exact mul_le_mul_of_nonneg_left htail hP0_nn
  have hP_tendsto : Tendsto P atTop (𝓝 (⨆ J, P J)) := tendsto_atTop_ciSup hP_mono hP_bdd
  refine ⟨⨆ J, P J, ?_, ?_⟩
  · have hP0 : P 0 = 1 := by simp [P]
    rw [← hP0]
    exact le_ciSup hP_bdd 0
  · have hidx : Tendsto (fun N ↦ lacunaryIdx n N + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_lacunaryIdx_atTop hn)
    exact (hP_tendsto.comp hidx).congr' (eventually_atTop.mpr ⟨1, fun N hN ↦
      (su11NormProd_sparseSeq_eq hn δ hN).symm⟩)

/-- Convergence of the $\mathrm{SU}(2)$ normalizing product `su2NormProd (sparseSeq n δ) N`
as `N → ∞` to a limit in `[0, 1]` for any `δ : ℕ → ℂ`. -/
theorem tendsto_su2NormProd (hn : IsLacunarySeq n q) (δ : ℕ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto (su2NormProd (sparseSeq n δ)) atTop (𝓝 C) := by
  let a : ℕ → ℝ := fun j ↦ (Real.sqrt (1 + ‖δ j‖ ^ 2))⁻¹
  have ha_pos : ∀ j, 0 ≤ a j := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ha_le : ∀ j, a j ≤ 1 := fun j ↦ inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖δ j‖]))
  let P : ℕ → ℝ := fun J ↦ ∏ j ∈ Finset.range J, a j
  have hP_anti : Antitone P := antitone_nat_of_succ_le fun J ↦ by
    dsimp [P]
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ Finset.range J, a j := Finset.prod_nonneg fun j _ ↦ ha_pos j
    nlinarith [ha_pos J, ha_le J]
  have hP_bdd : BddBelow (Set.range P) :=
    ⟨0, by rintro _ ⟨J, rfl⟩; exact Finset.prod_nonneg fun j _ ↦ ha_pos j⟩
  have hP_tendsto : Tendsto P atTop (𝓝 (⨅ J, P J)) := tendsto_atTop_ciInf hP_anti hP_bdd
  refine ⟨⨅ J, P J, le_ciInf fun J ↦ Finset.prod_nonneg fun j _ ↦ ha_pos j, ?_⟩
  have hidx : Tendsto (fun N ↦ lacunaryIdx n N + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_lacunaryIdx_atTop hn)
  exact (hP_tendsto.comp hidx).congr' (eventually_atTop.mpr ⟨1, fun N hN ↦
    (su2NormProd_sparseSeq_eq hn δ hN).symm⟩)

/-! ### Almost-Everywhere Convergence (Corollaries `\label{c0}` and `\label{t6}`) -/

/-- **Corollary `\label{c0}` (`lines 284–295`)**: for a lacunary sequence `n` (`q ≥ 2`) and
`δ ∈ ℓ²` with `sup_j ‖δ j‖ < 1`, the $\mathrm{SU}(1,1)$ NLFT `su11Nlft (sparseSeq n δ) N`
converges almost everywhere on `UnitAddCircle` as `N → ∞`. -/
theorem su11Nlft_ae_tendsto (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1) :
    ∃ aLim bLim : UnitAddCircle → ℂ,
      ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle,
        Tendsto (fun N : ℕ ↦ su11Nlft (sparseSeq n δ) N (AddCircle.toCircle x : ℂ))
          atTop (𝓝 (aLim x, bLim x)) := by
  obtain ⟨C, _, hC⟩ := tendsto_su11NormProd hn hδ_l2 hδ_lt
  have hC_complex : Tendsto (fun N ↦ (su11NormProd (sparseSeq n δ) N : ℂ)) atTop (𝓝 (C : ℂ)) :=
    (Complex.continuous_ofReal.tendsto C).comp hC
  refine ⟨fun x ↦ (C : ℂ) * starRingEnd ℂ (limFunA 1 n δ x),
    fun x ↦ (C : ℂ) * limFunB 1 n δ x, ?_⟩
  have hae := ae_tendsto_unnormAStar_unnormB_sparseSeq (ε := 1) (by norm_num) hn hδ_l2
  simp only [Complex.ofReal_one] at hae
  filter_upwards [hae] with x ⟨hxA, hxB⟩
  have hxA_conj : Tendsto
      (fun N : ℕ ↦ starRingEnd ℂ (unnormAStar 1 (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)))
      atTop (𝓝 (starRingEnd ℂ (limFunA 1 n δ x))) :=
    (Complex.continuous_conj.tendsto _).comp hxA
  have hprodA := hC_complex.mul hxA_conj
  have hprodB := hC_complex.mul hxB
  refine (hprodA.prodMk_nhds hprodB).congr fun N ↦ ?_
  have hrel := su11Transfer_eq_prod_smul_unnormTransfer
    (fun k hk ↦ sparseSeq_nonpos n hn.pos δ hk) (N := N) (n := (N : ℤ)) (Nat.cast_nonneg N) le_rfl
    (AddCircle.toCircle x : ℂ)
  have hprod_cast :
      (∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), ((Real.sqrt (1 - ‖sparseSeq n δ k‖ ^ 2))⁻¹ : ℂ)) =
        (su11NormProd (sparseSeq n δ) N : ℂ) := by
    rw [su11NormProd_def, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (Complex.ofReal_inv _).symm
  have hA_eq : su11A (sparseSeq n δ) N N (AddCircle.toCircle x : ℂ) =
      (su11NormProd (sparseSeq n δ) N : ℂ) *
        starRingEnd ℂ (unnormAStar 1 (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)) := by
    have h00 := congr_fun (congr_fun hrel 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_cast] at h00
    rw [su11A_def, h00, unnormAStar_circle, unnormA_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hB_eq : su11B (sparseSeq n δ) N N (AddCircle.toCircle x : ℂ) =
      (su11NormProd (sparseSeq n δ) N : ℂ) *
        unnormB 1 (sparseSeq n δ) N (AddCircle.toCircle x : ℂ) := by
    have h10 := congr_fun (congr_fun hrel 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_cast] at h10
    rw [su11B_def, h10, unnormB_def]
  rw [su11Nlft_def, hA_eq, hB_eq]

/-- **Corollary `\label{c0}` on `Circle`**: almost-everywhere convergence of
`su11Nlft (sparseSeq n δ) N` with respect to `circleHaar`. -/
theorem su11Nlft_ae_tendsto_circle (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1) :
    ∃ aLim bLim : Circle → ℂ,
      ∀ᵐ z : Circle ∂circleHaar,
        Tendsto (fun N : ℕ ↦ su11Nlft (sparseSeq n δ) N (z : ℂ))
          atTop (𝓝 (aLim z, bLim z)) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  obtain ⟨aLim, bLim, hae⟩ := su11Nlft_ae_tendsto hn hδ_l2 hδ_lt
  refine ⟨fun z ↦ aLim (e.symm z), fun z ↦ bLim (e.symm z), ?_⟩
  rw [ae_circleHaar_iff_ae_unitAddCircle]
  refine hae.mono fun x hx ↦ ?_
  have hsymm : e.symm (AddCircle.toCircle x) = x := by
    simpa [e, AddCircle.homeomorphCircle_apply] using e.symm_apply_apply x
  simpa [hsymm] using hx

/-- **Corollary `\label{t6}` (`lines 348–357`)**: for a lacunary sequence `n` (`q ≥ 2`) and
`δ ∈ ℓ²`, the $\mathrm{SU}(2)$ NLFT `su2Nlft (sparseSeq n δ) N` converges almost everywhere on
`UnitAddCircle` as `N → ∞`. -/
theorem su2Nlft_ae_tendsto (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) :
    ∃ aLim bLim : UnitAddCircle → ℂ,
      ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle,
        Tendsto (fun N : ℕ ↦ su2Nlft (sparseSeq n δ) N (AddCircle.toCircle x : ℂ))
          atTop (𝓝 (aLim x, bLim x)) := by
  obtain ⟨C, _, hC⟩ := tendsto_su2NormProd hn δ
  have hC_complex : Tendsto (fun N ↦ (su2NormProd (sparseSeq n δ) N : ℂ)) atTop (𝓝 (C : ℂ)) :=
    (Complex.continuous_ofReal.tendsto C).comp hC
  refine ⟨fun x ↦ (C : ℂ) * starRingEnd ℂ (limFunA (-1) n δ x),
    fun x ↦ (C : ℂ) * limFunB (-1) n δ x, ?_⟩
  have hae := ae_tendsto_unnormAStar_unnormB_sparseSeq (ε := -1) (by norm_num) hn hδ_l2
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hae
  filter_upwards [hae] with x ⟨hxA, hxB⟩
  have hxA_conj : Tendsto
      (fun N : ℕ ↦ starRingEnd ℂ (unnormAStar (-1) (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)))
      atTop (𝓝 (starRingEnd ℂ (limFunA (-1) n δ x))) :=
    (Complex.continuous_conj.tendsto _).comp hxA
  have hprodA := hC_complex.mul hxA_conj
  have hprodB := hC_complex.mul hxB
  refine (hprodA.prodMk_nhds hprodB).congr fun N ↦ ?_
  have hrel := su2Transfer_eq_prod_smul_unnormTransfer
    (fun k hk ↦ sparseSeq_nonpos n hn.pos δ hk) (N := N) (n := (N : ℤ)) (Nat.cast_nonneg N) le_rfl
    (AddCircle.toCircle x : ℂ)
  have hprod_cast :
      (∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), ((Real.sqrt (1 + ‖sparseSeq n δ k‖ ^ 2))⁻¹ : ℂ)) =
        (su2NormProd (sparseSeq n δ) N : ℂ) := by
    rw [su2NormProd_def, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (Complex.ofReal_inv _).symm
  have hA_eq : su2A (sparseSeq n δ) N N (AddCircle.toCircle x : ℂ) =
      (su2NormProd (sparseSeq n δ) N : ℂ) *
        starRingEnd ℂ (unnormAStar (-1) (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)) := by
    have h00 := congr_fun (congr_fun hrel 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_cast] at h00
    rw [su2A_def, h00, unnormAStar_circle, unnormA_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hB_eq : su2B (sparseSeq n δ) N N (AddCircle.toCircle x : ℂ) =
      (su2NormProd (sparseSeq n δ) N : ℂ) *
        unnormB (-1) (sparseSeq n δ) N (AddCircle.toCircle x : ℂ) := by
    have h10 := congr_fun (congr_fun hrel 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_cast] at h10
    rw [su2B_def, h10, unnormB_def]
  rw [su2Nlft_def, hA_eq, hB_eq]

/-- **Corollary `\label{t6}` on `Circle`**: almost-everywhere convergence of
`su2Nlft (sparseSeq n δ) N` with respect to `circleHaar`. -/
theorem su2Nlft_ae_tendsto_circle (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) :
    ∃ aLim bLim : Circle → ℂ,
      ∀ᵐ z : Circle ∂circleHaar,
        Tendsto (fun N : ℕ ↦ su2Nlft (sparseSeq n δ) N (z : ℂ))
          atTop (𝓝 (aLim z, bLim z)) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  obtain ⟨aLim, bLim, hae⟩ := su2Nlft_ae_tendsto hn hδ_l2
  refine ⟨fun z ↦ aLim (e.symm z), fun z ↦ bLim (e.symm z), ?_⟩
  rw [ae_circleHaar_iff_ae_unitAddCircle]
  refine hae.mono fun x hx ↦ ?_
  have hsymm : e.symm (AddCircle.toCircle x) = x := by
    simpa [e, AddCircle.homeomorphCircle_apply] using e.symm_apply_apply x
  simpa [hsymm] using hx

end Papers.arxiv_2606_06661
