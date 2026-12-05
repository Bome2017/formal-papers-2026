module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.PartitionIntegrals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Partition Integral Nonnegativity and Lemma 6.2a Lower Bounds

Formalization of the lower-bound portion (Lemma 6.2a, `(6.6)`–`(6.8)` and `(6.13)`–`(6.16)`) of
Section 6.1 of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern
Exposition* (`arXiv:2608.10612v1`, lines 1760–1984) under standard Lean axioms:

1. **Nonnegativity and `b = 0` normalization**:
   * `C_Nkl_pow_nonneg`, `D_Nkl_pow_nonneg`, `C_Nkl_nonneg`, `D_Nkl_nonneg`, and boundary values
     `C_Nkl_pow_zero_right`, `D_Nkl_pow_zero_right`, `C_Nkl_zero_right`, `D_Nkl_zero_right`,
     `tauZero_zero`, `morreyPhiSeries_zero`.
   * Almost-everywhere lower bound `free_plus_cross_bddBelow_ae` for `W_Nl_free + W_Nl_cross`.
2. **Lemma 6.2a lower bounds `(6.6)`–`(6.8)` and `k < 0` counterexample**:
   * Lower bounds `(1 / 12) * (1 - (2 / 3) * φ(h)) ^ n ≤ D_{Nkl}^{n-k}` and `C_{Nkl}^{n-k}` for
     `0 ≤ k ≤ n` and `h = ρ τ₀(b) / D ≤ 1` (`D_Nkl_pow_ge_one_twelfth`, `C_Nkl_pow_ge_one_twelfth`,
     and root versions `D_Nkl_ge_one_twelfth_rpow`, `C_Nkl_ge_one_twelfth_rpow`), together with a
     counterexample refuting `(6.6)`–`(6.7)` for `k < 0` (`errata_6_6_neg_k_counterexample`).
   * Cutoff lower bounds `(6.8)` `exp (-n * γ) ≤ D_{Nkl}^{n-k}, C_{Nkl}^{n-k}` when `Φ(r) ≤ 0` for
     `r ≥ r₀` (`D_Nkl_pow_ge_exp_neg`, `C_Nkl_pow_ge_exp_neg`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`):
  - Lemma 6.2a `(6.6)`–`(6.8)`, `(6.13)`–`(6.16)` (lines 1760–1984): `D_Nkl_pow_ge_one_twelfth`
    through `C_Nkl_pow_ge_exp_neg`.
  - Nonnegativity of `C_{Nkl}` and `D_{Nkl}` (Lemma 6.2b, line 1988): `C_Nkl_nonneg`,
    `D_Nkl_nonneg`.

## Formalization notes

* Lemma 6.2a (line 1761) states the lower bounds `(6.6)`–`(6.7)` for all integers `k`, which fails
  for `k < 0` (`errata_6_6_neg_k_counterexample`); `0 ≤ k` is required (while `(6.8)` holds for all
  `k ≤ n`). Equation `(6.13)` (line 1929) also misprints `e^{-n b s - n β}` for `e^{n b s - n β}`
  before `(6.14)` restores `e^y - 1`. See `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### Nonnegativity, Boundary Values at `b = 0`, and Lemma 6.2a Lower Bounds `(6.6)`–`(6.8)` -/
/-- Nonnegativity of `C_{Nkl}^{n-k}`. -/
theorem C_Nkl_pow_nonneg (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (b : ℝ) : 0 ≤ C_Nkl_pow N k l K ε Φ R b := by
  rw [C_Nkl_pow_def]
  exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _)

/-- Nonnegativity of `D_{Nkl}^{n-k}`. -/
theorem D_Nkl_pow_nonneg (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) : 0 ≤ D_Nkl_pow N k l K ε Φ R x₀ b := by
  rw [D_Nkl_pow_def]
  exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _)

/-- Nonnegativity of `C_{Nkl}` (first assertion of Lemma 6.2b). -/
theorem C_Nkl_nonneg (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (b : ℝ) :
    0 ≤ C_Nkl N k l K ε Φ R b := by
  rw [C_Nkl_def]; exact Real.rpow_nonneg (C_Nkl_pow_nonneg N k l K ε Φ R b) _

/-- Nonnegativity of `D_{Nkl}` (first assertion of Lemma 6.2b). -/
theorem D_Nkl_nonneg (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) : 0 ≤ D_Nkl N k l K ε Φ R x₀ b := by
  rw [D_Nkl_def]; exact Real.rpow_nonneg (D_Nkl_pow_nonneg N k l K ε Φ R x₀ b) _

/-- At `b = 0`, the normalized free configuration integral equals `1`. -/
theorem C_Nkl_pow_zero_right (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) {R : Set Space3}
    (hR_pos : 0 < volume.real R) : C_Nkl_pow N k l K ε Φ R 0 = 1 := by
  rw [C_Nkl_pow_def]
  simp only [zero_div, zero_mul, sub_zero, posPart_of_nonneg zero_le_one, Real.one_rpow,
    setIntegral_const, smul_eq_mul, mul_one, volume_real_pi_config3]
  rw [← Real.rpow_natCast (volume.real R) (N - l), ← Real.rpow_add hR_pos, neg_add_cancel,
    Real.rpow_zero]

/-- At `b = 0`, the normalized prescribed-plus-free configuration integral equals `1`. -/
theorem D_Nkl_pow_zero_right (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (x₀ : Config3 l) : D_Nkl_pow N k l K ε Φ R x₀ 0 = 1 := by
  rw [D_Nkl_pow_def]
  simp only [zero_div, zero_mul, sub_zero, posPart_of_nonneg zero_le_one, Real.one_rpow,
    setIntegral_const, smul_eq_mul, mul_one, volume_real_pi_config3]
  rw [← Real.rpow_natCast (volume.real R) (N - l), ← Real.rpow_add hR_pos, neg_add_cancel,
    Real.rpow_zero]

/-- At `b = 0`, `C_{Nkl}` equals `1`. -/
theorem C_Nkl_zero_right (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) {R : Set Space3}
    (hR_pos : 0 < volume.real R) : C_Nkl N k l K ε Φ R 0 = 1 := by
  rw [C_Nkl_def, C_Nkl_pow_zero_right N k l K ε Φ hR_pos, Real.one_rpow]

/-- At `b = 0`, `D_{Nkl}` equals `1`. -/
theorem D_Nkl_zero_right (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (x₀ : Config3 l) : D_Nkl N k l K ε Φ R x₀ 0 = 1 := by
  rw [D_Nkl_def, D_Nkl_pow_zero_right N k l K ε Φ hR_pos x₀, Real.one_rpow]

/-- At `b = 0`, the Mayer repulsion integral `τ₀(K, 0, Φ)` vanishes. -/
theorem tauZero_zero (K : ℝ) (Φ : ℝ → ℝ) : tauZero K 0 Φ = 0 := by
  rw [tauZero_def]; simp

/-- At `h = 0`, the auxiliary series `φ(0)` vanishes. -/
theorem morreyPhiSeries_zero : morreyPhiSeries 0 = 0 := by
  rw [morreyPhiSeries_def]; simp

private lemma tauZero_nonneg {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (Φ : ℝ → ℝ) :
    0 ≤ tauZero K b Φ := by
  rw [tauZero_def]
  refine integral_nonneg fun ξ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
  have h0 : 0 ≤ posPartPhi Φ ‖ξ‖ := by rw [posPartPhi_def]; exact le_max_right _ _
  nlinarith [mul_nonneg hK hb]

private lemma exp_mul_one_sub_ge {t bs : ℝ} (ht : 0 ≤ t) (htbs : t ≤ bs) :
    Real.exp bs * (1 - bs) ≤ Real.exp t * (1 - t) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp u * (1 - u)
  have hderiv : ∀ u : ℝ, HasDerivAt φ (-u * Real.exp u) u := fun u ↦ by
    have h1 := (Real.hasDerivAt_exp u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
  have hanti : AntitoneOn φ (Icc t bs) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t bs)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    have hu_pos : 0 < u := ht.trans_lt (interior_Icc (a := t) (b := bs) ▸ hu).1
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos u).le
  exact hanti (left_mem_Icc.mpr htbs) (right_mem_Icc.mpr htbs) htbs

private lemma one_sub_inv_two_mul_rpow_ge_half {n : ℝ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (2 * n)) ^ n := by
  let x₀ : ℝ := 1 / (2 * n)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_le : x₀ ≤ 1 / 2 := by
    dsimp only [x₀]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let ψ : ℝ → ℝ := fun x ↦ (1 - x) ^ n - (1 - n * x)
  have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) x₀, HasDerivAt ψ (n * (1 - (1 - x) ^ (n - 1))) x :=
    fun x hx ↦ by
      have h1x : 0 < 1 - x := by linarith [hx.2, hx₀_le]
      have hd1 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := n)
        (Or.inl h1x.ne')).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul n))
      exact hd1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
  have hψ_cont : ContinuousOn ψ (Icc 0 x₀) :=
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).sub
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have hmono : MonotoneOn ψ (Icc 0 x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hψ_cont (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact (hψ_deriv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt
    · have hx' : x ∈ Ioo 0 x₀ := by simpa [interior_Icc] using hx
      rw [(hψ_deriv x hx').deriv]
      have hpow_le : (1 - x) ^ (n - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith [hx'.2, hx₀_le]) (by linarith [hx'.1]) (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
  have hle := hmono (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le) hx₀_pos.le
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hx0_val : 1 - n * x₀ = 1 / 2 := by
    dsimp only [x₀]; have hn0 : n ≠ 0 := by linarith
    field_simp [hn0]; ring
  dsimp only [ψ] at hle; linarith

private lemma prod_Ico_zero_le_Ico {N l' m : ℕ} (hlm : l' + m ≤ N) {h : ℝ} (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) :
    ∏ j ∈ Finset.Ico 0 N, (1 - (j : ℝ) / (N : ℝ) * h) ≤
      ∏ j ∈ Finset.Ico l' (l' + m), (1 - (j : ℝ) / (N : ℝ) * h) := by
  have hsub : Finset.Ico l' (l' + m) ⊆ Finset.Ico 0 N := fun j hj ↦
    Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_Ico.mp hj).2.trans_le hlm⟩
  have hunion : Finset.Ico 0 N =
      Finset.Ico l' (l' + m) ∪ (Finset.Ico 0 N \ Finset.Ico l' (l' + m)) :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hterm : ∀ j ∈ Finset.Ico 0 N,
      0 ≤ 1 - (j : ℝ) / (N : ℝ) * h ∧ 1 - (j : ℝ) / (N : ℝ) * h ≤ 1 := fun j hj ↦ by
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
    have hdiv_le : (j : ℝ) / (N : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr hjN
    have hnn : 0 ≤ (j : ℝ) / (N : ℝ) * h := by positivity
    exact ⟨by nlinarith [mul_le_mul hdiv_le hh1 hh0 zero_le_one], by linarith⟩
  rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
  exact mul_le_of_le_one_right
    (Finset.prod_nonneg fun j hj ↦ (hterm j (hsub hj)).1)
    (Finset.prod_le_one₀ (fun j hj ↦ (hterm j (Finset.mem_sdiff.mp hj).1).1)
      fun j hj ↦ (hterm j (Finset.mem_sdiff.mp hj).1).2)

/-- Almost-everywhere lower bound on the combined free and cross configurational energy
`W_Nl_free + W_Nl_cross` over `R^m`. -/
theorem free_plus_cross_bddBelow_ae {l m : ℕ} {K ε : ℝ} {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hε : 0 < ε)
    (x₀ : Config3 l) (R : Set Space3) :
    ∃ M ≥ 0, ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin m ↦ R))),
      -M ≤ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y := by
  obtain ⟨m_bd, hm0, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨L, hL_nn, hL⟩ := free_plus_cross_lower_bound hΦ hm0 hm_bd
  let N' : ℕ := l + m
  let M : ℝ := K * ((N' : ℝ) * L + ((l * (l - 1) : ℕ) : ℝ) * m_bd)
  refine ⟨M, by positivity, ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_injective_config3 m),
    ae_restrict_of_ae (ae_disjoint_config3 l m x₀)] with y hy hy_disj
  have hhl : l ≤ N' := Nat.le_add_right l m
  let e : Fin m ≃ Fin (N' - l) := finCongr (Nat.add_sub_cancel_left l m).symm
  let y' : Config3 (N' - l) := fun j ↦ y (e.symm j)
  have hy'_inj : Function.Injective y' := hy.comp e.symm.injective
  have hy'_disj : ∀ i j, y' j ≠ x₀ i := fun i j ↦ hy_disj i (e.symm j)
  have h1 := mul_le_mul_of_nonneg_left (hL hε hhl x₀ y' hy'_inj hy'_disj) hK
  have hfree_eq : (∑ i : Fin (N' - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y' i - y' j‖ / ε)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase : Finset.univ.erase (e i) = (Finset.univ.erase i).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun hj ↦ ⟨e.symm j, fun h ↦ hj (by rw [← h, e.apply_symm_apply]),
        e.apply_symm_apply j⟩, by rintro ⟨a, ha, rfl⟩ h; exact ha (e.injective h)⟩
    rw [show y' (e i) = y i by simp [y'], herase, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [y']
  have hcross_eq : (∑ i : Fin l, ∑ j : Fin (N' - l), Φ (‖x₀ i - y' j‖ / ε)) =
      ∑ i : Fin l, ∑ j : Fin m, Φ (‖x₀ i - y j‖ / ε) :=
    Finset.sum_congr rfl fun i _ ↦ e.symm.sum_comp fun j ↦ Φ (‖x₀ i - y j‖ / ε)
  rw [hfree_eq, hcross_eq] at h1
  rw [W_Nl_free_def, W_Nl_cross_def]
  dsimp only [M]; linarith

private lemma posPart_energy_ge_one_twelfth {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l' m : ℕ} (hN : 1 ≤ N) (hlm : l' + m ≤ N)
    {k K ε b D ρ : ℝ} (hk0 : 0 ≤ k) (hkn : k ≤ 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh1 : ρ * tauZero K b Φ / D ≤ 1) (x₀ : Config3 l') :
    let h := ρ * tauZero K b Φ / D
    let n := 3 * (N : ℝ) / 2
    (1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries h) ^ n ≤
      volume.real R ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
          posPart (1 - (b / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)) ^ (n - k) := by
  intro h n
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hn_pos : 0 < n := by linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hh0 : h = 0 := by dsimp only [h]; rw [tauZero_zero, mul_zero, zero_div]
    rw [hh0, morreyPhiSeries_zero]
    simp only [mul_zero, sub_zero, Real.one_rpow, mul_one, zero_div, zero_mul,
      posPart_of_nonneg zero_le_one, setIntegral_const, smul_eq_mul, volume_real_pi_config3]
    rw [← Real.rpow_natCast (volume.real R) m, ← Real.rpow_add hR_pos, neg_add_cancel,
      Real.rpow_zero]
    norm_num
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hscale ▸ by positivity) hR_pos
  have hh_nn : 0 ≤ h := div_nonneg (mul_nonneg hρ_nn (tauZero_nonneg hK hb Φ)) hD.le
  let β : ℝ := (2 / 3) * morreyPhiSeries h
  have hβ_nn : 0 ≤ β := mul_nonneg (by positivity) (morreyPhiSeries_nonneg hh_nn)
  have hβ_le : β ≤ 2 / 3 :=
    (mul_le_mul_of_nonneg_left (morreyPhiSeries_le_one hh_nn hh1) (by positivity)).trans_eq
      (mul_one _)
  have h1β : 1 / 3 ≤ 1 - β := by linarith
  let y₀ : ℝ := (1 - β) / 2
  let bs : ℝ := β + y₀ / n
  have hy₀_pos : 0 < y₀ := by dsimp only [y₀]; linarith
  have hbs_pos : 0 < bs := by
    have : 0 < y₀ / n := div_pos hy₀_pos hn_pos
    dsimp only [bs]; linarith
  have h1_sub_bs : 1 - bs = (1 - β) * (1 - 1 / (2 * n)) := by
    dsimp only [bs, y₀]; field_simp [hn_pos.ne']; ring
  have h2n_pos : 0 < 1 - 1 / (2 * n) := by
    have : 1 / (2 * n) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h1bs_pos : 0 < 1 - bs := by rw [h1_sub_bs]; positivity
  let W : Config3 m → ℝ := fun y ↦ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y
  let W₀ : Config3 m → ℝ :=
    fun y ↦ W_Nl_free K ε (posPartPhi Φ) y + W_Nl_cross K ε (posPartPhi Φ) x₀ y
  have hW_le_W₀ : ∀ y, W y ≤ W₀ y := fun y ↦ by
    dsimp only [W, W₀]; rw [W_Nl_free_def, W_Nl_free_def, W_Nl_cross_def, W_Nl_cross_def]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        le_max_left _ _) hK)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        le_max_left _ _) (by positivity))
  have hW₀_nn : ∀ y, 0 ≤ W₀ y := fun y ↦ by
    dsimp only [W₀]; rw [W_Nl_free_def, W_Nl_cross_def]
    exact add_nonneg
      (mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
  have hpt : ∀ y : Config3 m,
      (Real.exp bs * (1 - bs)) ^ n * (Real.exp (-b * W₀ y) - Real.exp (-n * bs)) ≤
        posPart (1 - (b / n) * W y) ^ (n - k) := fun y ↦ by
    let t : ℝ := (b / n) * W₀ y
    have ht_nn : 0 ≤ t := mul_nonneg (div_nonneg hb hn_pos.le) (hW₀_nn y)
    have hc_nn : 0 ≤ (Real.exp bs * (1 - bs)) ^ n := Real.rpow_nonneg (by positivity) n
    rcases lt_or_ge bs t with hgt | hle
    · have hnb : n * bs < b * W₀ y := by
        calc n * bs < n * t := mul_lt_mul_of_pos_left hgt hn_pos
          _ = b * W₀ y := by dsimp only [t]; field_simp [hn_pos.ne']
      have hexp_le : Real.exp (-b * W₀ y) - Real.exp (-n * bs) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
      exact (mul_nonpos_of_nonneg_of_nonpos hc_nn hexp_le).trans
        (Real.rpow_nonneg (posPart_nonneg _) _)
    · have h1t_pos : 0 < 1 - t := by linarith
      have h1t_le : 1 - t ≤ 1 := by linarith
      have hmon := exp_mul_one_sub_ge ht_nn hle
      have hrpow1 : (Real.exp bs * (1 - bs)) ^ n ≤ Real.exp (b * W₀ y) * (1 - t) ^ n := by
        calc (Real.exp bs * (1 - bs)) ^ n
            ≤ (Real.exp t * (1 - t)) ^ n :=
              Real.rpow_le_rpow (by positivity) hmon hn_pos.le
          _ = (Real.exp t) ^ n * (1 - t) ^ n :=
              Real.mul_rpow (Real.exp_pos t).le h1t_pos.le
          _ = Real.exp (b * W₀ y) * (1 - t) ^ n := by
              rw [← Real.exp_mul]; congr 2; dsimp only [t]; field_simp [hn_pos.ne']
      have hstep1 : (Real.exp bs * (1 - bs)) ^ n *
          (Real.exp (-b * W₀ y) - Real.exp (-n * bs)) ≤ (1 - t) ^ n := by
        calc (Real.exp bs * (1 - bs)) ^ n * (Real.exp (-b * W₀ y) - Real.exp (-n * bs))
            ≤ (Real.exp bs * (1 - bs)) ^ n * Real.exp (-b * W₀ y) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-n * bs)]) hc_nn
          _ ≤ (Real.exp (b * W₀ y) * (1 - t) ^ n) * Real.exp (-b * W₀ y) :=
              mul_le_mul_of_nonneg_right hrpow1 (Real.exp_pos _).le
          _ = (1 - t) ^ n := by
              rw [mul_right_comm, ← Real.exp_add, show b * W₀ y + -b * W₀ y = 0 by ring,
                Real.exp_zero, one_mul]
      have hstep2 : (1 - t) ^ n ≤ (1 - t) ^ (n - k) :=
        Real.rpow_le_rpow_of_exponent_ge h1t_pos h1t_le (by linarith)
      have hstep3 : (1 - t) ^ (n - k) ≤ posPart (1 - (b / n) * W y) ^ (n - k) := by
        refine Real.rpow_le_rpow h1t_pos.le ?_ (sub_nonneg.mpr hkn)
        have hmul : (b / n) * W y ≤ t :=
          mul_le_mul_of_nonneg_left (hW_le_W₀ y) (div_nonneg hb hn_pos.le)
        exact (by linarith : 1 - t ≤ 1 - (b / n) * W y).trans (le_max_left _ _)
      exact hstep1.trans (hstep2.trans hstep3)
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hpos_cont : ContinuousOn (posPartPhi Φ) (Ioi 0) :=
    (continuous_id.max continuous_const).comp_continuousOn hcont
  have hexp_int : IntegrableOn (fun y ↦ Real.exp (-b * W₀ y)) S :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
      (((aestronglyMeasurable_wFree K ε hpos_cont hε S).add
        (aestronglyMeasurable_wCross K ε hpos_cont hε x₀ S)).const_mul (-b))) 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hW₀_nn y]))
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := m)
  have hrhs_int : IntegrableOn (fun y ↦ posPart (1 - (b / n) * W y) ^ (n - k)) S :=
    integrableOn_posPart_energy
      ((aestronglyMeasurable_wFree K ε hcont hε S).add
        (aestronglyMeasurable_wCross K ε hcont hε x₀ S))
      hW_lb hM_nn (div_nonneg hb hn_pos.le) (sub_nonneg.mpr hkn) hR_pos
  have hlhs_int : IntegrableOn (fun y ↦
      (Real.exp bs * (1 - bs)) ^ n * (Real.exp (-b * W₀ y) - Real.exp (-n * bs))) S :=
    (hexp_int.sub (integrable_const _)).const_mul _
  have hint_le := mul_le_mul_of_nonneg_left (integral_mono hlhs_int hrhs_int hpt)
    (Real.rpow_nonneg hR_pos.le (-(m : ℝ)))
  have hvol_S : volume.real R ^ (-(m : ℝ)) * volume.real S = 1 := by
    rw [volume_real_pi_config3, ← Real.rpow_natCast (volume.real R) m, ← Real.rpow_add hR_pos,
      neg_add_cancel, Real.rpow_zero]
  have hlhs_eval : volume.real R ^ (-(m : ℝ)) *
      (∫ y in S, (Real.exp bs * (1 - bs)) ^ n * (Real.exp (-b * W₀ y) - Real.exp (-n * bs))) =
      (Real.exp bs * (1 - bs)) ^ n *
        (volume.real R ^ (-(m : ℝ)) * (∫ y in S, Real.exp (-b * W₀ y)) -
          Real.exp (-n * bs)) := by
    rw [integral_const_mul, integral_sub hexp_int (integrable_const _), setIntegral_const,
      smul_eq_mul]
    calc volume.real R ^ (-(m : ℝ)) * ((Real.exp bs * (1 - bs)) ^ n *
            ((∫ y in S, Real.exp (-b * W₀ y)) - volume.real S * Real.exp (-n * bs)))
        = (Real.exp bs * (1 - bs)) ^ n * (volume.real R ^ (-(m : ℝ)) *
            (∫ y in S, Real.exp (-b * W₀ y)) -
            (volume.real R ^ (-(m : ℝ)) * volume.real S) * Real.exp (-n * bs)) := by ring
      _ = _ := by rw [hvol_S, one_mul]
  rw [hlhs_eval] at hint_le
  have hexp_ge : Real.exp (-n * β) ≤
      volume.real R ^ (-(m : ℝ)) * ∫ y in S, Real.exp (-b * W₀ y) := by
    have hstep := one_sub_exp_wPos_step hΦ hK hε hb hR_pos hN_pos hlm hD hscale hh1 x₀
    have hprod := (prod_one_sub_div_mul_ge_exp 0 N hh_nn hh1).trans
      (prod_Ico_zero_le_Ico hlm hh_nn hh1)
    have hnβ : -(N : ℝ) * morreyPhiSeries h = -n * β := by dsimp only [n, β]; ring
    rw [hnβ] at hprod
    exact hprod.trans hstep
  have hprod_ge : (1 / 12 : ℝ) * (1 - β) ^ n ≤
      (Real.exp bs * (1 - bs)) ^ n * (Real.exp (-n * β) - Real.exp (-n * bs)) := by
    have hexp_simplify : (Real.exp bs * (1 - bs)) ^ n *
        (Real.exp (-n * β) - Real.exp (-n * bs)) =
        (Real.exp y₀ - 1) * (1 - bs) ^ n := by
      rw [Real.mul_rpow (Real.exp_pos bs).le h1bs_pos.le, ← Real.exp_mul]
      have hy0_eq : bs * n + -n * β = y₀ := by
        dsimp only [bs]; field_simp [hn_pos.ne']; ring
      have h0_eq : bs * n + -n * bs = 0 := by ring
      calc (Real.exp (bs * n) * (1 - bs) ^ n) * (Real.exp (-n * β) - Real.exp (-n * bs))
          = (Real.exp (bs * n) * Real.exp (-n * β) -
              Real.exp (bs * n) * Real.exp (-n * bs)) * (1 - bs) ^ n := by ring
        _ = (Real.exp y₀ - 1) * (1 - bs) ^ n := by
            rw [← Real.exp_add, ← Real.exp_add, hy0_eq, h0_eq, Real.exp_zero]
    rw [hexp_simplify, h1_sub_bs, Real.mul_rpow (by linarith) h2n_pos.le]
    have hy0_le : y₀ ≤ Real.exp y₀ - 1 := by linarith [Real.add_one_le_exp y₀]
    have hbern := one_sub_inv_two_mul_rpow_ge_half hn1
    have hfac : 1 / 12 ≤ y₀ * (1 - 1 / (2 * n)) ^ n := by
      have : (1 / 6 : ℝ) * (1 / 2) ≤ y₀ * (1 - 1 / (2 * n)) ^ n :=
        mul_le_mul (by dsimp only [y₀]; linarith) hbern (by norm_num) hy₀_pos.le
      linarith
    calc (1 / 12 : ℝ) * (1 - β) ^ n
        ≤ (y₀ * (1 - 1 / (2 * n)) ^ n) * (1 - β) ^ n :=
          mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (by linarith) n)
      _ ≤ ((Real.exp y₀ - 1) * (1 - 1 / (2 * n)) ^ n) * (1 - β) ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hy0_le (by positivity))
            (Real.rpow_nonneg (by linarith) n)
      _ = (Real.exp y₀ - 1) * ((1 - β) ^ n * (1 - 1 / (2 * n)) ^ n) := by ring
  exact hprod_ge.trans
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_ge _)
      (Real.rpow_nonneg (by positivity) n)).trans hint_le)

/-- Lower bound `(6.6)` of Lemma 6.2a for `D_{Nkl}^{n-k}` when `0 ≤ k ≤ 3 N / 2` and `h ≤ 1`. -/
theorem D_Nkl_pow_ge_one_twelfth {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N)
    {k K ε b D ρ : ℝ} (hk0 : 0 ≤ k) (hkn : k ≤ 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh1 : ρ * tauZero K b Φ / D ≤ 1) (x₀ : Config3 l) :
    (1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero K b Φ / D)) ^
        (3 * (N : ℝ) / 2) ≤ D_Nkl_pow N k l K ε Φ R x₀ b := by
  have h1 := posPart_energy_ge_one_twelfth hΦ hN (Nat.add_sub_of_le hl).le hk0 hkn hK hε hb hD
    hR_pos hscale hh1 x₀
  rw [D_Nkl_pow_def]
  exact h1.trans_eq (by
    dsimp only; congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [mul_add, sub_sub])

/-- Lower bound `(6.7)` of Lemma 6.2a for `C_{Nkl}^{n-k}` when `0 ≤ k ≤ 3 N / 2` and `h ≤ 1`. -/
theorem C_Nkl_pow_ge_one_twelfth {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b D ρ : ℝ} (hk0 : 0 ≤ k) (hkn : k ≤ 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh1 : ρ * tauZero K b Φ / D ≤ 1) :
    (1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero K b Φ / D)) ^
        (3 * (N : ℝ) / 2) ≤ C_Nkl_pow N k l K ε Φ R b := by
  have hlm : 0 + (N - l) ≤ N := by omega
  have h1 := posPart_energy_ge_one_twelfth hΦ hN hlm hk0 hkn hK hε hb hD hR_pos hscale hh1
    Fin.elim0
  rw [C_Nkl_pow_def]
  exact h1.trans_eq (by
    dsimp only; congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [W_Nl_cross_def]; simp)

/-- Root-factor lower bound `(6.6)` for `D_{Nkl}` when `0 ≤ k < 3 N / 2` and `h ≤ 1`. -/
theorem D_Nkl_ge_one_twelfth_rpow {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N)
    {k K ε b D ρ : ℝ} (hk0 : 0 ≤ k) (hkn : k < 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh1 : ρ * tauZero K b Φ / D ≤ 1) (x₀ : Config3 l) :
    let h := ρ * tauZero K b Φ / D
    let n := 3 * (N : ℝ) / 2
    (1 / 12 : ℝ) ^ ((n - k)⁻¹) *
        (1 - (2 / 3) * morreyPhiSeries h) ^ (n / (n - k)) ≤ D_Nkl N k l K ε Φ R x₀ b := by
  intro h n
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_left
    (hscale ▸ mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hD.le) (pow_nonneg hε.le 3)) hR_pos
  have hh_nn : 0 ≤ h := div_nonneg (mul_nonneg hρ_nn (tauZero_nonneg hK hb Φ)) hD.le
  have h1β : 0 ≤ 1 - (2 / 3) * morreyPhiSeries h := by
    linarith [morreyPhiSeries_le_one hh_nn hh1]
  have hpow := D_Nkl_pow_ge_one_twelfth hΦ hN hl hk0 hkn.le hK hε hb hD hR_pos hscale hh1 x₀
  have hinv_nn : 0 ≤ (n - k)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hkn.le)
  rw [D_Nkl_def]
  calc (1 / 12 : ℝ) ^ ((n - k)⁻¹) * (1 - (2 / 3) * morreyPhiSeries h) ^ (n / (n - k))
      = ((1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries h) ^ n) ^ ((n - k)⁻¹) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h1β n), ← Real.rpow_mul h1β,
            div_eq_mul_inv n (n - k)]
    _ ≤ (D_Nkl_pow N k l K ε Φ R x₀ b) ^ ((n - k)⁻¹) :=
          Real.rpow_le_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg h1β n)) hpow hinv_nn

/-- Root-factor lower bound `(6.7)` for `C_{Nkl}` when `0 ≤ k < 3 N / 2` and `h ≤ 1`. -/
theorem C_Nkl_ge_one_twelfth_rpow {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b D ρ : ℝ} (hk0 : 0 ≤ k) (hkn : k < 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh1 : ρ * tauZero K b Φ / D ≤ 1) :
    let h := ρ * tauZero K b Φ / D
    let n := 3 * (N : ℝ) / 2
    (1 / 12 : ℝ) ^ ((n - k)⁻¹) *
        (1 - (2 / 3) * morreyPhiSeries h) ^ (n / (n - k)) ≤ C_Nkl N k l K ε Φ R b := by
  intro h n
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_left
    (hscale ▸ mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hD.le) (pow_nonneg hε.le 3)) hR_pos
  have hh_nn : 0 ≤ h := div_nonneg (mul_nonneg hρ_nn (tauZero_nonneg hK hb Φ)) hD.le
  have h1β : 0 ≤ 1 - (2 / 3) * morreyPhiSeries h := by
    linarith [morreyPhiSeries_le_one hh_nn hh1]
  have hpow := C_Nkl_pow_ge_one_twelfth hΦ hN hk0 hkn.le hK hε hb hD hR_pos hscale hh1 (l := l)
  have hinv_nn : 0 ≤ (n - k)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hkn.le)
  rw [C_Nkl_def]
  calc (1 / 12 : ℝ) ^ ((n - k)⁻¹) * (1 - (2 / 3) * morreyPhiSeries h) ^ (n / (n - k))
      = ((1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries h) ^ n) ^ ((n - k)⁻¹) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h1β n), ← Real.rpow_mul h1β,
            div_eq_mul_inv n (n - k)]
    _ ≤ (C_Nkl_pow N k l K ε Φ R b) ^ ((n - k)⁻¹) :=
          Real.rpow_le_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg h1β n)) hpow hinv_nn

/-- Counterexample showing that the lower bounds `(6.6)` and `(6.7)` of Lemma 6.2a fail for
negative integers `k < 0` on the canonical Morrey pair potential `Φ(r) = r^(-4)` (`N = 2`,
`l = 0`, `K = 1`, `D = 1`, `b = 1`, `R = ball 0 1`). -/
theorem errata_6_6_neg_k_counterexample :
    let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
    let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
    let R : Set Space3 := Metric.ball (0 : Space3) 1
    HasMorreyPairPotential Φ Φ' (7 / 2) 4 ∧
      ∃ (ε ρ : ℝ) (k : ℤ), 0 < ε ∧ 0 < ρ ∧ k < 0 ∧
        (2 : ℝ) * 1 * ε ^ 3 = ρ * volume.real R ∧
        0 ≤ ρ * tauZero 1 1 Φ / 1 ∧ ρ * tauZero 1 1 Φ / 1 ≤ 1 ∧
        C_Nkl_pow 2 (k : ℝ) 0 1 ε Φ R 1 <
          (1 / 12 : ℝ) *
            (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero 1 1 Φ / 1)) ^ (3 : ℝ) ∧
        D_Nkl_pow 2 (k : ℝ) 0 1 ε Φ R Fin.elim0 1 <
          (1 / 12 : ℝ) *
            (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero 1 1 Φ / 1)) ^ (3 : ℝ) := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  let R : Set Space3 := Metric.ball (0 : Space3) 1
  have hΦ : HasMorreyPairPotential Φ Φ' (7 / 2) 4 := by
    simpa only [Φ, Φ', show (7 / 2 : ℝ) = (3 + 4) / 2 by norm_num,
      show (fun r : ℝ ↦ -4 * r ^ (-5 : ℝ)) = fun r ↦ -(4 : ℝ) * r ^ (-(4 : ℝ) - 1) by
        ext r; norm_num] using hasMorreyPairPotential_rpow_neg (σ := 4) (by norm_num)
  refine ⟨hΦ, ?_⟩
  have hR_pos : 0 < volume.real R := volume_real_ball_pos zero_lt_one 0
  let M_tau : ℝ := max (tauZero 1 1 Φ) 1
  have hM_pos : 0 < M_tau := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := (volume.real R / (2 * M_tau)) ^ (1 / 3 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos hR_pos (by positivity)) _
  have hε_cube : ε ^ 3 = volume.real R / (2 * M_tau) := by
    rw [← Real.rpow_natCast ε 3, ← Real.rpow_mul (div_pos hR_pos (by positivity)).le]
    norm_num
  let ρ : ℝ := 1 / M_tau
  have hρ_pos : 0 < ρ := div_pos zero_lt_one hM_pos
  have hscale : (2 : ℝ) * 1 * ε ^ 3 = ρ * volume.real R := by
    rw [hε_cube]; dsimp only [ρ]; field_simp [hM_pos.ne']
  have h_nn : 0 ≤ ρ * tauZero 1 1 Φ / 1 :=
    div_nonneg (mul_nonneg hρ_pos.le (tauZero_nonneg zero_le_one zero_le_one Φ)) zero_le_one
  have h_le1 : ρ * tauZero 1 1 Φ / 1 ≤ 1 := by
    dsimp only [ρ, M_tau]; rw [div_one, one_div_mul_eq_div]
    exact (div_le_one hM_pos).mpr (le_max_left _ _)
  let q : ℝ := max (1 - (2 / 3 : ℝ) * (2 / ε) ^ (-4 : ℝ)) (1 / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq_lt1 : q < 1 :=
    max_lt (sub_lt_self 1 (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)))
      (by norm_num)
  obtain ⟨m, hm_lt⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1) (1 / 324) (by norm_num))
  let M_int : ℕ := m + 1
  have hpow_lt : q ^ (3 + M_int) < 1 / 324 := by
    have h := hm_lt (3 + M_int) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hq_pos _)] at h
  let k : ℤ := -(M_int : ℤ)
  have hk_neg : k < 0 := by dsimp only [k, M_int]; omega
  let S : Set (Config3 2) := Set.pi Set.univ (fun _ : Fin 2 ↦ R)
  have h_fin_S := fact_volume_pi_lt_top 2 hR_pos
  have hae_le : ∀ᵐ y ∂(volume.restrict S),
      posPart (1 - (1 / (3 * ((2 : ℕ) : ℝ) / 2)) * W_Nl_free 1 ε Φ y) ^
        (3 * ((2 : ℕ) : ℝ) / 2 - (k : ℝ)) ≤ q ^ (3 + M_int) := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball),
      ae_restrict_of_ae (ae_injective_config3 2)] with y hy hy_inj
    have hy0 : ‖y 0‖ < 1 := by simpa [S, R, Metric.mem_ball] using hy 0 (mem_univ 0)
    have hy1 : ‖y 1‖ < 1 := by simpa [S, R, Metric.mem_ball] using hy 1 (mem_univ 1)
    have hpos : 0 < ‖y 0 - y 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ Fin.zero_ne_one (hy_inj h))
    have hdist_le : ‖y 0 - y 1‖ / ε ≤ 2 / ε :=
      div_le_div_of_nonneg_right ((norm_sub_le (y 0) (y 1)).trans (by linarith)) hε_pos.le
    have hΦ_ge : (2 / ε) ^ (-4 : ℝ) ≤ Φ (‖y 0 - y 1‖ / ε) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hpos hε_pos) hdist_le (by norm_num)
    have hW_ge : 2 * (2 / ε) ^ (-4 : ℝ) ≤ W_Nl_free 1 ε Φ y := by
      rw [wFree_fin_two_eq]; linarith
    have hp_le : posPart (1 - (1 / (3 * ((2 : ℕ) : ℝ) / 2)) * W_Nl_free 1 ε Φ y) ≤ q := by
      rw [posPart_def, show (1 : ℝ) / (3 * ((2 : ℕ) : ℝ) / 2) = 1 / 3 by norm_num]
      exact max_le ((by linarith : 1 - (1 / 3) * W_Nl_free 1 ε Φ y ≤
        1 - (2 / 3) * (2 / ε) ^ (-4 : ℝ)).trans (le_max_left _ _)) hq_pos.le
    have hexp_eq : 3 * ((2 : ℕ) : ℝ) / 2 - (k : ℝ) = ((3 + M_int : ℕ) : ℝ) := by
      dsimp only [k]; push_cast; ring
    rw [hexp_eq, Real.rpow_natCast]
    exact pow_le_pow_left₀ (posPart_nonneg _) hp_le _
  have hint_fn : IntegrableOn (fun y ↦
      posPart (1 - (1 / (3 * ((2 : ℕ) : ℝ) / 2)) * W_Nl_free 1 ε Φ y) ^
        (3 * ((2 : ℕ) : ℝ) / 2 - (k : ℝ))) S :=
    integrableOn_posPart_energy (M := 0)
      (aestronglyMeasurable_wFree 1 ε (hasMorreyPairPotential_continuousOn hΦ) hε_pos S)
      (Eventually.of_forall fun y ↦ by
        rw [neg_zero, wFree_fin_two_eq]
        exact mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hε_pos.le) _))
      le_rfl (by norm_num) (by dsimp only [k, M_int]; push_cast; linarith) hR_pos
  have hC_le : C_Nkl_pow 2 (k : ℝ) 0 1 ε Φ R 1 ≤ q ^ (3 + M_int) := by
    rw [C_Nkl_pow_def]; simp only [Nat.sub_zero]
    have hint_le : ∫ y in S, posPart (1 - (1 / (3 * ((2 : ℕ) : ℝ) / 2)) * W_Nl_free 1 ε Φ y) ^
        (3 * ((2 : ℕ) : ℝ) / 2 - (k : ℝ)) ≤ volume.real S * q ^ (3 + M_int) :=
      (integral_mono_ae hint_fn (integrable_const _) hae_le).trans_eq
        (by rw [setIntegral_const, smul_eq_mul])
    calc volume.real R ^ (-((2 : ℕ) : ℝ)) * ∫ y in S, _
        ≤ volume.real R ^ (-((2 : ℕ) : ℝ)) * (volume.real S * q ^ (3 + M_int)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)
      _ = q ^ (3 + M_int) := by
          rw [volume_real_pi_config3, ← mul_assoc, ← Real.rpow_natCast (volume.real R) 2,
            ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hrhs_ge : (1 / 324 : ℝ) ≤
      (1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero 1 1 Φ / 1)) ^ (3 : ℝ) := by
    have h1 : (1 / 3 : ℝ) ≤ 1 - (2 / 3) * morreyPhiSeries (ρ * tauZero 1 1 Φ / 1) := by
      linarith [morreyPhiSeries_le_one h_nn h_le1]
    have h2 : (1 / 3 : ℝ) ^ (3 : ℝ) ≤
        (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero 1 1 Φ / 1)) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have h3 : (1 / 12 : ℝ) * (1 / 3 : ℝ) ^ (3 : ℝ) = 1 / 324 := by norm_num
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  have hC_lt : C_Nkl_pow 2 (k : ℝ) 0 1 ε Φ R 1 <
      (1 / 12 : ℝ) * (1 - (2 / 3) * morreyPhiSeries (ρ * tauZero 1 1 Φ / 1)) ^ (3 : ℝ) :=
    (hC_le.trans_lt hpow_lt).trans_le hrhs_ge
  have hD_eq : D_Nkl_pow 2 (k : ℝ) 0 1 ε Φ R Fin.elim0 1 = C_Nkl_pow 2 (k : ℝ) 0 1 ε Φ R 1 := by
    rw [D_Nkl_pow_def, C_Nkl_pow_def]; dsimp only; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [W_Nl_cross_def]; simp
  exact ⟨ε, ρ, k, hε_pos, hρ_pos, hk_neg, hscale, h_nn, h_le1, hC_lt, hD_eq ▸ hC_lt⟩

private def sepConfigSet (l' m : ℕ) (r₁ : ℝ) (x₀ : Config3 l') : Set (Config3 m) :=
  {y : Config3 m |
    (∀ i : Fin m, ∀ j ∈ Finset.univ.erase i, r₁ ≤ ‖y i - y j‖) ∧
    (∀ (i : Fin l') (j : Fin m), r₁ ≤ ‖x₀ i - y j‖)}

private lemma measurableSet_sepConfigSet (l' m : ℕ) (r₁ : ℝ) (x₀ : Config3 l') :
    MeasurableSet (sepConfigSet l' m r₁ x₀) := by
  have h1 : MeasurableSet {y : Config3 m |
      ∀ i : Fin m, ∀ j ∈ Finset.univ.erase i, r₁ ≤ ‖y i - y j‖} := by
    have heq : {y : Config3 m | ∀ i : Fin m, ∀ j ∈ Finset.univ.erase i, r₁ ≤ ‖y i - y j‖} =
        ⋂ (i : Fin m) (j : Fin m),
          if j = i then Set.univ else {y : Config3 m | r₁ ≤ ‖y i - y j‖} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact forall_congr' fun i ↦ forall_congr' fun j ↦ by by_cases h : j = i <;> simp [h]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
      split_ifs
      · exact MeasurableSet.univ
      · exact measurableSet_le measurable_const
          (((continuous_pi_iff.mp continuous_id i).sub
            (continuous_pi_iff.mp continuous_id j)).norm.measurable)
  have h2 : MeasurableSet {y : Config3 m | ∀ (i : Fin l') (j : Fin m), r₁ ≤ ‖x₀ i - y j‖} := by
    have heq : {y : Config3 m | ∀ (i : Fin l') (j : Fin m), r₁ ≤ ‖x₀ i - y j‖} =
        ⋂ (i : Fin l') (j : Fin m), {y : Config3 m | r₁ ≤ ‖x₀ i - y j‖} := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le measurable_const
        ((continuous_const.sub (continuous_pi_iff.mp continuous_id j)).norm.measurable)
  exact h1.inter h2

private lemma sepConfigSet_step {l' m : ℕ} {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    {N : ℕ} (hN : 1 ≤ N) (hlm : l' + m ≤ N) {D ρ : ℝ} (hD : 0 < D)
    (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh₀ : 4 * Real.pi * r₀ ^ 3 * ρ / (3 * D) ≤ 1)
    (x₀ : Config3 l') :
    let h₀ := 4 * Real.pi * r₀ ^ 3 * ρ / (3 * D)
    ∏ j ∈ Finset.Ico l' (l' + m), (1 - (j : ℝ) / (N : ℝ) * h₀) ≤
      volume.real R ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
          (sepConfigSet l' m (r₀ * ε) x₀).indicator (fun _ ↦ (1 : ℝ)) y := by
  intro h₀
  let r₁ : ℝ := r₀ * ε
  have hr₁ : 0 < r₁ := mul_pos hr₀ hε
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hscale ▸ by positivity) hR_pos
  have hh0_nn : 0 ≤ h₀ := by dsimp only [h₀]; positivity
  have hratio : (4 / 3 : ℝ) * Real.pi * r₁ ^ 3 / volume.real R = h₀ / (N : ℝ) := by
    have hρ : ε ^ 3 / volume.real R = ρ / ((N : ℝ) * D) := by
      field_simp [hN0, hD.ne', hR_pos.ne']; linarith
    dsimp only [r₁, h₀]
    rw [mul_pow, ← mul_assoc ((4 / 3 : ℝ) * Real.pi), mul_div_assoc, hρ]
    field_simp [hN0, hD.ne']
  revert hlm; induction m with
  | zero =>
    intro _
    have hsep0 : sepConfigSet l' 0 (r₀ * ε) x₀ = Set.univ := by ext y; simp [sepConfigSet]
    have hvol0 : volume.real (Set.pi Set.univ (fun _ : Fin 0 ↦ R)) = 1 := by
      rw [volume_real_pi_config3, pow_zero]
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, neg_zero,
      Real.rpow_zero, hsep0, Set.indicator_univ, setIntegral_const, smul_eq_mul, mul_one, hvol0]
    exact le_rfl
  | succ m ih =>
    intro hlm; have ih' := ih (by omega)
    let S_m1 := Set.pi Set.univ (fun _ : Fin (m + 1) ↦ R)
    let S_m := Set.pi Set.univ (fun _ : Fin m ↦ R)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Space3) (Fin.last m)
    have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Space3) (Fin.last m)
    let F : Config3 (m + 1) → ℝ := (sepConfigSet l' (m + 1) r₁ x₀).indicator fun _ ↦ 1
    let F_m : Config3 m → ℝ := (sepConfigSet l' m r₁ x₀).indicator fun _ ↦ 1
    have h_fin_m1 := fact_volume_pi_lt_top (m + 1) hR_pos
    have h_fin_m := fact_volume_pi_lt_top m hR_pos
    have hF_int : IntegrableOn F S_m1 :=
      Integrable.of_bound ((measurable_const.indicator
        (measurableSet_sepConfigSet l' (m + 1) r₁ x₀)).aestronglyMeasurable.restrict) 1
        (Eventually.of_forall fun y ↦ by
          dsimp only [F]; by_cases h : y ∈ sepConfigSet l' (m + 1) r₁ x₀ <;> simp [h])
    have hFm_int : IntegrableOn F_m S_m :=
      Integrable.of_bound ((measurable_const.indicator
        (measurableSet_sepConfigSet l' m r₁ x₀)).aestronglyMeasurable.restrict) 1
        (Eventually.of_forall fun y ↦ by
          dsimp only [F_m]; by_cases h : y ∈ sepConfigSet l' m r₁ x₀ <;> simp [h])
    have hpre_symm : e.symm ⁻¹' S_m1 = R ×ˢ S_m := by
      ext ⟨x, z⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, e, S_m1,
        S_m, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine ⟨fun h ↦ ⟨by simpa using h (Fin.last m), fun i ↦ by simpa using h i.castSucc⟩,
        fun ⟨hx, hz⟩ ↦ Fin.lastCases (by simpa using hx) fun i ↦ by simpa using hz i⟩
    have hsplit_F : ∀ (x : Space3) (z : Config3 m),
        F (e.symm (x, z)) = F_m z *
          ({w : Space3 | ∀ q : Fin (l' + m), r₁ ≤ ‖Fin.append x₀ z q - w‖}).indicator
            (fun _ ↦ (1 : ℝ)) x := fun x z ↦ by
      let y := e.symm (x, z)
      have hy_last : y (Fin.last m) = x := by simp [y, e]
      have hy_cast : ∀ j : Fin m, y (Fin.castSucc j) = z j := fun j ↦ by simp [y, e]
      have hmem_iff : y ∈ sepConfigSet l' (m + 1) r₁ x₀ ↔
          z ∈ sepConfigSet l' m r₁ x₀ ∧
            ∀ q : Fin (l' + m), r₁ ≤ ‖Fin.append x₀ z q - x‖ := by
        constructor
        · rintro ⟨hfree, hcross⟩
          refine ⟨⟨fun i j hj ↦ ?_, fun i j ↦ ?_⟩, fun q ↦ ?_⟩
          · have hij : i.castSucc ≠ j.castSucc :=
              fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.castSucc_inj.mp h).symm
            simpa [hy_cast] using hfree i.castSucc j.castSucc
              (Finset.mem_erase.mpr ⟨hij.symm, mem_univ _⟩)
          · simpa [hy_cast] using hcross i j.castSucc
          · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
            · simpa [Fin.append_left, hy_last] using hcross i (Fin.last m)
            · have hne : (Fin.last m) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
              have := hfree j.castSucc (Fin.last m) (Finset.mem_erase.mpr ⟨hne, mem_univ _⟩)
              simpa [Fin.append_right, hy_cast, hy_last] using this
        · rintro ⟨⟨hfree, hcross⟩, hall⟩
          refine ⟨?_, fun i j ↦ ?_⟩
          · intro i
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · intro j
              refine Fin.lastCases ?_ (fun j' ↦ ?_) j
              · intro hj; exact absurd rfl (Finset.mem_erase.mp hj).1
              · intro _
                have hq := hall (Fin.natAdd l' j')
                rw [Fin.append_right, norm_sub_rev] at hq
                rw [hy_last, hy_cast]; exact hq
            · intro j
              refine Fin.lastCases ?_ (fun j' ↦ ?_) j
              · intro _
                have hq := hall (Fin.natAdd l' i')
                rw [Fin.append_right] at hq
                rw [hy_cast, hy_last]; exact hq
              · intro hj
                have hne' : j' ≠ i' := fun h ↦
                  (Finset.mem_erase.mp hj).1 (congrArg Fin.castSucc h)
                rw [hy_cast, hy_cast]
                exact hfree i' j' (Finset.mem_erase.mpr ⟨hne', mem_univ _⟩)
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · have hq := hall (Fin.castAdd m i)
              simpa [Fin.append_left, hy_last] using hq
            · simpa [hy_cast] using hcross i j'
      dsimp only [F, F_m]
      by_cases hz : z ∈ sepConfigSet l' m r₁ x₀ <;>
        by_cases hx : ∀ q : Fin (l' + m), r₁ ≤ ‖Fin.append x₀ z q - x‖
      · rw [Set.indicator_of_mem (hmem_iff.mpr ⟨hz, hx⟩), Set.indicator_of_mem hz,
          Set.indicator_of_mem hx, mul_one]
      · have hnot : y ∉ sepConfigSet l' (m + 1) r₁ x₀ := fun h ↦ hx (hmem_iff.mp h).2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hz, Set.indicator_of_notMem hx,
          mul_zero]
      · have hnot : y ∉ sepConfigSet l' (m + 1) r₁ x₀ := fun h ↦ hz (hmem_iff.mp h).1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz, zero_mul]
      · have hnot : y ∉ sepConfigSet l' (m + 1) r₁ x₀ := fun h ↦ hz (hmem_iff.mp h).1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz, zero_mul]
    have hInt_prod :
        Integrable (fun p ↦ F (e.symm p)) ((volume.restrict R).prod (volume.restrict S_m)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre_symm]
      exact (hm.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF_int
    have hFub : ∫ y in S_m1, F y = ∫ z in S_m, ∫ x in R, F (e.symm (x, z)) := by
      rw [← hm.symm.setIntegral_preimage_emb e.symm.measurableEmbedding F S_m1, hpre_symm,
        Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hInt_prod]
    have hinner : ∀ z : Config3 m,
        (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀) * F_m z ≤
          (volume.real R)⁻¹ * ∫ x in R, F (e.symm (x, z)) := fun z ↦ by
      let u : Fin (l' + m) → Space3 := Fin.append x₀ z
      let A : Set Space3 := {w : Space3 | ∀ q : Fin (l' + m), r₁ ≤ ‖u q - w‖}
      have hA_meas : MeasurableSet A := by
        have heq : A = ⋂ q : Fin (l' + m), {w : Space3 | r₁ ≤ ‖u q - w‖} := by ext w; simp [A]
        rw [heq]
        exact MeasurableSet.iInter fun q ↦
          measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
      have h_fin_R : Fact (volume R < ⊤) := ⟨volume_lt_top_of_real_pos hR_pos⟩
      have hA_int : IntegrableOn (A.indicator fun _ : Space3 ↦ (1 : ℝ)) R :=
        (integrableOn_const (hs := (volume_lt_top_of_real_pos hR_pos).ne)).indicator hA_meas
      have hball_int : ∀ q : Fin (l' + m),
          Integrable ((Metric.ball (u q) r₁).indicator fun _ : Space3 ↦ (1 : ℝ)) := fun q ↦
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
      have hpt_x : ∀ w : Space3,
          1 - ∑ q : Fin (l' + m), (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w ≤
            A.indicator (fun _ ↦ (1 : ℝ)) w := fun w ↦ by
        by_cases hw : w ∈ A
        · rw [Set.indicator_of_mem hw]
          have hsum_nn : 0 ≤ ∑ q : Fin (l' + m),
              (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w :=
            Finset.sum_nonneg fun q _ ↦ by
              by_cases hq : w ∈ Metric.ball (u q) r₁ <;> simp [hq]
          linarith
        · rw [Set.indicator_of_notMem hw]
          change ¬ ∀ q : Fin (l' + m), r₁ ≤ ‖u q - w‖ at hw; push Not at hw
          obtain ⟨q₀, hq₀⟩ := hw
          have hw_ball : w ∈ Metric.ball (u q₀) r₁ := by
            rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
          have h1_le : (1 : ℝ) ≤ ∑ q : Fin (l' + m),
              (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w := by
            have := Finset.single_le_sum
              (f := fun q : Fin (l' + m) ↦ (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w)
              (fun q _ ↦ by by_cases hq : w ∈ Metric.ball (u q) r₁ <;> simp [hq])
              (Finset.mem_univ q₀)
            simpa [hw_ball] using this
          linarith
      have hsingle : ∀ q : Fin (l' + m),
          ∫ w in R, (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w ≤
            (4 / 3 : ℝ) * Real.pi * r₁ ^ 3 := fun q ↦ by
        have hle := setIntegral_le_integral (s := R) (hball_int q) (Eventually.of_forall fun w ↦ by
          by_cases hw : w ∈ Metric.ball (u q) r₁ <;> simp [hw])
        have hvol_ball : ∫ w : Space3, (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w =
            (4 / 3 : ℝ) * Real.pi * r₁ ^ 3 := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal hr₁.le,
            ENNReal.toReal_ofReal (by positivity)]
          ring
        linarith
      have hint_A : 1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀ ≤
          (volume.real R)⁻¹ * ∫ w in R, A.indicator (fun _ ↦ (1 : ℝ)) w := by
        have hsum_int : IntegrableOn
            (fun w ↦ ∑ q : Fin (l' + m),
              (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w) R :=
          integrable_finsetSum Finset.univ fun q _ ↦ (hball_int q).integrableOn
        have hmono_w := integral_mono
          ((integrableOn_const (hs := (volume_lt_top_of_real_pos hR_pos).ne)).sub hsum_int)
          hA_int hpt_x
        dsimp only [Pi.sub_apply] at hmono_w
        rw [integral_sub (integrableOn_const (hs := (volume_lt_top_of_real_pos hR_pos).ne))
          hsum_int, setIntegral_const, smul_eq_mul, mul_one,
          integral_finsetSum Finset.univ fun q _ ↦ (hball_int q).integrableOn] at hmono_w
        have hsum_le : ∑ q : Fin (l' + m),
            ∫ w in R, (Metric.ball (u q) r₁).indicator (fun _ ↦ (1 : ℝ)) w ≤
            ((l' + m : ℕ) : ℝ) * ((4 / 3 : ℝ) * Real.pi * r₁ ^ 3) := by
          simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (l' + m))))
            fun q _ ↦ hsingle q
        have hmul := mul_le_mul_of_nonneg_left (by linarith :
          volume.real R - ((l' + m : ℕ) : ℝ) * ((4 / 3 : ℝ) * Real.pi * r₁ ^ 3) ≤
            ∫ w in R, A.indicator (fun _ ↦ (1 : ℝ)) w) (inv_nonneg.mpr hR_pos.le)
        have hcalc : (volume.real R)⁻¹ *
            (volume.real R - ((l' + m : ℕ) : ℝ) * ((4 / 3 : ℝ) * Real.pi * r₁ ^ 3)) =
            1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀ := by
          rw [mul_sub, inv_mul_cancel₀ hR_pos.ne']
          calc 1 - (volume.real R)⁻¹ * (((l' + m : ℕ) : ℝ) * ((4 / 3 : ℝ) * Real.pi * r₁ ^ 3))
              = 1 - ((l' + m : ℕ) : ℝ) * ((4 / 3 : ℝ) * Real.pi * r₁ ^ 3 / volume.real R) := by
                ring
            _ = 1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀ := by rw [hratio]; ring
        linarith
      have hFm_nn : 0 ≤ F_m z := by
        dsimp only [F_m]; by_cases hz : z ∈ sepConfigSet l' m r₁ x₀ <;> simp [hz]
      have hFub_x : ∫ x in R, F (e.symm (x, z)) =
          F_m z * ∫ x in R, A.indicator (fun _ ↦ (1 : ℝ)) x := by
        simp_rw [hsplit_F, integral_const_mul]; rfl
      calc (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀) * F_m z
          ≤ ((volume.real R)⁻¹ * ∫ x in R, A.indicator (fun _ ↦ (1 : ℝ)) x) * F_m z :=
            mul_le_mul_of_nonneg_right hint_A hFm_nn
        _ = (volume.real R)⁻¹ * ∫ x in R, F (e.symm (x, z)) := by rw [hFub_x]; ring
    have hmono := integral_mono (hFm_int.const_mul _)
      (hInt_prod.integral_prod_right.const_mul (volume.real R)⁻¹) hinner
    simp_rw [integral_const_mul] at hmono
    have hpow_split : volume.real R ^ (-((m + 1 : ℕ) : ℝ)) =
        volume.real R ^ (-(m : ℝ)) * (volume.real R)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, show -((m : ℝ) + 1) = -(m : ℝ) + (-1 : ℝ) by ring,
        Real.rpow_add hR_pos, Real.rpow_neg_one]
    have hIco : ∏ j ∈ Finset.Ico l' (l' + (m + 1)), (1 - (j : ℝ) / (N : ℝ) * h₀) =
        (∏ j ∈ Finset.Ico l' (l' + m), (1 - (j : ℝ) / (N : ℝ) * h₀)) *
          (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀) := by
      rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right l' m)]
    have hfac_nn : 0 ≤ 1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀ := by
      have hjN : ((l' + m : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : l' + m ≤ N))
      nlinarith [mul_le_mul hjN hh₀ hh0_nn zero_le_one]
    calc ∏ j ∈ Finset.Ico l' (l' + (m + 1)), (1 - (j : ℝ) / (N : ℝ) * h₀)
        = (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀) *
            ∏ j ∈ Finset.Ico l' (l' + m), (1 - (j : ℝ) / (N : ℝ) * h₀) := by rw [hIco, mul_comm]
      _ ≤ (1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀) *
            (volume.real R ^ (-(m : ℝ)) * ∫ z in S_m, F_m z) :=
          mul_le_mul_of_nonneg_left ih' hfac_nn
      _ = volume.real R ^ (-(m : ℝ)) *
            ((1 - ((l' + m : ℕ) : ℝ) / (N : ℝ) * h₀) * ∫ z in S_m, F_m z) := by ring
      _ ≤ volume.real R ^ (-(m : ℝ)) *
            ((volume.real R)⁻¹ * ∫ z in S_m, ∫ x in R, F (e.symm (x, z))) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hR_pos.le _)
      _ = volume.real R ^ (-((m + 1 : ℕ) : ℝ)) * ∫ y in S_m1, F y := by
          rw [hpow_split, ← hFub]; ring

private lemma posPart_energy_ge_exp_neg {Φ Φ' : ℝ → ℝ} {s δ r₀ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hr₀ : 0 < r₀) (hΦ_le : ∀ r ≥ r₀, Φ r ≤ 0)
    {N l' m : ℕ} (hN : 1 ≤ N) (hlm : l' + m ≤ N) {k K ε b D ρ : ℝ}
    (hkn : k ≤ 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh₀ : 4 * Real.pi * r₀ ^ 3 * ρ / (3 * D) ≤ 1) (x₀ : Config3 l') :
    let h₀ := 4 * Real.pi * r₀ ^ 3 * ρ / (3 * D)
    let n := 3 * (N : ℝ) / 2
    Real.exp (-n * ((2 / 3) * morreyPhiSeries h₀)) ≤
      volume.real R ^ (-(m : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin m ↦ R),
          posPart (1 - (b / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)) ^ (n - k) := by
  intro h₀ n
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hρ_nn : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hscale ▸ by positivity) hR_pos
  have hh0_nn : 0 ≤ h₀ := by dsimp only [h₀]; positivity
  let F : Config3 m → ℝ := (sepConfigSet l' m (r₀ * ε) x₀).indicator fun _ ↦ 1
  have hF_int : IntegrableOn F S :=
    Integrable.of_bound ((measurable_const.indicator
      (measurableSet_sepConfigSet l' m (r₀ * ε) x₀)).aestronglyMeasurable.restrict) 1
      (Eventually.of_forall fun y ↦ by
        dsimp only [F]; by_cases h : y ∈ sepConfigSet l' m (r₀ * ε) x₀ <;> simp [h])
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := m)
  have hrhs_int : IntegrableOn (fun y ↦
      posPart (1 - (b / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)) ^ (n - k)) S :=
    integrableOn_posPart_energy
      ((aestronglyMeasurable_wFree K ε hcont hε S).add
        (aestronglyMeasurable_wCross K ε hcont hε x₀ S))
      hW_lb hM_nn (div_nonneg hb hn_pos.le) (sub_nonneg.mpr hkn) hR_pos
  have hpt : ∀ y : Config3 m,
      F y ≤ posPart (1 - (b / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)) ^ (n - k) :=
    fun y ↦ by
      dsimp only [F]
      by_cases hy : y ∈ sepConfigSet l' m (r₀ * ε) x₀
      · rw [Set.indicator_of_mem hy]
        have hW_np : W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y ≤ 0 := by
          rw [W_Nl_free_def, W_Nl_cross_def]
          have h1 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε) ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
              hΦ_le _ ((le_div_iff₀ hε).mpr (hy.1 i j hj))
          have h2 : ∑ i : Fin l', ∑ j : Fin m, Φ (‖x₀ i - y j‖ / ε) ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
              hΦ_le _ ((le_div_iff₀ hε).mpr (hy.2 i j))
          nlinarith
        have hbn : (b / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb hn_pos.le) hW_np
        have h1_le : 1 ≤ posPart (1 - (b / n) * (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)) :=
          (by linarith : (1 : ℝ) ≤ 1 - (b / n) *
            (W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)).trans (le_max_left _ _)
        simpa using Real.rpow_le_rpow zero_le_one h1_le (sub_nonneg.mpr hkn)
      · rw [Set.indicator_of_notMem hy]; exact Real.rpow_nonneg (posPart_nonneg _) _
  have hstep := sepConfigSet_step hr₀ hε hR_pos hN hlm hD hscale hh₀ x₀
  have hprod := (prod_one_sub_div_mul_ge_exp 0 N hh0_nn hh₀).trans
    (prod_Ico_zero_le_Ico hlm hh0_nn hh₀)
  have hn_eq : -(N : ℝ) * morreyPhiSeries h₀ = -n * ((2 / 3) * morreyPhiSeries h₀) := by
    dsimp only [n]; ring
  rw [hn_eq] at hprod
  exact (hprod.trans hstep).trans
    (mul_le_mul_of_nonneg_left (integral_mono hF_int hrhs_int hpt)
      (Real.rpow_nonneg hR_pos.le _))

/-- Cutoff lower bound `(6.8)` of Lemma 6.2a for `D_{Nkl}^{n-k}` when `Φ(r) ≤ 0` for `r ≥ r₀`. -/
theorem D_Nkl_pow_ge_exp_neg {Φ Φ' : ℝ → ℝ} {s δ r₀ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hr₀ : 0 < r₀) (hΦ_le : ∀ r ≥ r₀, Φ r ≤ 0)
    {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N) {k K ε b D ρ : ℝ}
    (hkn : k ≤ 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh₀ : 4 * Real.pi * r₀ ^ 3 * ρ / (3 * D) ≤ 1) (x₀ : Config3 l) :
    Real.exp (-(3 * (N : ℝ) / 2) *
        ((2 / 3) * morreyPhiSeries (4 * Real.pi * r₀ ^ 3 * ρ / (3 * D)))) ≤
      D_Nkl_pow N k l K ε Φ R x₀ b := by
  have h1 := posPart_energy_ge_exp_neg hΦ hr₀ hΦ_le hN (Nat.add_sub_of_le hl).le hkn hK hε hb
    hD hR_pos hscale hh₀ x₀
  rw [D_Nkl_pow_def]
  exact h1.trans_eq (by
    dsimp only; congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [mul_add, sub_sub])

/-- Cutoff lower bound `(6.8)` of Lemma 6.2a for `C_{Nkl}^{n-k}` when `Φ(r) ≤ 0` for `r ≥ r₀`. -/
theorem C_Nkl_pow_ge_exp_neg {Φ Φ' : ℝ → ℝ} {s δ r₀ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hr₀ : 0 < r₀) (hΦ_le : ∀ r ≥ r₀, Φ r ≤ 0)
    {N l : ℕ} (hN : 1 ≤ N) {k K ε b D ρ : ℝ}
    (hkn : k ≤ 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hscale : (N : ℝ) * D * ε ^ 3 = ρ * volume.real R)
    (hh₀ : 4 * Real.pi * r₀ ^ 3 * ρ / (3 * D) ≤ 1) :
    Real.exp (-(3 * (N : ℝ) / 2) *
        ((2 / 3) * morreyPhiSeries (4 * Real.pi * r₀ ^ 3 * ρ / (3 * D)))) ≤
      C_Nkl_pow N k l K ε Φ R b := by
  have hlm : 0 + (N - l) ≤ N := by omega
  have h1 := posPart_energy_ge_exp_neg hΦ hr₀ hΦ_le hN hlm hkn hK hε hb hD hR_pos hscale hh₀
    Fin.elim0
  rw [C_Nkl_pow_def]
  exact h1.trans_eq (by
    dsimp only; congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [W_Nl_cross_def]; simp)

end Papers.arxiv_2608_10612
