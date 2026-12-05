module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00406.SU2Coefficients
public import Papers.arxiv_2601_00406.SU2PoissonAsymptotics

/-!
# Large-$k$ Semiclassical Asymptotics for $SU(2)_k$ (Section 2.2.2, Result-4)

Formalization under standard Lean axioms of Section 2.2.2 of Sain and Dwivedi
(`arXiv:2601.00406v1`):

* Eq. (2.29) (`M0Mkasymp`): exact large-$k$ asymptotics of $M_0(k, n)$ and $M_k(k, n)$ for
  $n = 1$ ($2\pi^2 / k^3$), $n = 2$ ($\pi^2 ((-1)^r + 1)^2 / (4 k^3)$ and $4 / k$), and
  $n \ge 3$ ($C(r, n) / k$ and $D(r, n) / k$ along $k \equiv r \pmod n$).
* Eqs. (2.31)–(2.34), **Result-4**: convergence of the large-party eigenvalues
  $\lambda_0^{\mathrm{LP}}, \lambda_k^{\mathrm{LP}}$ and large-party entanglement entropy
  $\mathrm{EE}_{\mathrm{LP}}$ to `su2AsympEntropy` along $k \equiv r \pmod n$ (both via subsequences
  $q \mapsto q n + r$ and the residue-class filter `atTop ⊓ 𝓟 {k | k % n = r}`), plus the
  reduced-density-matrix double limit and odd-$n$ / even-$n$-odd-$r$ corollaries (`Arxiv.tex:380`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open CategoryTheory Complex Filter Matrix
open scoped Real Topology

/-! ### 1. Rescaling and Residue-Filter Helpers -/

private lemma tendsto_natCast_add_two_atTop :
    Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil B, fun k hk ↦ by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ k := Nat.cast_le.mpr hk
    push_cast; linarith⟩

private lemma tendsto_mul_add_atTop (n r : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun q : ℕ ↦ q * n + r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun q hq ↦ by nlinarith⟩

private lemma tendsto_natCast_div_add_two :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h2 : Tendsto (fun k : ℕ ↦ 2 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_add_two_atTop
  have h1 : Tendsto (fun k : ℕ ↦ 1 - 2 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h2
  rw [sub_zero] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hpos ⊢; field_simp [hpos]; ring

private lemma tendsto_natCast_cube_div_add_two_cube :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 / ((k + 2 : ℕ) : ℝ) ^ 3) atTop (𝓝 1) := by
  simpa only [div_pow, one_pow] using tendsto_natCast_div_add_two.pow 3

private lemma tendsto_inf_principal_mod {α : Type*} {f : ℕ → α} {l : Filter α}
    {n r : ℕ} (hn : 1 ≤ n) (_hr : r < n)
    (h : Tendsto (fun q : ℕ ↦ f (q * n + r)) atTop l) :
    Tendsto f (atTop ⊓ 𝓟 {k : ℕ | k % n = r}) l := by
  rw [Filter.tendsto_def] at h ⊢
  intro U hU
  rw [Filter.mem_inf_principal]
  rcases Filter.mem_atTop_sets.mp (h U hU) with ⟨Q, hQ⟩
  refine Filter.mem_atTop_sets.mpr ⟨Q * n + r, fun k hk hmod ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hmod
  have hdiv : k = (k / n) * n + r := by
    have heq := Nat.div_add_mod k n
    rw [hmod, mul_comm] at heq
    exact heq.symm
  have hQle : Q ≤ k / n := by nlinarith
  simpa only [Set.mem_preimage, ← hdiv] using hQ (k / n) hQle

/-- The residue-class filter `atTop ⊓ 𝓟 {k : ℕ | k % n = r}` is non-trivial (`NeBot`) whenever
$1 \le n$ and $r < n$, ensuring all filtered asymptotic limits are non-vacuous. -/
theorem atTop_inf_principal_mod_neBot {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    (atTop ⊓ 𝓟 {k : ℕ | k % n = r}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  rw [Filter.mem_atTop_sets] at hU
  rcases hU with ⟨K₀, hK₀⟩
  refine ⟨K₀ * n + r, hK₀ (K₀ * n + r) (by nlinarith), ?_⟩
  simp only [Set.mem_ofPred_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

private lemma norm_mul_sq_from_rpow32 (K : ℝ) (hK : 0 < K) (z : ℂ) :
    K ^ 3 * ‖z‖ ^ 2 = ‖((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hK.le _), mul_pow,
    ← Real.rpow_natCast K 3, ← Real.rpow_natCast (K ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hK.le]
  norm_num

private lemma norm_mul_sq_from_sqrt (K : ℝ) (hK : 0 < K) (z : ℂ) :
    K * ‖z‖ ^ 2 = ‖(Real.sqrt K : ℂ) * z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K), mul_pow,
    Real.sq_sqrt hK.le]

/-! ### 2. Eq. (2.29) (`M0Mkasymp`): Cases `n = 1` and `n = 2` -/

private lemma norm_su2BoundaryLimit (n : ℕ) (hn : 1 ≤ n) :
    ‖((Real.sqrt (2 * Real.pi) / (4 * ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (3 * Complex.I * Real.pi / 4) * ((2 * Real.pi ^ 2 : ℝ) : ℂ)‖ =
      Real.sqrt (2 * Real.pi) * Real.pi ^ 2 / (2 * ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : ‖Complex.exp (3 * Complex.I * Real.pi / 4)‖ = 1 := by
    rw [show (3 * Complex.I * (Real.pi : ℂ) / 4 : ℂ) =
        (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  field_simp; ring

/-- Eq. (2.29), $n = 1$, $M_0$ branch: $k^3 M_0(k, 1) \to 2\pi^2$ as $k \to \infty$. -/
theorem tendsto_cube_mul_su2M0_n1 :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * su2M0 k 1) atTop (𝓝 (2 * Real.pi ^ 2)) := by
  obtain ⟨C, _, hbd⟩ := norm_tsum_su2Is_sub_sum_le 1
  have hS1 : Finset.Icc (0 : ℤ) ((1 : ℕ) / 2 : ℕ) = {0} := by decide
  have htail : Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((∑' s : ℤ, su2Is 1 s K) - su2Is 1 0 K)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun K : ℝ ↦ C * K ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    have hsum := hbd K hK
    have hIcc : ∑ s ∈ Finset.Icc (0 : ℤ) ((1 : ℕ) / 2 : ℕ), su2Is 1 s K = su2Is 1 0 K := by
      rw [hS1, Finset.sum_singleton]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hK.le _)]
    have hle := hsum.2
    rw [hIcc] at hle
    refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hK.le _)).trans_eq ?_
    rw [div_eq_mul_inv C (K ^ 2), ← mul_assoc, mul_comm (K ^ (3 / 2 : ℝ)) C, mul_assoc,
      ← Real.rpow_natCast K 2, ← Real.rpow_neg hK.le, ← Real.rpow_add hK]
    congr 2; norm_num
  have hI0 := tendsto_su2Is_zero (n := 1) (by omega)
  let L₁ : ℂ := ((Real.sqrt (2 * Real.pi) / (4 * (((1 : ℕ) : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) :
      ℝ) : ℂ) * Complex.exp (3 * Complex.I * Real.pi / 4) * ((2 * Real.pi ^ 2 : ℝ) : ℂ)
  have htsum_lim : Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∑' s : ℤ, su2Is 1 s K)
      atTop (𝓝 L₁) := by
    have hadd := hI0.add htail
    rw [add_zero] at hadd
    exact hadd.congr fun K ↦ by ring
  have hL0_lim : Tendsto (fun k : ℕ ↦
      ((((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * su2L0 k 1) atTop
      (𝓝 ((2 * Complex.exp (-Complex.I * Real.pi * ((1 : ℕ) : ℂ) / 4)) * L₁)) := by
    have hmul := (tendsto_const_nhds
      (x := 2 * Complex.exp (-Complex.I * Real.pi * ((1 : ℕ) : ℂ) / 4))).mul
      (htsum_lim.comp tendsto_natCast_add_two_atTop)
    refine hmul.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [su2L0_eq_tsum_su2Is k 1]; ring
  have hnorm_sq_lim : Tendsto (fun k : ℕ ↦ ‖((((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      su2L0 k 1‖ ^ 2) atTop
      (𝓝 (‖(2 * Complex.exp (-Complex.I * Real.pi * ((1 : ℕ) : ℂ) / 4)) * L₁‖ ^ 2)) :=
    (((continuous_norm.tendsto _).comp hL0_lim).pow 2).congr fun _ ↦ rfl
  have hL_norm_sq : ‖(2 * Complex.exp (-Complex.I * Real.pi * ((1 : ℕ) : ℂ) / 4)) * L₁‖ ^ 2 =
      2 * Real.pi ^ 2 := by
    have hexp : ‖Complex.exp (-Complex.I * Real.pi * ((1 : ℕ) : ℂ) / 4)‖ = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * ((1 : ℕ) : ℂ) / 4 =
          (((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hL₁_norm : ‖L₁‖ = Real.pi / Real.sqrt 2 := by
      dsimp only [L₁]
      rw [norm_su2BoundaryLimit 1 (by omega), Nat.cast_one, one_mul]
      have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
          Real.rpow_one]
      have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) Real.pi
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hpi32, h2pi]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      have hnep : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hne, hnep, Real.pi_ne_zero]
      linarith [hsq2]
    rw [norm_mul, norm_mul, h2, hexp, mul_one, hL₁_norm, mul_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  rw [hL_norm_sq] at hnorm_sq_lim
  have hK3 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 3 * su2M0 k 1) atTop
      (𝓝 (2 * Real.pi ^ 2)) := by
    refine hnorm_sq_lim.congr fun k ↦ ?_
    rw [su2M0_eq_norm_sq, norm_mul_sq_from_rpow32 _ (by positivity)]
  have hprod := tendsto_natCast_cube_div_add_two_cube.mul hK3
  rw [one_mul] at hprod
  refine hprod.congr fun k ↦ ?_
  have hne : ((k + 2 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
  field_simp [hne]

/-- Eq. (2.29), $n = 1$, $M_k$ branch: $k^3 M_k(k, 1) \to 2\pi^2$ as $k \to \infty$. -/
theorem tendsto_cube_mul_su2Mk_n1 :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * su2Mk k 1) atTop (𝓝 (2 * Real.pi ^ 2)) := by
  refine tendsto_cube_mul_su2M0_n1.congr fun k ↦ ?_
  rw [su2M0_eq_su2Mk_of_odd k (by decide : Odd 1)]

private lemma tendsto_cube_mul_su2M0_n2_even :
    Tendsto (fun q : ℕ ↦ ((2 * q : ℕ) : ℝ) ^ 3 * su2M0 (2 * q) 2) atTop (𝓝 (Real.pi ^ 2)) := by
  obtain ⟨C, _, hbd⟩ := norm_tsum_su2Is_sub_sum_le 2
  have hS2 : Finset.Icc (0 : ℤ) ((2 : ℕ) / 2 : ℕ) = {0, 1} := by decide
  have htail : Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((∑' s : ℤ, su2Is 2 s K) - (su2Is 2 0 K + su2Is 2 1 K))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun K : ℝ ↦ C * K ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    have hsum := hbd K hK
    have hIcc : ∑ s ∈ Finset.Icc (0 : ℤ) ((2 : ℕ) / 2 : ℕ), su2Is 2 s K =
        su2Is 2 0 K + su2Is 2 1 K := by
      rw [hS2, Finset.sum_pair (by decide)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hK.le _)]
    have hle := hsum.2
    rw [hIcc] at hle
    refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hK.le _)).trans_eq ?_
    rw [div_eq_mul_inv C (K ^ 2), ← mul_assoc, mul_comm (K ^ (3 / 2 : ℝ)) C, mul_assoc,
      ← Real.rpow_natCast K 2, ← Real.rpow_neg hK.le, ← Real.rpow_add hK]
    congr 2; norm_num
  let L₂ : ℂ := ((Real.sqrt (2 * Real.pi) / (4 * (((2 : ℕ) : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) :
      ℝ) : ℂ) * Complex.exp (3 * Complex.I * Real.pi / 4) * ((2 * Real.pi ^ 2 : ℝ) : ℂ)
  have hI0 := (tendsto_su2Is_zero (n := 2) (by omega)).comp
    (tendsto_natCast_add_two_atTop.comp (tendsto_mul_add_atTop 2 0 (by omega)))
  have hI1_raw := (tendsto_su2Is_right (n := 2) (s := 1) (by omega) rfl).comp
    (tendsto_natCast_add_two_atTop.comp (tendsto_mul_add_atTop 2 0 (by omega)))
  have hI1 : Tendsto (fun q : ℕ ↦
      ((((2 * q + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        su2Is 2 1 ((2 * q + 2 : ℕ) : ℝ)) atTop (𝓝 L₂) := by
    refine hI1_raw.congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    have hexp : Complex.exp (-Complex.I * (((q * 2 + 0 + 2 : ℕ) : ℝ) : ℂ) *
        ((-(((2 : ℕ) : ℝ) * Real.pi / 2) : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (((q * 2 + 0 + 2 : ℕ) : ℝ) : ℂ) *
          ((-(((2 : ℕ) : ℝ) * Real.pi / 2) : ℝ) : ℂ) =
          (((q + 1 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [mul_assoc, hexp, one_mul, show q * 2 + 0 + 2 = 2 * q + 2 by ring]
  have hI0' : Tendsto (fun q : ℕ ↦
      ((((2 * q + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        su2Is 2 0 ((2 * q + 2 : ℕ) : ℝ)) atTop (𝓝 L₂) :=
    hI0.congr fun q ↦ by simp only [Function.comp_def, add_zero, mul_comm q 2]
  have htail' : Tendsto (fun q : ℕ ↦
      ((((2 * q + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((∑' s : ℤ, su2Is 2 s ((2 * q + 2 : ℕ) : ℝ)) -
          (su2Is 2 0 ((2 * q + 2 : ℕ) : ℝ) + su2Is 2 1 ((2 * q + 2 : ℕ) : ℝ)))) atTop (𝓝 0) :=
    (htail.comp (tendsto_natCast_add_two_atTop.comp (tendsto_mul_add_atTop 2 0 (by omega)))).congr
      fun q ↦ by simp only [Function.comp_def, add_zero, mul_comm q 2]
  have htsum_lim : Tendsto (fun q : ℕ ↦
      ((((2 * q + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ∑' s : ℤ, su2Is 2 s ((2 * q + 2 : ℕ) : ℝ)) atTop (𝓝 (2 * L₂)) := by
    have hadd := (hI0'.add hI1).add htail'
    rw [add_zero, ← two_mul] at hadd
    exact hadd.congr fun q ↦ by ring
  have hL0_lim : Tendsto (fun q : ℕ ↦
      ((((2 * q + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * su2L0 (2 * q) 2) atTop
      (𝓝 ((2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)) * (2 * L₂))) := by
    have hmul := (tendsto_const_nhds
      (x := 2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4))).mul htsum_lim
    refine hmul.congr fun q ↦ ?_
    rw [su2L0_eq_tsum_su2Is (2 * q) 2]; ring
  have hnorm_sq_lim : Tendsto (fun q : ℕ ↦ ‖((((2 * q + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      su2L0 (2 * q) 2‖ ^ 2) atTop
      (𝓝 (‖(2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)) * (2 * L₂)‖ ^ 2)) :=
    (((continuous_norm.tendsto _).comp hL0_lim).pow 2).congr fun _ ↦ rfl
  have hL_norm_sq :
      ‖(2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)) * (2 * L₂)‖ ^ 2 =
      Real.pi ^ 2 := by
    have hexp : ‖Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)‖ = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * ((2 : ℕ) : ℂ) / 4 =
          (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hL₂_norm : ‖L₂‖ = Real.pi / 4 := by
      dsimp only [L₂]
      rw [norm_su2BoundaryLimit 2 (by omega), Nat.cast_ofNat]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h32 : (2 * Real.pi) ^ (3 / 2 : ℝ) = (2 * Real.pi) * Real.sqrt (2 * Real.pi) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h2pi_pos,
          Real.rpow_one]
      rw [h32]
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hne, Real.pi_ne_zero]; ring
    rw [norm_mul, norm_mul, norm_mul, h2, hexp, mul_one, hL₂_norm]
    ring
  rw [hL_norm_sq] at hnorm_sq_lim
  have hK3 : Tendsto (fun q : ℕ ↦ ((2 * q + 2 : ℕ) : ℝ) ^ 3 * su2M0 (2 * q) 2) atTop
      (𝓝 (Real.pi ^ 2)) := by
    refine hnorm_sq_lim.congr fun q ↦ ?_
    rw [su2M0_eq_norm_sq, norm_mul_sq_from_rpow32 _ (by positivity)]
  have hscale :
      Tendsto (fun q : ℕ ↦ ((2 * q : ℕ) : ℝ) ^ 3 / ((2 * q + 2 : ℕ) : ℝ) ^ 3) atTop (𝓝 1) :=
    (tendsto_natCast_cube_div_add_two_cube.comp
      (tendsto_mul_add_atTop 2 0 (by omega))).congr fun q ↦ by
      simp only [Function.comp_def, add_zero, mul_comm q 2]
  have hprod := hscale.mul hK3
  rw [one_mul] at hprod
  refine hprod.congr fun q ↦ ?_
  have hne : ((2 * q + 2 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
  field_simp [hne]

/-- Eq. (2.29), $n = 2$, $M_0$ branch (subsequence along $k \equiv r \pmod 2$):
$k^3 M_0(k, 2) \to \pi^2 ((-1)^r + 1)^2 / 4$. -/
theorem tendsto_cube_mul_su2M0_n2 (r : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q * 2 + r : ℕ) : ℝ) ^ 3 * su2M0 (q * 2 + r) 2) atTop
      (𝓝 (Real.pi ^ 2 * ((-1 : ℝ) ^ r + 1) ^ 2 / 4)) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hlim_val : Real.pi ^ 2 * ((-1 : ℝ) ^ (t + t) + 1) ^ 2 / 4 = Real.pi ^ 2 := by
      have hev : Even (t + t) := ⟨t, rfl⟩
      rw [hev.neg_one_pow]; norm_num
    rw [hlim_val]
    have hshift : Tendsto (fun q : ℕ ↦ ((2 * (q + t) : ℕ) : ℝ) ^ 3 * su2M0 (2 * (q + t)) 2) atTop
        (𝓝 (Real.pi ^ 2)) :=
      tendsto_cube_mul_su2M0_n2_even.comp (tendsto_add_atTop_nat t)
    exact hshift.congr fun q ↦ by rw [show 2 * (q + t) = q * 2 + (t + t) by ring]
  · have hlim_val : Real.pi ^ 2 * ((-1 : ℝ) ^ (2 * t + 1) + 1) ^ 2 / 4 = 0 := by
      have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
      rw [hodd.neg_one_pow]; norm_num
    rw [hlim_val]
    refine tendsto_const_nhds.congr fun q ↦ ?_
    have hodd_k : Odd (q * 2 + (2 * t + 1)) := ⟨q + t, by ring⟩
    rw [su2M0_eq_zero_of_mod_four_eq_two hodd_k (by decide : 2 % 4 = 2), mul_zero]

/-- Eq. (2.29), $n = 2$, $M_0$ branch (filtered form along `atTop ⊓ 𝓟 {k | k % 2 = r}`). -/
theorem tendsto_cube_mul_su2M0_n2_mod {r : ℕ} (hr : r < 2) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * su2M0 k 2)
      (atTop ⊓ 𝓟 {k : ℕ | k % 2 = r}) (𝓝 (Real.pi ^ 2 * ((-1 : ℝ) ^ r + 1) ^ 2 / 4)) :=
  tendsto_inf_principal_mod (by omega) hr (tendsto_cube_mul_su2M0_n2 r)

/-- Consequently, $k M_0(k, 2) \to 0$ as $k \to \infty$ (unconditionally over all
$k \in \mathbb{N}$). -/
theorem tendsto_mul_su2M0_n2 :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * su2M0 k 2) atTop (𝓝 0) := by
  have hev : Tendsto (fun q : ℕ ↦ ((2 * q : ℕ) : ℝ) * su2M0 (2 * q) 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun q : ℕ ↦ (((2 * q : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h2q : Tendsto (fun q : ℕ ↦ ((2 * q : ℕ) : ℝ) ^ 2) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil B + 1, fun q hq ↦ ?_⟩
        have h1 : B ≤ (q : ℝ) := by
          have : (Nat.ceil B : ℝ) + 1 ≤ q := by exact_mod_cast hq
          linarith [Nat.le_ceil B]
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        have h2 : (q : ℝ) ≤ ((2 * q : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        linarith
      exact tendsto_inv_atTop_zero.comp h2q
    have hmul := hinv.mul tendsto_cube_mul_su2M0_n2_even
    rw [zero_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
    have hne : ((2 * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  rw [tendsto_iff_eventually]
  intro p hp
  have hp0 : p 0 := mem_of_mem_nhds hp
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hev.eventually hp)
  refine eventually_atTop.mpr ⟨2 * Q₀, fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | hkodd
  · rw [show q + q = 2 * q by ring]
    exact hQ₀ q (by omega)
  · rw [su2M0_eq_zero_of_mod_four_eq_two hkodd (by decide : 2 % 4 = 2), mul_zero]
    exact hp0

/-- Eq. (2.29), $n = 2$, $M_k$ branch: $k M_k(k, 2) \to 4$ as $k \to \infty$. -/
theorem tendsto_mul_su2Mk_n2 :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * su2Mk k 2) atTop (𝓝 4) := by
  obtain ⟨C, _, hbd⟩ := norm_tsum_su2Js_sub_sum_le 2
  let φ₀ : ℝ := -Real.pi * (2 * ((1 : ℤ) : ℝ) - 1) ^ 2 / (2 * (2 : ℝ))
  let phase : ℝ → ℂ := fun K ↦ Complex.exp (-Complex.I * (K : ℂ) * (φ₀ : ℂ))
  have hphase_norm (K : ℝ) : ‖phase K‖ = 1 := norm_cexp_neg_I_mul_mul K φ₀
  have hS2 : Finset.Icc (1 : ℤ) (((2 + 1) / 2 : ℕ) : ℤ) = {1} := by decide
  have htail : Tendsto (fun K : ℝ ↦
      (Real.sqrt K : ℂ) * phase K * ((∑' s : ℤ, su2Js 2 s K) - su2Js 2 1 K)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun K : ℝ ↦ C * K ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2))
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    have hsum := hbd K hK
    have hIcc : ∑ s ∈ Finset.Icc (1 : ℤ) (((2 + 1) / 2 : ℕ) : ℤ), su2Js 2 s K = su2Js 2 1 K := by
      rw [hS2, Finset.sum_singleton]
    rw [norm_mul, norm_mul, hphase_norm K, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg K)]
    have hle := hsum.2
    rw [hIcc] at hle
    refine (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg K)).trans_eq ?_
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Real.sqrt K) C, mul_assoc, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast K 2, ← Real.rpow_neg hK.le, ← Real.rpow_add hK]
    congr 2; norm_num
  have hJ1 := tendsto_su2Js_interior (n := 2) (s := 1) (by omega) (by omega)
  let L : ℂ := (Real.sqrt (2 / (2 : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
      ((Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℤ) : ℝ)) / (2 : ℝ)) ^ 2 : ℝ) : ℂ)
  have hL_norm : ‖L‖ = 1 := by
    dsimp only [L]
    have hsqrt : Real.sqrt (2 / (2 : ℝ)) = 1 := by norm_num
    have hsin : Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℤ) : ℝ)) / (2 : ℝ)) ^ 2 = 1 := by
      rw [show (Real.pi - 2 * Real.pi * ((1 : ℤ) : ℝ)) / (2 : ℝ) = -(Real.pi / 2) by
          push_cast; ring, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    have hexp : ‖Complex.exp (Complex.I * Real.pi / 4)‖ = 1 := by
      rw [show Complex.I * (Real.pi : ℂ) / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hsqrt, hsin, Complex.ofReal_one, one_mul, mul_one, hexp]
  have htsum_lim : Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) * phase K * ∑' s : ℤ, su2Js 2 s K)
      atTop (𝓝 L) := by
    have hadd := hJ1.add htail
    rw [add_zero] at hadd
    exact hadd.congr fun K ↦ by dsimp only [phase, φ₀]; push_cast; ring
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖(Real.sqrt ((k + 2 : ℕ) : ℝ) : ℂ) *
      su2Lk k 2‖ ^ 2) atTop (𝓝 4) := by
    have hnorm := ((continuous_norm.tendsto _).comp
      (((tendsto_const_nhds
        (x := -(2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)))).mul
        (htsum_lim.comp tendsto_natCast_add_two_atTop)))).pow 2
    have hlim4 : ‖-(2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)) * L‖ ^ 2 = 4 := by
      have hexp : ‖Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)‖ = 1 := by
        rw [show -Complex.I * (Real.pi : ℂ) * ((2 : ℕ) : ℂ) / 4 =
            (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_mul, norm_neg, norm_mul, h2, hexp, mul_one, hL_norm, mul_one]; norm_num
    rw [hlim4] at hnorm
    refine hnorm.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [su2Lk_eq_tsum_su2Js k 2]
    have hrew : -(2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)) *
          ((Real.sqrt ((k + 2 : ℕ) : ℝ) : ℂ) * phase ((k + 2 : ℕ) : ℝ) *
            ∑' s : ℤ, su2Js 2 s ((k + 2 : ℕ) : ℝ)) =
        phase ((k + 2 : ℕ) : ℝ) *
          ((Real.sqrt ((k + 2 : ℕ) : ℝ) : ℂ) *
            (-(2 * Complex.exp (-Complex.I * Real.pi * ((2 : ℕ) : ℂ) / 4)) *
              ∑' s : ℤ, su2Js 2 s ((k + 2 : ℕ) : ℝ))) := by ring
    rw [hrew, norm_mul, hphase_norm, one_mul]
  have hK_lim : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * su2Mk k 2) atTop (𝓝 4) := by
    refine hnorm_lim.congr fun k ↦ ?_
    rw [su2Mk_eq_norm_sq, norm_mul_sq_from_sqrt _ (by positivity)]
  have hprod := tendsto_natCast_div_add_two.mul hK_lim
  rw [one_mul] at hprod
  refine hprod.congr fun k ↦ ?_
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-! ### 3. Eq. (2.29) (`M0Mkasymp`): Case `n ≥ 3` -/

private lemma sum_Icc_su2Is_split (n : ℕ) (hn : 2 ≤ n) (f : ℤ → ℂ) :
    ∑ s ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ), f s =
      f 0 + (∑ s ∈ Finset.Icc (1 : ℤ) ((n - 1) / 2 : ℕ), f s) +
        if Even n then f ((n / 2 : ℕ) : ℤ) else 0 := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩
  rw [← Finset.add_sum_erase _ f h0_mem]
  have herase0 : (Finset.Icc (0 : ℤ) (n / 2 : ℕ)).erase 0 = Finset.Icc (1 : ℤ) (n / 2 : ℕ) := by
    ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase0]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    have hm_mem : ((n / 2 : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ) := by
      rw [Finset.mem_Icc]; exact ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ f hm_mem]
    have herasem : (Finset.Icc (1 : ℤ) (n / 2 : ℕ)).erase ((n / 2 : ℕ) : ℤ) =
        Finset.Icc (1 : ℤ) ((n - 1) / 2 : ℕ) := by
      rcases hev with ⟨t, rfl⟩
      ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herasem]; ring
  · simp only [hev, ↓reduceIte]
    have hdiv : (n / 2 : ℕ) = (n - 1) / 2 := by
      rcases Nat.even_or_odd n with h | ⟨t, rfl⟩
      · exact (hev h).elim
      · omega
    rw [hdiv, add_zero]

private lemma sum_Icc_su2Js_split (n : ℕ) (hn : 1 ≤ n) (f : ℤ → ℂ) :
    ∑ s ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ), f s =
      (∑ s ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ), f s) +
        if Odd n then f (((n + 1) / 2 : ℕ) : ℤ) else 0 := by
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    have hm_mem : (((n + 1) / 2 : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ) := by
      rw [Finset.mem_Icc]; exact ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ f hm_mem]
    have herasem : (Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ)).erase (((n + 1) / 2 : ℕ) : ℤ) =
        Finset.Icc (1 : ℤ) (n / 2 : ℕ) := by
      rcases hodd with ⟨t, rfl⟩
      ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herasem, add_comm]
  · simp only [hodd, ↓reduceIte]
    have hdiv : (n + 1) / 2 = n / 2 := by
      rcases Nat.even_or_odd n with ⟨t, rfl⟩ | h
      · omega
      · exact (hodd h).elim
    rw [hdiv, add_zero]

private lemma sum_Icc_int_eq_nat (m : ℕ) (f : ℤ → ℂ) :
    ∑ s ∈ Finset.Icc (1 : ℤ) (m : ℕ), f s = ∑ s ∈ Finset.Icc 1 m, f (s : ℤ) := by
  refine Finset.sum_bij (fun (s : ℤ) _ ↦ s.toNat) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
  · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
  · intro s hs; rw [Finset.mem_Icc] at hs
    exact ⟨(s : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩, by omega⟩
  · intro s hs; rw [Finset.mem_Icc] at hs; congr 1; omega

/-- Eq. (2.29), $n \ge 3$, $M_0$ branch (subsequence along $k = q n + r$):
$k M_0(k, n) \to C(r, n)$ as $q \to \infty$. -/
theorem tendsto_mul_su2M0 {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q * n + r : ℕ) : ℝ) * su2M0 (q * n + r) n) atTop
      (𝓝 (su2LargeKC (r : ℤ) n)) := by
  let K : ℕ → ℝ := fun q ↦ ((q * n + r + 2 : ℕ) : ℝ)
  have hK_atTop : Tendsto K atTop atTop :=
    tendsto_natCast_add_two_atTop.comp (tendsto_mul_add_atTop n r (by omega))
  have hnR : (0 : ℝ) < n := by positivity
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨C, _, hbd⟩ := norm_tsum_su2Is_sub_sum_le n
  have htail : Tendsto (fun q : ℕ ↦ (Real.sqrt (K q) : ℂ) *
      ((∑' s : ℤ, su2Is n s (K q)) -
        ∑ s ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ), su2Is n s (K q))) atTop (𝓝 0) := by
    have hK_tail : Tendsto (fun X : ℝ ↦ (Real.sqrt X : ℂ) *
        ((∑' s : ℤ, su2Is n s X) - ∑ s ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ), su2Is n s X))
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun X : ℝ ↦ C * X ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2))
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg X)]
      refine (mul_le_mul_of_nonneg_left (hbd X hX).2 (Real.sqrt_nonneg X)).trans_eq ?_
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Real.sqrt X) C, mul_assoc, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast X 2, ← Real.rpow_neg hX.le, ← Real.rpow_add hX]
      congr 2; norm_num
    exact hK_tail.comp hK_atTop
  have h0_lim : Tendsto (fun q : ℕ ↦ (Real.sqrt (K q) : ℂ) * su2Is n 0 (K q)) atTop (𝓝 0) :=
    (tendsto_sqrt_mul_su2Is_zero (by omega : 1 ≤ n)).comp hK_atTop
  have htop_lim : Tendsto (fun q : ℕ ↦ if Even n then
      (Real.sqrt (K q) : ℂ) * su2Is n ((n / 2 : ℕ) : ℤ) (K q) else 0) atTop (𝓝 0) := by
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨m, rfl⟩
      exact (tendsto_sqrt_mul_su2Is_right (by omega : 1 ≤ m + m)
        (by omega : 2 * (((m + m) / 2 : ℕ) : ℤ) = m + m)).comp hK_atTop
    · simp only [hev, ↓reduceIte, tendsto_const_nhds]
  have hint_term (s : ℤ) (hs : s ∈ Finset.Icc (1 : ℤ) ((n - 1) / 2 : ℕ)) :
      Tendsto (fun q : ℕ ↦ (Real.sqrt (K q) : ℂ) * su2Is n s (K q)) atTop
        (𝓝 (Complex.exp
            (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
          ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
            ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ)))) := by
    rw [Finset.mem_Icc] at hs
    have hs1 : 1 ≤ s := hs.1
    have hslt : 2 * s < n := by omega
    have hraw := (tendsto_su2Is_interior hs1 hslt).comp hK_atTop
    have hmul := (tendsto_const_nhds (x := Complex.exp
      (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)))).mul hraw
    refine hmul.congr fun q ↦ ?_
    dsimp only [Function.comp_def, K]
    have hexp_eq : Complex.exp
        (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
        Complex.exp (-Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
          (((-2 * Real.pi * (s : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ) +
          -Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            (((-2 * Real.pi * (s : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ)) =
          (((q : ℤ) * s ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hnC]; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    calc Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
          ((Real.sqrt ((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
              (((-2 * Real.pi * (s : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ))) *
            su2Is n s ((q * n + r + 2 : ℕ) : ℝ))
        = (Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
            Complex.exp (-Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
              (((-2 * Real.pi * (s : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ)))) *
          ((Real.sqrt ((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            su2Is n s ((q * n + r + 2 : ℕ) : ℝ)) := by ring
      _ = (Real.sqrt ((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            su2Is n s ((q * n + r + 2 : ℕ) : ℝ) := by rw [hexp_eq, one_mul]
  have hint_sum := tendsto_finsetSum (Finset.Icc (1 : ℤ) ((n - 1) / 2 : ℕ)) hint_term
  have htsum_lim : Tendsto (fun q : ℕ ↦ (Real.sqrt (K q) : ℂ) *
      ∑' s : ℤ, su2Is n s (K q)) atTop
      (𝓝 ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
        ∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
          Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
            ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ))) := by
    have hadd := ((h0_lim.add hint_sum).add htop_lim).add htail
    rw [zero_add, add_zero, add_zero, sum_Icc_int_eq_nat] at hadd
    have hcongr_lim :
        (Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
          ∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
            Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
              ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
          Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * ((s : ℤ) : ℂ) ^ 2 /
              (n : ℂ)) *
            ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
              ((Real.sin (2 * Real.pi * ((s : ℤ) : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    rw [← hcongr_lim] at hadd
    refine hadd.congr fun q ↦ ?_
    have hsplit := sum_Icc_su2Is_split n (by omega) (fun s ↦ su2Is n s (K q))
    have hite : (if Even n then (Real.sqrt (K q) : ℂ) * su2Is n ((n / 2 : ℕ) : ℤ) (K q) else 0) =
        (Real.sqrt (K q) : ℂ) *
          (if Even n then su2Is n ((n / 2 : ℕ) : ℤ) (K q) else 0) := by
      split_ifs <;> simp
    rw [hite]
    calc (Real.sqrt (K q) : ℂ) * su2Is n 0 (K q) +
          ∑ s ∈ Finset.Icc (1 : ℤ) ((n - 1) / 2 : ℕ),
            (Real.sqrt (K q) : ℂ) * su2Is n s (K q) +
          (Real.sqrt (K q) : ℂ) * (if Even n then su2Is n ((n / 2 : ℕ) : ℤ) (K q) else 0) +
          (Real.sqrt (K q) : ℂ) *
            ((∑' s : ℤ, su2Is n s (K q)) - ∑ s ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ), su2Is n s (K q))
        = (Real.sqrt (K q) : ℂ) *
              (su2Is n 0 (K q) + ∑ s ∈ Finset.Icc (1 : ℤ) ((n - 1) / 2 : ℕ), su2Is n s (K q) +
                if Even n then su2Is n ((n / 2 : ℕ) : ℤ) (K q) else 0) +
            (Real.sqrt (K q) : ℂ) * ((∑' s : ℤ, su2Is n s (K q)) -
              ∑ s ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ), su2Is n s (K q)) := by
          rw [← Finset.mul_sum]; ring
      _ = (Real.sqrt (K q) : ℂ) * ∑' s : ℤ, su2Is n s (K q) := by rw [← hsplit]; ring
  have hnorm_lim := (((continuous_norm.tendsto _).comp
    ((tendsto_const_nhds (x := 2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4))).mul
      htsum_lim)).pow 2).congr fun _ ↦ rfl
  have hlim_eq :
      ‖2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) *
        ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
          ∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
            Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
              ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ))‖ ^ 2 =
      su2LargeKC (r : ℤ) n := by
    have hexp1 : ‖Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4)‖ = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * (n : ℂ) / 4 =
          (((-Real.pi * (n : ℝ) / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 : ‖Complex.exp (Complex.I * Real.pi / 4)‖ = 1 := by
      rw [show Complex.I * (Real.pi : ℂ) / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h2, hexp1, mul_one, hexp2, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), su2LargeKC_def]
    ring
  rw [hlim_eq] at hnorm_lim
  have hK_lim : Tendsto (fun q : ℕ ↦ K q * su2M0 (q * n + r) n) atTop
      (𝓝 (su2LargeKC (r : ℤ) n)) := by
    refine hnorm_lim.congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    have hL : (Real.sqrt (K q) : ℂ) * su2L0 (q * n + r) n =
        2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) *
          ((Real.sqrt (K q) : ℂ) * ∑' s : ℤ, su2Is n s (K q)) := by
      rw [su2L0_eq_tsum_su2Is (q * n + r) n]; dsimp only [K]; ring
    rw [su2M0_eq_norm_sq, norm_mul_sq_from_sqrt (K q) (by dsimp [K]; positivity), hL]
  have hscale := tendsto_natCast_div_add_two.comp (tendsto_mul_add_atTop n r (by omega))
  have hprod := hscale.mul hK_lim
  rw [one_mul] at hprod
  refine hprod.congr fun q ↦ ?_
  dsimp only [Function.comp_def, K]
  have hne : ((q * n + r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Eq. (2.29), $n \ge 3$, $M_k$ branch (subsequence along $k = q n + r$):
$k M_k(k, n) \to D(r, n)$ as $q \to \infty$. -/
theorem tendsto_mul_su2Mk {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q * n + r : ℕ) : ℝ) * su2Mk (q * n + r) n) atTop
      (𝓝 (su2LargeKD (r : ℤ) n)) := by
  let K : ℕ → ℝ := fun q ↦ ((q * n + r + 2 : ℕ) : ℝ)
  let qphase : ℕ → ℂ := fun q ↦ Complex.exp (Complex.I * Real.pi * (q : ℂ) / 2)
  have hqphase_norm (q : ℕ) : ‖qphase q‖ = 1 := by
    dsimp only [qphase]
    rw [show Complex.I * (Real.pi : ℂ) * (q : ℂ) / 2 =
        (((Real.pi * (q : ℝ) / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hK_atTop : Tendsto K atTop atTop :=
    tendsto_natCast_add_two_atTop.comp (tendsto_mul_add_atTop n r (by omega))
  have hnR : (0 : ℝ) < n := by positivity
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨C, _, hbd⟩ := norm_tsum_su2Js_sub_sum_le n
  have htail : Tendsto (fun q : ℕ ↦ qphase q * (Real.sqrt (K q) : ℂ) *
      ((∑' s : ℤ, su2Js n s (K q)) -
        ∑ s ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ), su2Js n s (K q))) atTop (𝓝 0) := by
    have hK_tail : Tendsto (fun X : ℝ ↦ Real.sqrt X *
        ‖(∑' s : ℤ, su2Js n s X) -
          ∑ s ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ), su2Js n s X‖) atTop (𝓝 0) := by
      have hzero : Tendsto (fun X : ℝ ↦ C * X ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2))
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hbd X hX).2 (Real.sqrt_nonneg X)).trans_eq ?_
      rw [div_eq_mul_inv C (X ^ 2), ← mul_assoc, mul_comm (Real.sqrt X) C, mul_assoc,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast X 2, ← Real.rpow_neg hX.le, ← Real.rpow_add hX]
      congr 2; norm_num
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (hK_tail.comp hK_atTop).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [norm_mul, norm_mul, hqphase_norm q, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have htop_lim : Tendsto (fun q : ℕ ↦ qphase q * (if Odd n then
      (Real.sqrt (K q) : ℂ) * su2Js n (((n + 1) / 2 : ℕ) : ℤ) (K q) else 0)) atTop (𝓝 0) := by
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]
      have h0 : Tendsto (fun q : ℕ ↦
          (Real.sqrt (K q) : ℂ) * su2Js n (((n + 1) / 2 : ℕ) : ℤ) (K q)) atTop (𝓝 0) :=
        (tendsto_sqrt_mul_su2Js_right (by omega : 1 ≤ n)
          (by rcases hodd with ⟨t, rfl⟩; omega)).comp hK_atTop
      rw [tendsto_zero_iff_norm_tendsto_zero] at h0 ⊢
      refine h0.congr fun q ↦ ?_
      rw [norm_mul, norm_mul, hqphase_norm q, one_mul, ← norm_mul]
    · simp only [hodd, ↓reduceIte, mul_zero, tendsto_const_nhds]
  have hint_term (s : ℤ) (hs : s ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ)) :
      Tendsto (fun q : ℕ ↦ qphase q * ((Real.sqrt (K q) : ℂ) * su2Js n s (K q))) atTop
        (𝓝 (Complex.exp
            (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
          ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
            ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)))) := by
    rw [Finset.mem_Icc] at hs
    have hs1 : 1 ≤ s := hs.1
    have hslt : 2 * s - 1 < n := by omega
    have hraw := (tendsto_su2Js_interior hs1 hslt).comp hK_atTop
    have hmul := (tendsto_const_nhds (x := Complex.exp
      (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
        (2 * (n : ℂ))))).mul hraw
    refine hmul.congr fun q ↦ ?_
    dsimp only [Function.comp_def, K]
    have hs_even : ∃ t : ℤ, s * (s - 1) = 2 * t := by
      rcases Int.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
    rcases hs_even with ⟨t, ht⟩
    have h8 : (2 * s - 1) ^ 2 = 1 + 8 * t := by linear_combination 4 * ht
    have h8C : (2 * (s : ℂ) - 1) ^ 2 = 1 + 8 * (t : ℂ) := by exact_mod_cast h8
    have hexp_eq : Complex.exp
        (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
        Complex.exp (-Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
          (((-Real.pi * (2 * (s : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ))) = qphase q := by
      rw [← Complex.exp_add]
      have hmid :
          -Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ)) +
            -Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
              (((-Real.pi * (2 * (s : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)) =
          Complex.I * Real.pi * (q : ℂ) * (2 * (s : ℂ) - 1) ^ 2 / 2 := by
        push_cast; field_simp [hnC]; ring
      have harg : Complex.I * Real.pi * (q : ℂ) * (2 * (s : ℂ) - 1) ^ 2 / 2 =
          Complex.I * Real.pi * (q : ℂ) / 2 +
            (((2 * (q : ℤ) * t : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [h8C]; push_cast; ring
      rw [hmid, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    calc Complex.exp
            (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
          ((Real.sqrt ((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
              (((-Real.pi * (2 * (s : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ))) *
            su2Js n s ((q * n + r + 2 : ℕ) : ℝ))
        = (Complex.exp
              (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
            Complex.exp (-Complex.I * (((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
              (((-Real.pi * (2 * (s : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)))) *
          ((Real.sqrt ((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            su2Js n s ((q * n + r + 2 : ℕ) : ℝ)) := by ring
      _ = qphase q * ((Real.sqrt ((q * n + r + 2 : ℕ) : ℝ) : ℂ) *
            su2Js n s ((q * n + r + 2 : ℕ) : ℝ)) := by rw [hexp_eq]
  have hint_sum := tendsto_finsetSum (Finset.Icc (1 : ℤ) (n / 2 : ℕ)) hint_term
  have htsum_lim : Tendsto (fun q : ℕ ↦ qphase q * ((Real.sqrt (K q) : ℂ) *
      ∑' s : ℤ, su2Js n s (K q))) atTop
      (𝓝 ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
        ∑ s ∈ Finset.Icc 1 (n / 2),
          Complex.exp
              (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
            ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ))) := by
    have hadd := (hint_sum.add htop_lim).add htail
    rw [add_zero, add_zero, sum_Icc_int_eq_nat] at hadd
    have hcongr_lim :
        (Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
          ∑ s ∈ Finset.Icc 1 (n / 2),
            Complex.exp (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
                (2 * (n : ℂ))) *
              ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ Finset.Icc 1 (n / 2),
          Complex.exp (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((s : ℤ) : ℂ)) ^ 2 /
              (2 * (n : ℂ))) *
            ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
              ((Real.sin ((Real.pi - 2 * Real.pi * ((s : ℤ) : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    rw [← hcongr_lim] at hadd
    refine hadd.congr fun q ↦ ?_
    have hsplit := sum_Icc_su2Js_split n (by omega) (fun s ↦ su2Js n s (K q))
    have hite : qphase q * (if Odd n then (Real.sqrt (K q) : ℂ) *
          su2Js n (((n + 1) / 2 : ℕ) : ℤ) (K q) else 0) =
        qphase q * ((Real.sqrt (K q) : ℂ) *
          (if Odd n then su2Js n (((n + 1) / 2 : ℕ) : ℤ) (K q) else 0)) := by
      split_ifs <;> simp
    rw [hite]
    calc ∑ s ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ),
            qphase q * ((Real.sqrt (K q) : ℂ) * su2Js n s (K q)) +
          qphase q * ((Real.sqrt (K q) : ℂ) *
            (if Odd n then su2Js n (((n + 1) / 2 : ℕ) : ℤ) (K q) else 0)) +
          qphase q * (Real.sqrt (K q) : ℂ) *
            ((∑' s : ℤ, su2Js n s (K q)) -
              ∑ s ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ), su2Js n s (K q))
        = qphase q * ((Real.sqrt (K q) : ℂ) *
              ((∑ s ∈ Finset.Icc (1 : ℤ) (n / 2 : ℕ), su2Js n s (K q)) +
                if Odd n then su2Js n (((n + 1) / 2 : ℕ) : ℤ) (K q) else 0)) +
            qphase q * ((Real.sqrt (K q) : ℂ) *
              ((∑' s : ℤ, su2Js n s (K q)) -
                ∑ s ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ), su2Js n s (K q))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = qphase q * ((Real.sqrt (K q) : ℂ) * ∑' s : ℤ, su2Js n s (K q)) := by
          rw [← hsplit]; ring
  have hnorm_lim := (((continuous_norm.tendsto _).comp
    ((tendsto_const_nhds (x := -(2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4)))).mul
      htsum_lim)).pow 2).congr fun _ ↦ rfl
  have hlim_eq :
      ‖-(2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4)) *
        ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
          ∑ s ∈ Finset.Icc 1 (n / 2),
            Complex.exp (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
                (2 * (n : ℂ))) *
              ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ))‖ ^ 2 =
      su2LargeKD (r : ℤ) n := by
    have hexp1 : ‖Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4)‖ = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * (n : ℂ) / 4 =
          (((-Real.pi * (n : ℝ) / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 : ‖Complex.exp (Complex.I * Real.pi / 4)‖ = 1 := by
      rw [show Complex.I * (Real.pi : ℂ) / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, h2, hexp1, mul_one, hexp2, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), su2LargeKD_def]
    ring
  rw [hlim_eq] at hnorm_lim
  have hK_lim : Tendsto (fun q : ℕ ↦ K q * su2Mk (q * n + r) n) atTop
      (𝓝 (su2LargeKD (r : ℤ) n)) := by
    refine hnorm_lim.congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    have hL : qphase q * ((Real.sqrt (K q) : ℂ) * su2Lk (q * n + r) n) =
        -(2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4)) *
          (qphase q * ((Real.sqrt (K q) : ℂ) * ∑' s : ℤ, su2Js n s (K q))) := by
      rw [su2Lk_eq_tsum_su2Js (q * n + r) n]; dsimp only [K]; ring
    rw [su2Mk_eq_norm_sq, norm_mul_sq_from_sqrt (K q) (by dsimp [K]; positivity),
      ← one_mul ‖(Real.sqrt (K q) : ℂ) * su2Lk (q * n + r) n‖, ← hqphase_norm q, ← norm_mul, hL]
  have hscale := tendsto_natCast_div_add_two.comp (tendsto_mul_add_atTop n r (by omega))
  have hprod := hscale.mul hK_lim
  rw [one_mul] at hprod
  refine hprod.congr fun q ↦ ?_
  dsimp only [Function.comp_def, K]
  have hne : ((q * n + r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Eq. (2.29), $n \ge 3$, $M_0$ branch (filtered along `atTop ⊓ 𝓟 {k | k % n = r}`). -/
theorem tendsto_mul_su2M0_mod {n : ℕ} (hn : 3 ≤ n) {r : ℕ} (hr : r < n) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * su2M0 k n) (atTop ⊓ 𝓟 {k : ℕ | k % n = r})
      (𝓝 (su2LargeKC (r : ℤ) n)) :=
  tendsto_inf_principal_mod (by omega) hr (tendsto_mul_su2M0 hn r)

/-- Eq. (2.29), $n \ge 3$, $M_k$ branch (filtered along `atTop ⊓ 𝓟 {k | k % n = r}`). -/
theorem tendsto_mul_su2Mk_mod {n : ℕ} (hn : 3 ≤ n) {r : ℕ} (hr : r < n) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * su2Mk k n) (atTop ⊓ 𝓟 {k : ℕ | k % n = r})
      (𝓝 (su2LargeKD (r : ℤ) n)) :=
  tendsto_inf_principal_mod (by omega) hr (tendsto_mul_su2Mk hn r)

/-- Exact leading coefficients for all $n \ge 2$ and $r \in \mathbb{N}$:
$(k M_0, k M_k) \to (C(r, n), D(r, n))$ along $k = q n + r$. -/
theorem tendsto_mul_su2M0_su2Mk {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q * n + r : ℕ) : ℝ) * su2M0 (q * n + r) n) atTop
        (𝓝 (su2LargeKC (r : ℤ) n)) ∧
      Tendsto (fun q : ℕ ↦ ((q * n + r : ℕ) : ℝ) * su2Mk (q * n + r) n) atTop
        (𝓝 (su2LargeKD (r : ℤ) n)) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hC0 : su2LargeKC (r : ℤ) 2 = 0 := by rw [su2LargeKC_def]; simp
    have hD4 : su2LargeKD (r : ℤ) 2 = 4 := by
      rw [su2LargeKD_def]
      have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) / 2),
          Complex.exp
              (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
                (2 * ((2 : ℕ) : ℂ))) *
            ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
          Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [show (2 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
        have hsin : Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)) ^ 2 =
            1 := by
          rw [show (Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = -(Real.pi / 2) by
              norm_num; ring, Real.sin_neg, Real.sin_pi_div_two]; norm_num
        rw [hsin, Complex.ofReal_one, mul_one]; congr 1; push_cast; ring
      have hnorm : ‖Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      rw [hsum, hnorm]; norm_num
    rw [hC0, hD4]
    exact ⟨tendsto_mul_su2M0_n2.comp (tendsto_mul_add_atTop 2 r (by omega)),
      tendsto_mul_su2Mk_n2.comp (tendsto_mul_add_atTop 2 r (by omega))⟩
  · have hn3 : 3 ≤ n := by omega
    exact ⟨tendsto_mul_su2M0 hn3 r, tendsto_mul_su2Mk hn3 r⟩

/-- Combined **Eq. (2.29)** (`M0Mkasymp`): complete large-$k$ asymptotics of $M_0$ and $M_k$ across
all $n \ge 1$ and $r < n$. -/
theorem su2M0_su2Mk_asymp {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < n) :
    (n = 1 →
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * su2M0 k 1) atTop (𝓝 (2 * Real.pi ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * su2Mk k 1) atTop (𝓝 (2 * Real.pi ^ 2))) ∧
    (n = 2 →
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * su2M0 k 2)
          (atTop ⊓ 𝓟 {k : ℕ | k % 2 = r}) (𝓝 (Real.pi ^ 2 * ((-1 : ℝ) ^ r + 1) ^ 2 / 4)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * su2Mk k 2) atTop (𝓝 4)) ∧
    (3 ≤ n →
      Tendsto (fun k : ℕ ↦ (k : ℝ) * su2M0 k n)
          (atTop ⊓ 𝓟 {k : ℕ | k % n = r}) (𝓝 (su2LargeKC (r : ℤ) n)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * su2Mk k n)
          (atTop ⊓ 𝓟 {k : ℕ | k % n = r}) (𝓝 (su2LargeKD (r : ℤ) n))) :=
  ⟨fun h1 ↦ by subst h1; exact ⟨tendsto_cube_mul_su2M0_n1, tendsto_cube_mul_su2Mk_n1⟩,
   fun h2 ↦ by subst h2; exact ⟨tendsto_cube_mul_su2M0_n2_mod hr, tendsto_mul_su2Mk_n2⟩,
   fun h3 ↦ ⟨tendsto_mul_su2M0_mod h3 hr, tendsto_mul_su2Mk_mod h3 hr⟩⟩

/-! ### 4. Eqs. (2.31)–(2.34) and Result-4: Semiclassical Large-Party Entropy -/

private lemma su2LargeKC_add_su2LargeKD_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (r : ℤ) :
    0 < su2LargeKC r n + su2LargeKD r n := by
  by_cases hn2 : n = 2
  · subst hn2
    have hD : 0 ≤ su2LargeKC r 2 := su2LargeKC_nonneg r 2
    have hD4 : su2LargeKD r 2 = 4 := by
      rw [su2LargeKD_def]
      have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) / 2),
          Complex.exp
              (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
                (2 * ((2 : ℕ) : ℂ))) *
            ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
          Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [show (2 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
        have hsin : Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)) ^ 2 =
            1 := by
          rw [show (Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = -(Real.pi / 2) by
              norm_num; ring, Real.sin_neg, Real.sin_pi_div_two]; norm_num
        rw [hsin, Complex.ofReal_one, mul_one]; congr 1; push_cast; ring
      have hnorm : ‖Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      rw [hsum, hnorm]; norm_num
    linarith
  · exact su2LargeKC_add_su2LargeKD_pos r (by omega)

private lemma su2_largePartyEntropy_eq_negMulLog (k n : ℕ) (hk : 1 ≤ k) :
    largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) =
      Real.negMulLog (lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) 0) +
      Real.negMulLog
        (lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n) (Fin.last k)) := by
  have hne : (0 : sl2Alcove k) ≠ Fin.last k := fun h ↦ by
    have hval := congrArg Fin.val h; simp [Fin.last] at hval; omega
  rw [largePartyEntropy_eq_sum_abelian, abelianAnyons_sl2, Finset.sum_pair hne]
  simp only [Real.negMulLog_def]; ring

private lemma tendsto_su2_lpEigenvalue_and_entropy_of_scaled {seq : ℕ → ℕ} {n : ℕ} {c d : ℝ}
    (hseq : Tendsto seq atTop atTop) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d)
    (hM0 : Tendsto (fun q : ℕ ↦ (seq q : ℝ) * su2M0 (seq q) n) atTop (𝓝 c))
    (hMk : Tendsto (fun q : ℕ ↦ (seq q : ℝ) * su2Mk (seq q) n) atTop (𝓝 d)) :
    Tendsto (fun q : ℕ ↦
        lpEigenvalue (sl2ModularFusionRing (seq q)) 1 (fun a ↦ su2TEntry (seq q) a ^ n) 0)
        atTop (𝓝 (c / (c + d))) ∧
      Tendsto (fun q : ℕ ↦
        lpEigenvalue (sl2ModularFusionRing (seq q)) 1 (fun a ↦ su2TEntry (seq q) a ^ n)
          (Fin.last (seq q)))
        atTop (𝓝 (d / (c + d))) ∧
      Tendsto (fun q : ℕ ↦
        largePartyEntropy (sl2ModularFusionRing (seq q)) 1 (fun a ↦ su2TEntry (seq q) a ^ n))
        atTop (𝓝 (su2AsympEntropy c d)) := by
  have hsum : Tendsto (fun q : ℕ ↦
      (seq q : ℝ) * su2M0 (seq q) n + (seq q : ℝ) * su2Mk (seq q) n) atTop (𝓝 (c + d)) :=
    hM0.add hMk
  have heig0 : Tendsto (fun q : ℕ ↦
      lpEigenvalue (sl2ModularFusionRing (seq q)) 1 (fun a ↦ su2TEntry (seq q) a ^ n) 0)
      atTop (𝓝 (c / (c + d))) := by
    refine (hM0.div hsum hcd.ne').congr' ?_
    filter_upwards [hseq.eventually (eventually_ge_atTop 1)] with q hq
    have hk : 1 ≤ seq q := hq
    have h0_mem : (0 : sl2Alcove (seq q)) ∈ abelianAnyons (sl2ModularFusionRing (seq q)) := by
      rw [abelianAnyons_sl2]; simp
    rw [lpEigenvalue_of_mem_abelian _ _ _ h0_mem, abelianTotalWeight_sl2 (seq q) n hk,
      ← su2M0_def]
    dsimp only [Pi.div_apply]
    have hpos : (seq q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
  have heigk : Tendsto (fun q : ℕ ↦
      lpEigenvalue (sl2ModularFusionRing (seq q)) 1 (fun a ↦ su2TEntry (seq q) a ^ n)
        (Fin.last (seq q)))
      atTop (𝓝 (d / (c + d))) := by
    refine (hMk.div hsum hcd.ne').congr' ?_
    filter_upwards [hseq.eventually (eventually_ge_atTop 1)] with q hq
    have hk : 1 ≤ seq q := hq
    have hk_mem : (Fin.last (seq q) : sl2Alcove (seq q)) ∈
        abelianAnyons (sl2ModularFusionRing (seq q)) := by
      rw [abelianAnyons_sl2]; simp
    rw [lpEigenvalue_of_mem_abelian _ _ _ hk_mem, abelianTotalWeight_sl2 (seq q) n hk,
      ← su2Mk_def]
    dsimp only [Pi.div_apply]
    have hpos : (seq q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
  have hent : Tendsto (fun q : ℕ ↦
      largePartyEntropy (sl2ModularFusionRing (seq q)) 1 (fun a ↦ su2TEntry (seq q) a ^ n))
      atTop (𝓝 (su2AsympEntropy c d)) := by
    have hneg : Tendsto (fun q : ℕ ↦
        Real.negMulLog (lpEigenvalue (sl2ModularFusionRing (seq q)) 1
          (fun a ↦ su2TEntry (seq q) a ^ n) 0) +
        Real.negMulLog (lpEigenvalue (sl2ModularFusionRing (seq q)) 1
          (fun a ↦ su2TEntry (seq q) a ^ n) (Fin.last (seq q))))
        atTop (𝓝 (Real.negMulLog (c / (c + d)) + Real.negMulLog (d / (c + d)))) :=
      ((Real.continuous_negMulLog.tendsto _).comp heig0).add
        ((Real.continuous_negMulLog.tendsto _).comp heigk)
    have hlim_eq : Real.negMulLog (c / (c + d)) + Real.negMulLog (d / (c + d)) =
        su2AsympEntropy c d := by
      rw [su2AsympEntropy_eq_neg_mul_log hc hd hcd]
      simp only [Real.negMulLog_def]; ring
    rw [hlim_eq] at hneg
    refine hneg.congr' ?_
    filter_upwards [hseq.eventually (eventually_ge_atTop 1)] with q hq
    exact (su2_largePartyEntropy_eq_negMulLog (seq q) n hq).symm
  exact ⟨heig0, heigk, hent⟩

/-- Large-$k$ eigenvalues $\lambda_0^{\infty,\mathrm{LP}}, \lambda_k^{\infty,\mathrm{LP}}$ and
entropy `su2AsympEntropy` along $k = q n + r$ for every $n \ge 2$ and $r \in \mathbb{N}$
(Eqs. (2.31)–(2.34)). -/
theorem tendsto_lpEigenvalue_and_entropy_su2 {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    Tendsto (fun q : ℕ ↦ lpEigenvalue (sl2ModularFusionRing (q * n + r)) 1
        (fun a ↦ su2TEntry (q * n + r) a ^ n) 0)
        atTop (𝓝 (su2LargeKC (r : ℤ) n / (su2LargeKC (r : ℤ) n + su2LargeKD (r : ℤ) n))) ∧
      Tendsto (fun q : ℕ ↦ lpEigenvalue (sl2ModularFusionRing (q * n + r)) 1
        (fun a ↦ su2TEntry (q * n + r) a ^ n) (Fin.last (q * n + r)))
        atTop (𝓝 (su2LargeKD (r : ℤ) n / (su2LargeKC (r : ℤ) n + su2LargeKD (r : ℤ) n))) ∧
      Tendsto (fun q : ℕ ↦ largePartyEntropy (sl2ModularFusionRing (q * n + r)) 1
        (fun a ↦ su2TEntry (q * n + r) a ^ n))
        atTop (𝓝 (su2AsympEntropy (su2LargeKC (r : ℤ) n) (su2LargeKD (r : ℤ) n))) :=
  let ⟨hM0, hMk⟩ := tendsto_mul_su2M0_su2Mk hn r
  tendsto_su2_lpEigenvalue_and_entropy_of_scaled (tendsto_mul_add_atTop n r (by omega))
    (su2LargeKC_nonneg (r : ℤ) n) (su2LargeKD_nonneg (r : ℤ) n)
    (su2LargeKC_add_su2LargeKD_pos_of_two_le hn (r : ℤ)) hM0 hMk

/-- Result-4 eigenvalue limits along the residue-class filter `atTop ⊓ 𝓟 {k | k % n = r}` for
$n \ge 2$ and $r < n$. -/
theorem tendsto_lpEigenvalue_su2_mod {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : r < n) :
    Tendsto (fun k : ℕ ↦ lpEigenvalue (sl2ModularFusionRing k) 1
        (fun a ↦ su2TEntry k a ^ n) 0)
        (atTop ⊓ 𝓟 {k : ℕ | k % n = r})
        (𝓝 (su2LargeKC (r : ℤ) n / (su2LargeKC (r : ℤ) n + su2LargeKD (r : ℤ) n))) ∧
      Tendsto (fun k : ℕ ↦ lpEigenvalue (sl2ModularFusionRing k) 1
        (fun a ↦ su2TEntry k a ^ n) (Fin.last k))
        (atTop ⊓ 𝓟 {k : ℕ | k % n = r})
        (𝓝 (su2LargeKD (r : ℤ) n / (su2LargeKC (r : ℤ) n + su2LargeKD (r : ℤ) n))) :=
  ⟨tendsto_inf_principal_mod (by omega) hr (tendsto_lpEigenvalue_and_entropy_su2 hn r).1,
   tendsto_inf_principal_mod (by omega) hr (tendsto_lpEigenvalue_and_entropy_su2 hn r).2.1⟩

/-- **Result-4 (Eq. (2.34), $n \ge 2$)** along `atTop ⊓ 𝓟 {k | k % n = r}`:
$\mathrm{EE}_{\mathrm{LP}} \to \ln(C + D) - (C \ln C + D \ln D) / (C + D)$. -/
theorem tendsto_largePartyEntropy_su2_mod {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : r < n) :
    Tendsto (fun k : ℕ ↦
        largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n))
      (atTop ⊓ 𝓟 {k : ℕ | k % n = r})
      (𝓝 (su2AsympEntropy (su2LargeKC (r : ℤ) n) (su2LargeKD (r : ℤ) n))) :=
  tendsto_inf_principal_mod (by omega) hr (tendsto_lpEigenvalue_and_entropy_su2 hn r).2.2

/-- **Result-4 ($n = 1$ case)**: $\lambda_0^{\mathrm{LP}}, \lambda_k^{\mathrm{LP}} \to 1/2$ and
$\mathrm{EE}_{\mathrm{LP}} \to \mathrm{su2AsympEntropy}(2\pi^2, 2\pi^2) = \ln 2$. -/
theorem tendsto_largePartyEntropy_su2_n1 :
    Tendsto (fun k : ℕ ↦ lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ 1) 0)
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k : ℕ ↦
          lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ 1) (Fin.last k))
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k : ℕ ↦
          largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ 1))
        atTop (𝓝 (su2AsympEntropy (2 * Real.pi ^ 2) (2 * Real.pi ^ 2))) := by
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [su2AsympEntropy_self hpi]
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    exact (lpEigenvalue_su2_of_odd k hk (by decide : Odd 1)).1.symm
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    exact (lpEigenvalue_su2_of_odd k hk (by decide : Odd 1)).2.symm
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    exact (largePartyEntropy_su2_of_odd k hk (by decide : Odd 1)).symm

/-- **Result-4 ($n = 2$ unconditional limit)**: $\lambda_0^{\mathrm{LP}} \to 0$,
$\lambda_k^{\mathrm{LP}} \to 1$, and $\mathrm{EE}_{\mathrm{LP}} \to 0$ as $k \to \infty$. -/
theorem tendsto_largePartyEntropy_su2_n2 :
    Tendsto (fun k : ℕ ↦ lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ 2) 0)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
          lpEigenvalue (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ 2) (Fin.last k))
        atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ ↦
          largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ 2))
        atTop (𝓝 0) := by
  have h := tendsto_su2_lpEigenvalue_and_entropy_of_scaled (seq := id) tendsto_id
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 0 + 4)
    tendsto_mul_su2M0_n2 tendsto_mul_su2Mk_n2
  rw [zero_div, show (4 : ℝ) / (0 + 4) = 1 by norm_num, su2AsympEntropy_zero_left (by norm_num)]
    at h
  exact h

/-- **Result-4 (Full Statement across all $n \ge 1$, $0 \le r < n$)**: exact semiclassical limit of
the large-party entanglement entropy $\mathrm{EE}_{\mathrm{LP}}$ (and reduced-density-matrix double
limit $\lim_{k \to \infty} \lim_{d \to \infty} S(\rho_A)$) along $k \equiv r \pmod n$. -/
theorem result4_su2_largeK {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < n)
    (Λ : (d : ℕ) → Finset (Fin d))
    (hΛ : ∀ d ≥ 2, (Λ d).Nonempty ∧ (Finset.univ \ Λ d).Nonempty) :
    let C : ℝ := if n = 1 then 2 * Real.pi ^ 2 else su2LargeKC (r : ℤ) n
    let D : ℝ := if n = 1 then 2 * Real.pi ^ 2 else su2LargeKD (r : ℤ) n
    (∀ k ≥ 1,
      Tendsto (fun d : ℕ ↦ if hd : 2 ≤ d then
          (reducedDensityMatrixE (sl2ModularFusionRing k) 1
            (fun a ↦ su2TEntry k a ^ n) d (by omega) (Λ d)).vonNeumannEntropy else 0)
        atTop (𝓝 (largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n)))) ∧
    Tendsto (fun k : ℕ ↦
        largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n))
      (atTop ⊓ 𝓟 {k : ℕ | k % n = r}) (𝓝 (su2AsympEntropy C D)) := by
  intro C D
  refine ⟨fun k hk ↦ tendsto_vonNeumannEntropy_reducedDensityMatrixE (sl2ModularFusionRing k) 1
    (fun a ↦ su2TEntry k a ^ n) (abelianTotalWeight_sl2_pos k n hk) Λ hΛ, ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [C, D, ↓reduceIte]
    exact tendsto_largePartyEntropy_su2_n1.2.2.mono_left inf_le_left
  · have hn2 : 2 ≤ n := by omega
    simp only [C, D, hn1, ↓reduceIte]
    exact tendsto_largePartyEntropy_su2_mod hn2 hr

/-- Consistency corollary (`Arxiv.tex:380`, odd $n$): $\mathrm{EE}_{\mathrm{LP}} \to \ln 2$
unconditionally as $k \to \infty$ (and `su2AsympEntropy (su2LargeKC r n) (su2LargeKD r n) = ln 2`
for $n \ge 3$). -/
theorem tendsto_largePartyEntropy_su2_of_odd {n : ℕ} (hn : Odd n) :
    Tendsto (fun k : ℕ ↦
        largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n))
      atTop (𝓝 (Real.log 2)) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  exact (largePartyEntropy_su2_of_odd k hk hn).symm

/-- For odd $n \ge 3$ and any $r \in \mathbb{Z}$, `su2AsympEntropy (su2LargeKC r n) (su2LargeKD r n)
= Real.log 2` (`Arxiv.tex:380`). -/
theorem su2AsympEntropy_eq_log_two_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) (r : ℤ) :
    su2AsympEntropy (su2LargeKC r n) (su2LargeKD r n) = Real.log 2 := by
  have heq := su2LargeKC_eq_su2LargeKD_of_odd r hn
  have htot := su2LargeKC_add_su2LargeKD_pos r hn3
  rw [← heq] at htot ⊢
  exact su2AsympEntropy_self (by linarith)

/-- Consistency corollary (`Arxiv.tex:380`, even $n$ and odd $r$): for $2 \le n$ even and odd
$r < n$, `su2AsympEntropy (su2LargeKC r n) (su2LargeKD r n) = 0`, and $\mathrm{EE}_{\mathrm{LP}}
\to 0$ along `atTop ⊓ 𝓟 {k | k % n = r}`. -/
theorem tendsto_largePartyEntropy_su2_of_even_of_odd_mod {n r : ℕ} (hn1 : 1 ≤ n) (hn : Even n)
    (hr : r < n) (hrodd : Odd r) :
    su2AsympEntropy (su2LargeKC (r : ℤ) n) (su2LargeKD (r : ℤ) n) = 0 ∧
      Tendsto (fun k : ℕ ↦
          largePartyEntropy (sl2ModularFusionRing k) 1 (fun a ↦ su2TEntry k a ^ n))
        (atTop ⊓ 𝓟 {k : ℕ | k % n = r}) (𝓝 0) := by
  rcases hn with ⟨u, rfl⟩
  have hu : 1 ≤ u := by omega
  have hn2 : 2 ≤ u + u := by omega
  have h2u : u + u = 2 * u := by ring
  have hasymp : su2AsympEntropy (su2LargeKC (r : ℤ) (u + u)) (su2LargeKD (r : ℤ) (u + u)) = 0 := by
    by_cases hu1 : u = 1
    · subst hu1
      have hC : su2LargeKC (r : ℤ) 2 = 0 := by rw [su2LargeKC_def]; simp
      have hpos := su2LargeKC_add_su2LargeKD_pos_of_two_le (by omega : 2 ≤ 2) (r : ℤ)
      rw [hC] at hpos ⊢
      exact su2AsympEntropy_zero_left (by linarith)
    · have hu2 : 2 ≤ u := by omega
      have htot := su2LargeKC_add_su2LargeKD_pos (r : ℤ) (by omega : 3 ≤ u + u)
      have hoddZ : Odd (r : ℤ) := Int.odd_iff.mpr (by exact_mod_cast Nat.odd_iff.mp hrodd)
      have hpair := su2LargeKC_or_su2LargeKD_eq_zero_of_even_of_odd hoddZ u
      rw [← h2u] at hpair
      rcases Nat.even_or_odd u with hev_u | hodd_u
      · have hD0 := hpair.2 hev_u
        rw [hD0] at htot ⊢
        exact su2AsympEntropy_zero_right (by linarith)
      · have hC0 := hpair.1 hodd_u
        rw [hC0] at htot ⊢
        exact su2AsympEntropy_zero_left (by linarith)
  refine ⟨hasymp, ?_⟩
  have hlim := tendsto_largePartyEntropy_su2_mod hn2 hr
  rwa [hasymp] at hlim

end Papers.arxiv_2601_00406

end
