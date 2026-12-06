module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs $ACC^0$", arXiv:2607.12346 (v1),
   https://arxiv.org/abs/2607.12346. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12346.SymmetricBounds
public import Papers.arxiv_2607_12346.MajorityInference
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Symmetric Error-Degree Trade-off (`arXiv:2607.12346`, §5.1)

This module formalizes Subsection 5.1 (`sym_lb.tex:157–244`) on the error-degree trade-off for
symmetric torus polynomial approximations of `MAJORITY_n`, exact-weight functions `Δ_w`, and
(conditionally on `MinL1SymNullspaceConjecture`) `AND_n`, together with the non-degenerate
joint-hypothesis witness `headline_nonvacuity_witness`:

* Lemma 5.9 (`corr:lattice`, `sym_lb.tex:170`, Minkowski): `minkowski_colLattice_l1` and
  counterexample `minkowski_literal_exponent_counterexample` (documented in `README.md`
  `## Formalization Notes`).
* Minimal-`ℓ¹` odd-coordinate symmetric nullspace vector (`sym_lb.tex:194–203`):
  `exists_odd_coord_short_symNullVec`.
* Lemma 5.10 (`lem:symtradeoff`, `sym_lb.tex:183`): `exists_weight_symTdeg_exactWeight_tradeoff`.
* Lemma 5.11 (`lem:majdeltareduction`, `sym_lb.tex:219`, Bhrushundi–Hosseini–Lovett–Rao Lemma 22):
  `symTdeg_exactWeight_le_of_majority`.
* Theorem 5.8 (`thm:symtradeoff`, `sym_lb.tex:161`): `symTdeg_majorityFn_tradeoff`, the special
  case `symTdeg_majorityFn_inv_sq_omega_sqrt` (`r = 0, ε = 1 / n²`, `intro.tex:185`), and the
  conditional `AND_n` trade-off `symTdeg_andFn_tradeoff_of_conjecture` (`sym_lb.tex:237–243`).
* Non-degenerate intended-domain witness: `headline_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2607_12346

open Finset Cslib Cslib.BitString PaperLib PaperLib.TorusPolynomial
open scoped _root_.Matrix

/-! ### Minkowski's theorem (`corr:lattice`) and minimal-`ℓ¹` odd-coordinate nullspace vector -/

/-- **Lemma 5.9 (Minkowski's Theorem, sharp repair)** (`corr:lattice`, `sym_lb.tex:170`): for any
full-column-rank `n × m` integer matrix `B` with `1 ≤ m` (in particular for `1 ≤ m < n`), the
lattice `L(B) = B ℤᵐ` contains a nonzero vector `v = B *ᵥ z` with
`‖v‖₁ ≤ √(m n) · det(Bᵀ B)^{1 / (2 m)}`. (See `README.md` `## Formalization Notes` and
`minkowski_literal_exponent_counterexample`.) -/
public theorem minkowski_colLattice_l1 {n m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin n) (Fin m) ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ z : Fin m → ℤ, B *ᵥ z ≠ 0 ∧
      l1Norm (fun i ↦ ((B *ᵥ z) i : ℝ)) ≤
        √((m : ℝ) * (n : ℝ)) * ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (m : ℝ))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨z, hz, hl1⟩ := PaperLib.Matrix.exists_ne_zero_mulVec_l1_le hB
  have hBz : B *ᵥ z ≠ 0 := by
    intro h0; apply hz; ext j
    have hq : (B.map ((↑) : ℤ → ℚ)) *ᵥ (fun k ↦ (z k : ℚ)) = 0 := by
      ext i
      have hi : ((B *ᵥ z) i : ℚ) = 0 := by simp [h0]
      simpa [Matrix.mulVec, dotProduct] using hi
    have := Fintype.linearIndependent_iff.mp hB (fun k ↦ (z k : ℚ)) (by
      ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hq i) j
    exact_mod_cast this
  refine ⟨z, hBz, ?_⟩
  rw [l1Norm_eq_sum_of_support_subset _ (s := univ) (fun _ h ↦ absurd (mem_univ _) h)]
  simpa [Fintype.card_fin] using hl1

/-- **Counterexample to the literal `1 / (2 n)` exponent in Lemma 5.9**
(`corr:lattice`, `sym_lb.tex:174`; see `README.md` `## Formalization Notes`): the `2 × 1` full-rank
primitive integer matrix `B = [5, 1]ᵀ` has `n = 2 > m = 1`, `Bᵀ.minorGcd = 1`, and
`det(Bᵀ B) = 26`, yet every nonzero `v ∈ B ℤ` satisfies
`‖v‖₁ ≥ 6 > √2 · 26^{1/4} = √(m n) · det(Bᵀ B)^{1 / (2 n)}`. -/
public theorem minkowski_literal_exponent_counterexample :
    ∃ B : Matrix (Fin 2) (Fin 1) ℤ,
      LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col ∧
      Bᵀ.minorGcd = 1 ∧
      ∀ z : Fin 1 → ℤ, B *ᵥ z ≠ 0 →
        ¬(l1Norm (fun i ↦ ((B *ᵥ z) i : ℝ)) ≤
            √((1 : ℝ) * (2 : ℝ)) * ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (2 : ℝ)))) := by
  let B : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun i _ ↦ if i = 0 then 5 else 1
  have hli : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j; fin_cases j
    have h1 := congrFun hc 1
    simpa [B] using h1
  have hgcd : Bᵀ.minorGcd = 1 := by
    refine Int.eq_one_of_dvd_one (_root_.Matrix.minorGcd_nonneg _) ?_
    convert _root_.Matrix.minorGcd_dvd Bᵀ ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩ using 1
    rw [Matrix.det_unique]; rfl
  have hdet : (Bᵀ * B).det = 26 := by
    decide
  refine ⟨B, hli, hgcd, fun z hBz hle ↦ ?_⟩
  have hz0 : z 0 ≠ 0 := fun h ↦ hBz (by ext i; simp [Matrix.mulVec, dotProduct, h])
  have hl1_ge : (6 : ℝ) ≤ l1Norm (fun i ↦ ((B *ᵥ z) i : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have hv0 : (B *ᵥ z) 0 = 5 * z 0 := by simp [B, Matrix.mulVec, dotProduct]
    have hv1 : (B *ᵥ z) 1 = z 0 := by simp [B, Matrix.mulVec, dotProduct]
    rw [l1Norm_eq_sum_of_support_subset _ (s := univ) (fun _ h ↦ absurd (mem_univ _) h),
      Fin.sum_univ_two, hv0, hv1]
    push_cast
    rw [abs_mul, show |(5 : ℝ)| = 5 by norm_num]
    linarith
  rw [hdet, Int.cast_ofNat, one_mul] at hle
  have h6 : (6 : ℝ) ≤ √2 * (26 : ℝ) ^ (1 / (2 * (2 : ℝ))) := hl1_ge.trans hle
  have hpow4 : (6 : ℝ) ^ 4 ≤ (√2 * (26 : ℝ) ^ (1 / (4 : ℝ))) ^ 4 := by
    refine pow_le_pow_left₀ (by norm_num) ?_ 4
    convert h6 using 3; norm_num
  have hrhs : (√2 * (26 : ℝ) ^ (1 / (4 : ℝ))) ^ 4 = 104 := by
    rw [mul_pow, show (√2) ^ 4 = ((√2) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast ((26 : ℝ) ^ (1 / (4 : ℝ))) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrhs] at hpow4
  norm_num at hpow4

/-- Minimal-`ℓ¹` nonzero integer vector in `ker M̂(n, d)` has at least one odd coordinate and
satisfies the Minkowski + Lemma 5.6 `ℓ¹` bound (`sym_lb.tex:194–203`). -/
public theorem exists_odd_coord_short_symNullVec {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : 2 * d ≤ n) :
    ∃ (ψ : Fin (n + 1) → ℤ) (w : Fin (n + 1)),
      symMatM n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
      Odd (ψ w) ∧
      l1Norm (fun i ↦ (ψ i : ℝ)) ≤
        ((n : ℝ) + 1) * (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) := by
  have hd_lt : d < n := by omega
  have hm1 : 1 ≤ n - d := by omega
  obtain ⟨z₀, hBz₀, hl1_0⟩ :=
    minkowski_colLattice_l1 hm1 (linearIndependent_col_symMatBInt ℚ hd_lt)
  let φ₀ : Fin (n + 1) → ℤ := symMatBInt n d *ᵥ z₀
  have hφ₀_ker : symMatM n d *ᵥ (fun i ↦ (φ₀ i : ℝ)) = 0 :=
    (mem_int_ker_symMatM_iff hd_lt φ₀).mpr ⟨z₀, rfl⟩
  let intL1 : (Fin (n + 1) → ℤ) → ℕ := fun φ ↦ ∑ i, (φ i).natAbs
  have hintL1_eq : ∀ φ : Fin (n + 1) → ℤ, (intL1 φ : ℝ) = l1Norm (fun i ↦ (φ i : ℝ)) :=
    fun φ ↦ natCast_sum_natAbs_eq_l1Norm φ
  let P_norm : ℕ → Prop := fun k ↦
    ∃ φ : Fin (n + 1) → ℤ, φ ≠ 0 ∧ symMatM n d *ᵥ (fun i ↦ (φ i : ℝ)) = 0 ∧ intL1 φ = k
  classical
  have hP_ex : ∃ k, P_norm k := ⟨intL1 φ₀, φ₀, hBz₀, hφ₀_ker, rfl⟩
  let k_min : ℕ := Nat.find hP_ex
  obtain ⟨ψ, hψ_ne, hψ_ker, hψ_norm⟩ := Nat.find_spec hP_ex
  have hψ_le_φ₀ : l1Norm (fun i ↦ (ψ i : ℝ)) ≤ l1Norm (fun i ↦ (φ₀ i : ℝ)) := by
    rw [← hintL1_eq ψ, ← hintL1_eq φ₀, hψ_norm]
    exact_mod_cast Nat.find_min' hP_ex ⟨φ₀, hBz₀, hφ₀_ker, rfl⟩
  have hodd_ex : ∃ w : Fin (n + 1), Odd (ψ w) := by
    by_contra hno
    push Not at hno
    choose half hhalf using hno
    have hψ_eq : ∀ i, ψ i = 2 * half i := fun i ↦ by have := hhalf i; omega
    have hhalf_ne : half ≠ 0 := by
      intro h0; apply hψ_ne; ext i; simp [hψ_eq i, h0]
    have hhalf_ker : symMatM n d *ᵥ (fun i ↦ (half i : ℝ)) = 0 := by
      have h2 : (fun i ↦ (ψ i : ℝ)) = (2 : ℝ) • (fun i ↦ (half i : ℝ)) := by
        ext i; simp [hψ_eq i]
      rw [h2, Matrix.mulVec_smul, smul_eq_zero] at hψ_ker
      exact hψ_ker.resolve_left two_ne_zero
    have hk_pos : 0 < intL1 half := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hhalf_ne
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, mem_univ i, Int.natAbs_pos.mpr hi⟩
    have htwice : intL1 ψ = 2 * intL1 half := by
      simp only [intL1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hψ_eq i, Int.natAbs_mul]; rfl
    exact Nat.find_min hP_ex (by omega : intL1 half < k_min) ⟨half, hhalf_ne, hhalf_ker, rfl⟩
  obtain ⟨w, hw⟩ := hodd_ex
  refine ⟨ψ, w, hψ_ker, hw, hψ_le_φ₀.trans (hl1_0.trans ?_)⟩
  have hsqrt_le : √(((n - d : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) + 1 := by
    have h1 : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : n - d ≤ n + 1)
    calc √(((n - d : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
        ≤ √(((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          refine Real.sqrt_le_sqrt ?_
          push_cast; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) + 1 := Real.sqrt_mul_self (by positivity)
  have hdet_pos : (0 : ℝ) < (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) :=
    Int.cast_pos.mpr (PaperLib.Matrix.det_transpose_mul_self_pos
      (linearIndependent_col_symMatBInt ℚ hd_lt))
  have hdet_eq : (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) =
      ((symMatB n d)ᵀ * symMatB n d).det :=
    (det_symMatB_gram_eq_intCast n d).symm
  have hdet_le := (det_symMatB_gram_le hd1 hd_lt).1
  have hnd_ge : (n : ℝ) ≤ 2 * ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - d))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hrpow_le :
      (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) ^ (1 / (2 * ((n - d : ℕ) : ℝ))) ≤
        (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) := by
    calc (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) ^ (1 / (2 * ((n - d : ℕ) : ℝ)))
        ≤ ((2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ))) ^
            (1 / (2 * ((n - d : ℕ) : ℝ))) := by
          rw [hdet_eq]
          exact Real.rpow_le_rpow (hdet_eq ▸ hdet_pos.le) hdet_le (by positivity)
      _ = (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ) / (2 * ((n - d : ℕ) : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_left (by positivity) hn_pos hnd_ge)
  exact mul_le_mul (by simpa using hsqrt_le) hrpow_le (by positivity) (by positivity)

/-! ### Lemmas 5.10 & 5.11 and Theorem 5.8 (`lem:symtradeoff`, `lem:majdeltareduction`,
    `thm:symtradeoff`) -/

/-- **Lemma 5.10** (`lem:symtradeoff`, `sym_lb.tex:183`): for any `r ≥ 0` and any `c_ε > 1`
(encoding `ε ≤ 2^{-Ω(log₂^{r+1} n)}`, including `c_ε = 2`, i.e., `ε ≤ 1 / n²` at `r = 0`), there
exist `c_d > 0` and `N₀ : ℕ` such that for every `n ≥ N₀` there exists `w ∈ [n]*` for which every
symmetric torus polynomial that `ε`-approximates `Δ_w` (for any `0 ≤ ε ≤ 2^{-c_ε log₂^{r+1} n}`)
has degree at least `c_d · √(n · log₂^r n)`. -/
public theorem exists_weight_symTdeg_exactWeight_tradeoff {r c_ε : ℝ} (hr : 0 ≤ r)
    (hcε : 1 < c_ε) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∃ w : Fin (n + 1), ∀ ε : ℝ, 0 ≤ ε →
        ε ≤ (2 : ℝ) ^ (-c_ε * (Real.logb 2 (n : ℝ)) ^ (r + 1)) →
        c_d * √((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r) ≤ (symTdeg ε (exactWeightFn n w) : ℝ) := by
  let δ : ℝ := (c_ε - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  let c_d : ℝ := √(δ / 16)
  have hcd : 0 < c_d := by positivity
  have htend1 := Filter.Tendsto.comp
    (isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero
    tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at htend1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac_pos : 0 < (Real.log 2) ^ r / (9 * c_d ^ 2) := by positivity
  obtain ⟨N₁, hN₁⟩ := htend1 _ hfac_pos
  let N₂ : ℕ := ⌈(2 : ℝ) ^ (3 / δ)⌉₊ + 4
  let N₃ : ℕ := ⌈1 / c_d ^ 2⌉₊ + 4
  refine ⟨c_d, hcd, max (max N₁ N₂) N₃, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := by omega
  have hnN₂ : N₂ ≤ n := by omega
  have hnN₃ : N₃ ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL_ge2 : 2 ≤ Real.logb 2 (n : ℝ) := by
    calc (2 : ℝ) = Real.logb 2 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn4_r
  set L : ℝ := Real.logb 2 (n : ℝ)
  set B : ℝ := c_d * √((n : ℝ) * L ^ r)
  let d : ℕ := ⌊B⌋₊
  have hLr_ge1 : 1 ≤ L ^ r := Real.one_le_rpow (by linarith) hr
  have hd1 : 1 ≤ d := by
    refine (Nat.one_le_floor_iff B).mpr ?_
    have hn_ge : 1 / c_d ^ 2 ≤ (n : ℝ) := by
      have : (⌈1 / c_d ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show ⌈1 / c_d ^ 2⌉₊ ≤ n by omega)
      exact (Nat.le_ceil _).trans this
    have hsq : 1 ≤ c_d ^ 2 * ((n : ℝ) * L ^ r) := by
      have h1 : 1 ≤ c_d ^ 2 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_ge (sq_nonneg c_d)
        rwa [mul_one_div_cancel (pow_ne_zero 2 hcd.ne')] at this
      calc (1 : ℝ) ≤ c_d ^ 2 * (n : ℝ) := h1
        _ ≤ c_d ^ 2 * (n : ℝ) * L ^ r := le_mul_of_one_le_right (by positivity) hLr_ge1
        _ = c_d ^ 2 * ((n : ℝ) * L ^ r) := by ring
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(c_d ^ 2 * ((n : ℝ) * L ^ r)) := Real.sqrt_le_sqrt hsq
      _ = B := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcd.le]
  have hd_le_B : (d : ℝ) ≤ B := Nat.floor_le (by positivity)
  have hd2 : 2 * d ≤ n := by
    have hsm := hN₁ n hnN₁
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, Real.rpow_one] at hsm
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (Real.log_nonneg hn1_r) r) hn_pos.le)] at hsm
    have hLr_eq : L ^ r = Real.log (n : ℝ) ^ r / (Real.log 2) ^ r := by
      rw [show L = Real.log (n : ℝ) / Real.log 2 from rfl]
      exact Real.div_rpow (Real.log_nonneg hn1_r) hlog2_pos.le r
    have hB_sq : B ^ 2 ≤ (n : ℝ) ^ 2 / 9 := by
      have hB_exp : B ^ 2 = c_d ^ 2 * ((n : ℝ) * (Real.log (n : ℝ) ^ r / Real.log 2 ^ r)) := by
        rw [← hLr_eq]; dsimp only [B]
        rw [mul_pow c_d, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      rw [hB_exp]
      have h1 := (div_lt_iff₀ hn_pos).mp hsm
      have h2 := mul_le_mul_of_nonneg_left h1.le
        (show 0 ≤ c_d ^ 2 * (n : ℝ) / Real.log 2 ^ r by positivity)
      calc c_d ^ 2 * ((n : ℝ) * (Real.log (n : ℝ) ^ r / Real.log 2 ^ r))
          = (c_d ^ 2 * (n : ℝ) / Real.log 2 ^ r) * Real.log (n : ℝ) ^ r := by ring
        _ ≤ (c_d ^ 2 * (n : ℝ) / Real.log 2 ^ r) *
              ((Real.log 2 ^ r / (9 * c_d ^ 2)) * (n : ℝ)) := h2
        _ = (n : ℝ) ^ 2 / 9 := by
            have hcd_ne : c_d ^ 2 ≠ 0 := pow_ne_zero 2 hcd.ne'
            have hlg_ne : Real.log 2 ^ r ≠ 0 := (Real.rpow_pos_of_pos hlog2_pos r).ne'
            field_simp
    have hB_le : 2 * B ≤ (n : ℝ) := by
      have : B ≤ (n : ℝ) / 3 := by
        have : B ^ 2 ≤ ((n : ℝ) / 3) ^ 2 := by linarith
        nlinarith [show 0 ≤ B by positivity]
      linarith
    exact_mod_cast (show 2 * (d : ℝ) ≤ (n : ℝ) by linarith)
  obtain ⟨ψ, w, hψ_ker, hψ_odd, hψ_l1⟩ := exists_odd_coord_short_symNullVec hd1 hd2
  refine ⟨w, fun ε hε0 hε ↦ ?_⟩
  have hodd_ip : Odd (∑ i : Fin (n + 1), ((exactWeightProfile n w i).toNat : ℤ) * ψ i) := by
    rw [Finset.sum_eq_single w]
    · simpa using hψ_odd
    · intro i _ hne; simp [exactWeightProfile_of_ne hne]
    · exact fun h ↦ absurd (mem_univ w) h
  have hl1_pos : 0 < l1Norm (fun i ↦ (ψ i : ℝ)) :=
    l1Norm_pos_of_ne_zero fun h0 ↦
      Int.not_odd_zero
        ((show ψ w = 0 by exact_mod_cast (show (ψ w : ℝ) = 0 from congrFun h0 w)) ▸ hψ_odd)
  have hε_lt : ε < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) := by
    rw [lt_div_iff₀ (by positivity)]
    have hexp1 : 16 * (d : ℝ) ^ 2 * L / (n : ℝ) ≤ δ * L ^ (r + 1) := by
      have hd2_le : (d : ℝ) ^ 2 ≤ (δ / 16) * ((n : ℝ) * L ^ r) := by
        calc (d : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_B 2
          _ = (δ / 16) * ((n : ℝ) * L ^ r) := by
              simp only [B, c_d]
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      rw [div_le_iff₀ hn_pos]
      calc 16 * (d : ℝ) ^ 2 * L
          ≤ 16 * ((δ / 16) * ((n : ℝ) * L ^ r)) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_le (by norm_num))
              (by linarith)
        _ = δ * (L ^ r * L) * (n : ℝ) := by ring
        _ = δ * L ^ (r + 1) * (n : ℝ) := by rw [Real.rpow_add_one (by positivity)]
    have h2n1 : 2 * ((n : ℝ) + 1) < (2 : ℝ) ^ ((1 + δ) * L ^ (r + 1)) := by
      have hδL : 3 ≤ δ * L := by
        have hge : (2 : ℝ) ^ (3 / δ) ≤ (n : ℝ) := by
          have : (⌈(2 : ℝ) ^ (3 / δ)⌉₊ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show ⌈(2 : ℝ) ^ (3 / δ)⌉₊ ≤ n by omega)
          exact (Nat.le_ceil _).trans this
        have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hge
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlg
        linarith [(div_le_iff₀ hδ).mp hlg]
      have hL_le_Lr1 : L ≤ L ^ (r + 1) := by
        rw [Real.rpow_add_one (by positivity)]
        exact le_mul_of_one_le_left (by linarith) hLr_ge1
      calc 2 * ((n : ℝ) + 1)
          ≤ 4 * (n : ℝ) := by linarith
        _ = (2 : ℝ) ^ (2 + L) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
            norm_num
        _ < (2 : ℝ) ^ (L + δ * L) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ ((1 + δ) * L) := by congr 1; ring
        _ ≤ (2 : ℝ) ^ ((1 + δ) * L ^ (r + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hL_le_Lr1 (by positivity))
    calc ε * (2 * l1Norm (fun i ↦ (ψ i : ℝ)))
        ≤ (2 : ℝ) ^ (-c_ε * L ^ (r + 1)) *
            (2 * (((n : ℝ) + 1) * (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * L / (n : ℝ)))) :=
          mul_le_mul hε (mul_le_mul_of_nonneg_left hψ_l1 (by norm_num)) (by positivity)
            (by positivity)
      _ ≤ (2 : ℝ) ^ (-c_ε * L ^ (r + 1)) *
            ((2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ (δ * L ^ (r + 1))) := by
          rw [← mul_assoc 2 ((n : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1)
              (by positivity))
            (by positivity)
      _ < (2 : ℝ) ^ (-c_ε * L ^ (r + 1)) *
            ((2 : ℝ) ^ ((1 + δ) * L ^ (r + 1)) * (2 : ℝ) ^ (δ * L ^ (r + 1))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2n1 (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ ((-c_ε + (1 + δ) + δ) * L ^ (r + 1)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ = 1 := by
          have : -c_ε + (1 + δ) + δ = 0 := by simp only [δ]; ring
          rw [this, zero_mul, Real.rpow_zero]
  have hd_lt : d + 1 ≤ symTdeg ε (exactWeightFn n w) :=
    lt_symTorusDegree_of_odd_int_ker hψ_ker hodd_ip hε0 hε_lt
  have hB_lt : B < ((d + 1 : ℕ) : ℝ) := by simpa [d] using Nat.lt_floor_add_one B
  exact hB_lt.le.trans (by exact_mod_cast hd_lt)

/-- **Lemma 5.11 (exact finite-`n` reduction, Bhrushundi–Hosseini–Lovett–Rao Lemma 22)**
(`lem:majdeltareduction`, `sym_lb.tex:219`): if `MAJORITY_N` admits a symmetric torus polynomial of
degree at most `d` with error `ε ≥ 0`, and `N ≥ 2 * (m + 1)`, then for *every* `w ∈ [m]*`, the
exact-weight function `Δ_w` on `m` variables admits a symmetric torus polynomial of degree at most
`d` with error `2 * ε` (i.e., `symTdeg (2 * ε) (exactWeightFn m w) ≤ symTdeg ε (majorityFn N)`). -/
public theorem symTdeg_exactWeight_le_of_majority {N m : ℕ} (hNm : 2 * (m + 1) ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε) (w : Fin (m + 1)) :
    symTdeg (2 * ε) (exactWeightFn m w) ≤ symTdeg ε (majorityFn N) := by
  obtain ⟨P, hdeg, hsym, Z, hZ⟩ :=
    exists_isSymTorusApprox_symTorusDegree hε (isSymmetric_majority (n := N))
  have hmem : evalBool P ∈ lowDegree ℝ (Fin N) (symTdeg ε (majorityFn N)) :=
    mem_lowDegree_iff_exists_mvPolynomial.mpr ⟨P, hdeg, rfl⟩
  obtain ⟨q, hq_deg, hq_ev⟩ := exists_natDegree_le_eval_eq_layerAverage hmem
  have hP_eq : ∀ a : BitString N, evalBool P a = q.eval (weight a : ℝ) := by
    intro a
    rw [hq_ev (weight a) (weight_le a), layerAverage, Finset.expect_eq_sum_div_card]
    have hsum : ∑ x ∈ univ.filter (fun x : BitString N ↦ weight x = weight a), evalBool P x =
        ∑ _x ∈ univ.filter (fun x : BitString N ↦ weight x = weight a), evalBool P a :=
      Finset.sum_congr rfl fun x hx ↦ evalBool_eq_of_isSymmetric hsym (mem_filter.mp hx).2
    have hne : (univ.filter fun x : BitString N ↦ weight x = weight a).Nonempty :=
      ⟨a, mem_filter.mpr ⟨mem_univ a, rfl⟩⟩
    have hc : ((#(univ.filter fun x : BitString N ↦ weight x = weight a) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [hsum, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
  let T : ℕ := (N + 1) / 2
  have hw_le : (w : ℕ) ≤ m := Nat.lt_succ_iff.mp w.2
  have hTw1 : 1 ≤ T - (w : ℕ) := by omega
  have hTm_le : m + (T - (w : ℕ)) ≤ N := by omega
  let s₁ : ℕ := T - (w : ℕ)
  let s₂ : ℕ := T - (w : ℕ) - 1
  let rw_poly : Polynomial ℝ :=
    q.comp (Polynomial.X + Polynomial.C (s₁ : ℝ)) -
      q.comp (Polynomial.X + Polynomial.C (s₂ : ℝ))
  have hrw_deg : rw_poly.natDegree ≤ symTdeg ε (majorityFn N) := by
    have hshift : ∀ c : ℝ, (q.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ q.natDegree := by
      intro c
      have hlin : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      exact Polynomial.natDegree_comp_le.trans
        (by have := Nat.mul_le_mul_left q.natDegree hlin; omega)
    exact ((Polynomial.natDegree_sub_le _ _).trans (max_le (hshift _) (hshift _))).trans hq_deg
  let rep : ℕ → BitString N := fun k ↦
    if hk : k ≤ N then (exists_bitString_weight_eq hk).choose else fun _ ↦ false
  have hrep_w : ∀ k ≤ N, weight (rep k) = k := fun k hk ↦ by
    simp only [rep, hk, ↓reduceDIte]
    exact (exists_bitString_weight_eq hk).choose_spec
  let Q : MvPolynomial (Fin m) ℝ := symPolyOfUnivariate m rw_poly
  refine symTorusDegree_le_of_isSymTorusApprox
    ((totalDegree_symPolyOfUnivariate_le m rw_poly).trans hrw_deg)
    ⟨isSymmetric_symPolyOfUnivariate m rw_poly,
      fun x ↦ Z (rep (weight x + s₁)) - Z (rep (weight x + s₂)), fun x ↦ ?_⟩
  have hwx : weight x ≤ m := weight_le_length x
  have hk₁ : weight x + s₁ ≤ N := by omega
  have hk₂ : weight x + s₂ ≤ N := by omega
  have hq₁ : q.eval ((weight x : ℝ) + (s₁ : ℝ)) = evalBool P (rep (weight x + s₁)) := by
    rw [hP_eq, hrep_w _ hk₁, Nat.cast_add]
  have hq₂ : q.eval ((weight x : ℝ) + (s₂ : ℝ)) = evalBool P (rep (weight x + s₂)) := by
    rw [hP_eq, hrep_w _ hk₂, Nat.cast_add]
  have hevQ : evalBool Q x =
      evalBool P (rep (weight x + s₁)) - evalBool P (rep (weight x + s₂)) := by
    simp [Q, rw_poly, hq₁, hq₂]
  have hbit_diff :
      bitVal ℝ (majorityFn N (rep (weight x + s₁))) / 2 -
        bitVal ℝ (majorityFn N (rep (weight x + s₂))) / 2 =
      bitVal ℝ (exactWeightFn m w x) / 2 := by
    have hm1_iff : majorityFn N (rep (weight x + s₁)) = true ↔ (w : ℕ) ≤ weight x := by
      rw [majority_eq_true_iff, hrep_w _ hk₁]
      change T ≤ weight x + s₁ ↔ _
      omega
    have hm2_iff : majorityFn N (rep (weight x + s₂)) = true ↔ (w : ℕ) < weight x := by
      rw [majority_eq_true_iff, hrep_w _ hk₂]
      change T ≤ weight x + s₂ ↔ _
      omega
    have hdw_iff : exactWeightFn m w x = true ↔ weight x = (w : ℕ) :=
      exactWeightFn_eq_true_iff
    rcases lt_trichotomy (weight x) (w : ℕ) with hlt | heq | hgt
    · have hf1 : majorityFn N (rep (weight x + s₁)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ (not_le_of_gt hlt) (hm1_iff.mp h)
      have hf2 : majorityFn N (rep (weight x + s₂)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ (not_lt_of_gt hlt) (hm2_iff.mp h)
      have hfw : exactWeightFn m w x = false :=
        Bool.eq_false_iff.mpr fun h ↦ hlt.ne (hdw_iff.mp h)
      simp [hf1, hf2, hfw, bitVal]
    · have ht1 : majorityFn N (rep (weight x + s₁)) = true := hm1_iff.mpr heq.ge
      have hf2 : majorityFn N (rep (weight x + s₂)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ (lt_irrefl _) (heq ▸ hm2_iff.mp h)
      have htw : exactWeightFn m w x = true := hdw_iff.mpr heq
      simp [ht1, hf2, htw, bitVal]
    · have ht1 : majorityFn N (rep (weight x + s₁)) = true := hm1_iff.mpr hgt.le
      have ht2 : majorityFn N (rep (weight x + s₂)) = true := hm2_iff.mpr hgt
      have hfw : exactWeightFn m w x = false :=
        Bool.eq_false_iff.mpr fun h ↦ hgt.ne' (hdw_iff.mp h)
      simp [ht1, ht2, hfw, bitVal]
  rw [hevQ, ← hbit_diff, Int.cast_sub]
  calc |(evalBool P (rep (weight x + s₁)) - evalBool P (rep (weight x + s₂))) -
          (bitVal ℝ (majorityFn N (rep (weight x + s₁))) / 2 -
            bitVal ℝ (majorityFn N (rep (weight x + s₂))) / 2) -
          ((Z (rep (weight x + s₁)) : ℝ) - (Z (rep (weight x + s₂)) : ℝ))|
      = |(evalBool P (rep (weight x + s₁)) -
            bitVal ℝ (majorityFn N (rep (weight x + s₁))) / 2 -
            (Z (rep (weight x + s₁)) : ℝ)) -
          (evalBool P (rep (weight x + s₂)) -
            bitVal ℝ (majorityFn N (rep (weight x + s₂))) / 2 -
            (Z (rep (weight x + s₂)) : ℝ))| := by ring_nf
    _ ≤ |evalBool P (rep (weight x + s₁)) -
            bitVal ℝ (majorityFn N (rep (weight x + s₁))) / 2 -
            (Z (rep (weight x + s₁)) : ℝ)| +
          |evalBool P (rep (weight x + s₂)) -
            bitVal ℝ (majorityFn N (rep (weight x + s₂))) / 2 -
            (Z (rep (weight x + s₂)) : ℝ)| := abs_sub _ _
    _ ≤ ε + ε := add_le_add (hZ _) (hZ _)
    _ = 2 * ε := (two_mul ε).symm

/-- **Theorem 5.8** (`thm:symtradeoff`, `sym_lb.tex:161`): fix any `r ≥ 0` and any `c_ε > 1`
(representing `ε ≤ 2^{-Ω(log₂^{r+1} n)}`, including `c_ε = 2`, i.e. `ε ≤ 1 / n²` at `r = 0`).
There exist `c_d > 0` and `N₀ : ℕ` such that for all `n ≥ N₀` and all
`0 ≤ ε ≤ 2^{-c_ε log₂^{r+1} n}`, every symmetric torus polynomial that `ε`-approximates
`MAJORITY_n` has total degree at least `c_d · √(n · log₂^r n)`. -/
public theorem symTdeg_majorityFn_tradeoff {r c_ε : ℝ} (hr : 0 ≤ r) (hcε : 1 < c_ε) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ ε : ℝ, 0 ≤ ε →
      ε ≤ (2 : ℝ) ^ (-c_ε * (Real.logb 2 (n : ℝ)) ^ (r + 1)) →
      c_d * √((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r) ≤ (symTdeg ε (majorityFn n) : ℝ) := by
  let c_ε' : ℝ := (1 + c_ε) / 2
  have hcε'_gt1 : 1 < c_ε' := by simp only [c_ε']; linarith
  have hgap : 0 < c_ε - c_ε' := by simp only [c_ε']; linarith
  obtain ⟨c₀, hc₀, M₀, hM₀⟩ := exists_weight_symTdeg_exactWeight_tradeoff hr hcε'_gt1
  let N₁ : ℕ := ⌈(2 : ℝ) ^ (1 / (c_ε - c_ε'))⌉₊ + 10
  refine ⟨c₀ / (2 * (2 : ℝ) ^ r), by positivity, max (2 * M₀ + 4) N₁, fun n hn ε hε0 hε ↦ ?_⟩
  let m : ℕ := n / 2 - 1
  have hm_ge : M₀ ≤ m := by omega
  have hNm : 2 * (m + 1) ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hm4 : 4 ≤ m := by omega
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
  have hn_le_4m : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show n ≤ 4 * m by omega)
  have hLm_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < m by omega))
  have hLn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hLm_le_Ln : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_le_n
  have hm_sq_ge_n : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : n ≤ m * m := by
      have hm_lb : n ≤ 2 * m + 3 := by omega
      nlinarith
    exact_mod_cast (by simpa [sq] using this : n ≤ m ^ 2)
  have hLn_le_2Lm : Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hm_sq_ge_n
    rwa [Real.logb_pow, Nat.cast_ofNat] at h
  have h2ε : 2 * ε ≤ (2 : ℝ) ^ (-c_ε' * (Real.logb 2 (m : ℝ)) ^ (r + 1)) := by
    have hgap_L : 1 ≤ (c_ε - c_ε') * (Real.logb 2 (n : ℝ)) ^ (r + 1) := by
      have hn_ge : (2 : ℝ) ^ (1 / (c_ε - c_ε')) ≤ (n : ℝ) := by
        have : (⌈(2 : ℝ) ^ (1 / (c_ε - c_ε'))⌉₊ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / (c_ε - c_ε'))⌉₊ ≤ n by omega)
        exact (Nat.le_ceil _).trans this
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_ge
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlg
      have h1 : 1 ≤ (c_ε - c_ε') * Real.logb 2 (n : ℝ) := by
        linarith [(div_le_iff₀ hgap).mp hlg]
      have hLn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num)
                (by exact_mod_cast (show 2 ≤ n by omega))
      have hL_le : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ (r + 1) := by
        rw [Real.rpow_add_one hLn_pos.ne']
        exact le_mul_of_one_le_left hLn_pos.le (Real.one_le_rpow hLn_ge1 hr)
      exact h1.trans (mul_le_mul_of_nonneg_left hL_le hgap.le)
    have hpow_le : (Real.logb 2 (m : ℝ)) ^ (r + 1) ≤ (Real.logb 2 (n : ℝ)) ^ (r + 1) :=
      Real.rpow_le_rpow hLm_pos.le hLm_le_Ln (by linarith)
    calc 2 * ε
        ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-c_ε * (Real.logb 2 (n : ℝ)) ^ (r + 1)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hε (by norm_num)
      _ = (2 : ℝ) ^ (1 - c_ε * (Real.logb 2 (n : ℝ)) ^ (r + 1)) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (-c_ε' * (Real.logb 2 (n : ℝ)) ^ (r + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (2 : ℝ) ^ (-c_ε' * (Real.logb 2 (m : ℝ)) ^ (r + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  obtain ⟨w, hw⟩ := hM₀ m hm_ge
  have hlb_w := hw (2 * ε) (by positivity) h2ε
  have hred := symTdeg_exactWeight_le_of_majority hNm hε0 w
  have hsqrt_cmp : √((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r) ≤
      (2 * (2 : ℝ) ^ r) * √((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r) := by
    have hLr_cmp : (Real.logb 2 (n : ℝ)) ^ r ≤
        ((2 : ℝ) ^ r) ^ 2 * (Real.logb 2 (m : ℝ)) ^ r := by
      calc (Real.logb 2 (n : ℝ)) ^ r
          ≤ (2 * Real.logb 2 (m : ℝ)) ^ r := Real.rpow_le_rpow hLn_pos.le hLn_le_2Lm hr
        _ = (2 : ℝ) ^ r * (Real.logb 2 (m : ℝ)) ^ r := Real.mul_rpow (by norm_num) hLm_pos.le
        _ ≤ ((2 : ℝ) ^ r) ^ 2 * (Real.logb 2 (m : ℝ)) ^ r := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr
            nlinarith
    have hprod_cmp : (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r ≤
        (2 * (2 : ℝ) ^ r) ^ 2 * ((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r) := by
      calc (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r
          ≤ (4 * (m : ℝ)) * (((2 : ℝ) ^ r) ^ 2 * (Real.logb 2 (m : ℝ)) ^ r) :=
            mul_le_mul hn_le_4m hLr_cmp (by positivity) (by positivity)
        _ = (2 * (2 : ℝ) ^ r) ^ 2 * ((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r) := by ring
    calc √((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r)
        ≤ √((2 * (2 : ℝ) ^ r) ^ 2 * ((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r)) :=
          Real.sqrt_le_sqrt hprod_cmp
      _ = (2 * (2 : ℝ) ^ r) * √((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  calc c₀ / (2 * (2 : ℝ) ^ r) * √((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r)
      ≤ c₀ / (2 * (2 : ℝ) ^ r) *
          ((2 * (2 : ℝ) ^ r) * √((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r)) :=
        mul_le_mul_of_nonneg_left hsqrt_cmp (by positivity)
    _ = c₀ * √((m : ℝ) * (Real.logb 2 (m : ℝ)) ^ r) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ (symTdeg (2 * ε) (exactWeightFn m w) : ℝ) := hlb_w
    _ ≤ (symTdeg ε (majorityFn n) : ℝ) := Nat.cast_le.mpr hred

/-- **Special case `r = 0, ε = 1 / n²`** (`intro.tex:185`, strengthening Theorem 1.2 by a
`√(log n)` factor): any symmetric torus polynomial that `(1 / n²)`-approximates `MAJORITY_n` has
degree `Ω(√n)`. -/
public theorem symTdeg_majorityFn_inv_sq_omega_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      c * √(n : ℝ) ≤ (symTdeg (1 / (n : ℝ) ^ 2) (majorityFn n) : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ :=
    symTdeg_majorityFn_tradeoff (r := 0) (c_ε := 2) le_rfl (by norm_num)
  refine ⟨c, hc, max N₀ 2, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hε_eq :
      1 / (n : ℝ) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) * (Real.logb 2 (n : ℝ)) ^ ((0 : ℝ) + 1)) := by
    rw [zero_add, Real.rpow_one,
      show -(2 : ℝ) * Real.logb 2 (n : ℝ) = Real.logb 2 (n : ℝ) * (-2 : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast,
      one_div]
  have h := hN₀ n ((le_max_left _ _).trans hn) (1 / (n : ℝ) ^ 2) (by positivity) hε_eq.le
  simpa using h

/-- **Conditional symmetric `AND` error-degree trade-off under Conjecture 4**
(`sym_lb.tex:237–243`): assuming `MinL1SymNullspaceConjecture`, for every `r ≥ 0` and `c_ε > 1`,
every symmetric torus polynomial that `ε`-approximates `AND_n` with
`0 ≤ ε ≤ 2^{-c_ε log₂^{r+1} n}` has degree `Ω(√(n · log₂^r n))`. -/
public theorem symTdeg_andFn_tradeoff_of_conjecture
    (hconj : MinL1SymNullspaceConjecture) {r c_ε : ℝ} (hr : 0 ≤ r) (hcε : 1 < c_ε) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ ε : ℝ, 0 ≤ ε →
      ε ≤ (2 : ℝ) ^ (-c_ε * (Real.logb 2 (n : ℝ)) ^ (r + 1)) →
      c_d * √((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ r) ≤ (symTdeg ε (andFn n) : ℝ) := by
  let δ : ℝ := (c_ε - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  let c_d : ℝ := √(δ / 16)
  have hcd : 0 < c_d := by positivity
  have htend1 := Filter.Tendsto.comp
    (isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero
    tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at htend1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₁, hN₁⟩ := htend1 ((Real.log 2) ^ r / (9 * c_d ^ 2)) (by positivity)
  let N₂ : ℕ := ⌈(2 : ℝ) ^ (3 / δ)⌉₊ + 4
  let N₃ : ℕ := ⌈1 / c_d ^ 2⌉₊ + 4
  refine ⟨c_d, hcd, max (max N₁ N₂) N₃, fun n hn ε hε0 hε ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := by omega
  have hnN₂ : N₂ ≤ n := by omega
  have hnN₃ : N₃ ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge2 : 2 ≤ L := by
    calc (2 : ℝ) = Real.logb 2 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn4_r
  have hLr_ge1 : 1 ≤ L ^ r := Real.one_le_rpow (by linarith) hr
  set B : ℝ := c_d * √((n : ℝ) * L ^ r)
  let d : ℕ := ⌊B⌋₊
  have hd1 : 1 ≤ d := by
    refine (Nat.one_le_floor_iff B).mpr ?_
    have hn_ge : 1 / c_d ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (show ⌈1 / c_d ^ 2⌉₊ ≤ n by omega))
    have h1 : 1 ≤ c_d ^ 2 * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_ge (sq_nonneg c_d)
      rwa [mul_one_div_cancel (pow_ne_zero 2 hcd.ne')] at this
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(c_d ^ 2 * ((n : ℝ) * L ^ r)) := Real.sqrt_le_sqrt
          (by calc (1 : ℝ) ≤ c_d ^ 2 * (n : ℝ) := h1
                _ ≤ c_d ^ 2 * (n : ℝ) * L ^ r := le_mul_of_one_le_right (by positivity) hLr_ge1
                _ = c_d ^ 2 * ((n : ℝ) * L ^ r) := by ring)
      _ = B := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcd.le]
  have hd_le_B : (d : ℝ) ≤ B := Nat.floor_le (by positivity)
  have hd2 : 2 * d ≤ n := by
    have hsm := hN₁ n hnN₁
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, Real.rpow_one] at hsm
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (Real.log_nonneg hn1_r) r) hn_pos.le)] at hsm
    have hLr_eq : L ^ r = Real.log (n : ℝ) ^ r / (Real.log 2) ^ r := by
      rw [show L = Real.log (n : ℝ) / Real.log 2 from rfl]
      exact Real.div_rpow (Real.log_nonneg hn1_r) hlog2_pos.le r
    have hB_sq : B ^ 2 ≤ (n : ℝ) ^ 2 / 9 := by
      have hB_exp : B ^ 2 = c_d ^ 2 * ((n : ℝ) * (Real.log (n : ℝ) ^ r / Real.log 2 ^ r)) := by
        rw [← hLr_eq]; dsimp only [B]
        rw [mul_pow c_d, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      rw [hB_exp]
      have h1 := (div_lt_iff₀ hn_pos).mp hsm
      have h2 := mul_le_mul_of_nonneg_left h1.le
        (show 0 ≤ c_d ^ 2 * (n : ℝ) / Real.log 2 ^ r by positivity)
      calc c_d ^ 2 * ((n : ℝ) * (Real.log (n : ℝ) ^ r / Real.log 2 ^ r))
          = (c_d ^ 2 * (n : ℝ) / Real.log 2 ^ r) * Real.log (n : ℝ) ^ r := by ring
        _ ≤ (c_d ^ 2 * (n : ℝ) / Real.log 2 ^ r) *
              ((Real.log 2 ^ r / (9 * c_d ^ 2)) * (n : ℝ)) := h2
        _ = (n : ℝ) ^ 2 / 9 := by
            have hcd_ne : c_d ^ 2 ≠ 0 := pow_ne_zero 2 hcd.ne'
            have hlg_ne : Real.log 2 ^ r ≠ 0 := (Real.rpow_pos_of_pos hlog2_pos r).ne'
            field_simp
    have : B ≤ (n : ℝ) / 3 := by nlinarith [show 0 ≤ B by positivity]
    exact_mod_cast (show 2 * (d : ℝ) ≤ (n : ℝ) by linarith)
  obtain ⟨φ, w₀, hφ_ker, hφ_odd, hφ_l1⟩ := exists_odd_coord_short_symNullVec hd1 hd2
  have hφ_ne : φ ≠ 0 := fun h0 ↦ Int.not_odd_zero (by simp [h0] at hφ_odd)
  obtain ⟨ψ, hψ_ker, _, hψ_last, hψ_min⟩ := hconj n (by omega) d (by omega)
  have hψ_l1 : l1Norm (fun i ↦ (ψ i : ℝ)) ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * L / (n : ℝ)) :=
    (hψ_min φ hφ_ker hφ_ne).trans hφ_l1
  have hodd_and : Odd (∑ i : Fin (n + 1), ((andProfile n i).toNat : ℤ) * ψ i) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [hψ_last]
    · intro i _ hne
      simp [andProfile_of_ne_last hne]
    · exact fun h ↦ absurd (mem_univ _) h
  have hε_lt : ε < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) := by
    have hl1_pos : 0 < l1Norm (fun i ↦ (ψ i : ℝ)) :=
      l1Norm_pos_of_ne_zero fun h0 ↦ by
        have : (ψ (Fin.last n) : ℝ) = 0 := congrFun h0 (Fin.last n)
        simp [hψ_last] at this
    rw [lt_div_iff₀ (by positivity)]
    have hexp1 : 16 * (d : ℝ) ^ 2 * L / (n : ℝ) ≤ δ * L ^ (r + 1) := by
      have hd2_le : (d : ℝ) ^ 2 ≤ (δ / 16) * ((n : ℝ) * L ^ r) := by
        calc (d : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_B 2
          _ = (δ / 16) * ((n : ℝ) * L ^ r) := by
              simp only [B, c_d]
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      rw [div_le_iff₀ hn_pos]
      calc 16 * (d : ℝ) ^ 2 * L
          ≤ 16 * ((δ / 16) * ((n : ℝ) * L ^ r)) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_le (by norm_num))
              (by linarith)
        _ = δ * (L ^ r * L) * (n : ℝ) := by ring
        _ = δ * L ^ (r + 1) * (n : ℝ) := by rw [Real.rpow_add_one (by positivity)]
    have h2n1 : 2 * ((n : ℝ) + 1) < (2 : ℝ) ^ ((1 + δ) * L ^ (r + 1)) := by
      have hge : (2 : ℝ) ^ (3 / δ) ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast (show ⌈(2 : ℝ) ^ (3 / δ)⌉₊ ≤ n by omega))
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hge
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlg
      have hδL : 3 ≤ δ * L := by linarith [(div_le_iff₀ hδ).mp hlg]
      have hL_le_Lr1 : L ≤ L ^ (r + 1) := by
        rw [Real.rpow_add_one (by positivity)]
        exact le_mul_of_one_le_left (by linarith) hLr_ge1
      calc 2 * ((n : ℝ) + 1)
          ≤ 4 * (n : ℝ) := by linarith
        _ = (2 : ℝ) ^ (2 + L) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
            norm_num
        _ < (2 : ℝ) ^ ((1 + δ) * L) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ ≤ (2 : ℝ) ^ ((1 + δ) * L ^ (r + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hL_le_Lr1 (by positivity))
    calc ε * (2 * l1Norm (fun i ↦ (ψ i : ℝ)))
        ≤ (2 : ℝ) ^ (-c_ε * L ^ (r + 1)) *
            ((2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ (δ * L ^ (r + 1))) := by
          refine mul_le_mul hε ?_ (by positivity) (by positivity)
          calc 2 * l1Norm (fun i ↦ (ψ i : ℝ))
              ≤ (2 * ((n : ℝ) + 1)) *
                  (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * L / (n : ℝ)) := by linarith
            _ ≤ (2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ (δ * L ^ (r + 1)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1)
                  (by positivity)
      _ < (2 : ℝ) ^ (-c_ε * L ^ (r + 1)) *
            ((2 : ℝ) ^ ((1 + δ) * L ^ (r + 1)) * (2 : ℝ) ^ (δ * L ^ (r + 1))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2n1 (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ ((-c_ε + (1 + δ) + δ) * L ^ (r + 1)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ = 1 := by
          have : -c_ε + (1 + δ) + δ = 0 := by simp only [δ]; ring
          rw [this, zero_mul, Real.rpow_zero]
  have hd_lt : d + 1 ≤ symTdeg ε (andFn n) := by
    rw [← ofWeightProfile_andProfile]
    exact lt_symTorusDegree_of_odd_int_ker hψ_ker hodd_and hε0 hε_lt
  exact (show B < ((d + 1 : ℕ) : ℝ) by simpa [d] using Nat.lt_floor_add_one B).le.trans
    (by exact_mod_cast hd_lt)

/-! ### Non-degenerate intended-domain joint-hypothesis witness -/

/-- Unconditional non-degenerate intended-domain witness inhabiting the hypotheses and conclusions
of the headline theorems on `n = 16` variables (`d = 2 < √16 - 1 = 3`, `ε = 1 / 320`):
`AND_{16}` has torus degree `> 2`, `univ` has an `ε`-isolator for `MAJORITY_{16}`,
`Z(univ) = 100` (vanishing on weight `≤ 2`) is certified `IsGood`, `AND_{16}` and `MAJORITY_{16}`
have exact torus degree `16` at error `1 / 2^{18}`, and `MAJORITY_{16}` admits a symmetric torus
polynomial of degree `≤ 15` at error `1 / 2^{17}`. -/
public theorem headline_nonvacuity_witness :
    2 < tdeg (1 / 320 : ℝ) (andFn 16) ∧
    (∃ γ : Finset (Fin 16) → ℝ,
      IsIsolator 16 2 (1 / (20 * (16 : ℝ))) (majorityFn 16) univ γ) ∧
    IsGood 16 2 (1 / (20 * (16 : ℝ))) (majorityFn 16)
      (fun S ↦ if S = univ then 100 else 0) ∧
    tdeg (1 / (2 : ℝ) ^ 18) (andFn 16) = 16 ∧
    tdeg (1 / (2 : ℝ) ^ 18) (majorityFn 16) = 16 ∧
    (∃ P : MvPolynomial (Fin 16) ℝ,
      P.totalDegree ≤ 15 ∧ IsSymTorusPolynomialApprox P (1 / (2 : ℝ) ^ 17) (majorityFn 16)) := by
  have hsqrt16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_tdeg_andFn_of_lt (by omega) (by norm_num) (by norm_num)
  · exact exists_isolator_of_sq_le_card (by omega) (by push_cast; rw [hsqrt16]; norm_num)
      (majorityFn 16) (by simp)
  · refine isGood_of_abs_dualTarget_gt (by norm_num) ?_ ?_ (a := univ) ?_
    · intro b hb
      rw [Bool.eq_false_iff, ne_eq, majority_eq_true_iff, weight_setToBitString]
      omega
    · intro b hb
      have hne : b ≠ univ := fun h ↦ by subst h; simp at hb
      simp [hne]
    · have hmaj : majorityFn 16 (setToBitString univ) = true := by
        rw [majority_eq_true_iff, weight_setToBitString]; simp
      have hch : (16 : ℕ).choose 3 = 560 := by decide
      rw [dualTarget_of_true _ hmaj]
      simp only [↓reduceIte, card_univ, Fintype.card_fin, hch]
      norm_num
  · exact tdeg_andFn_eq_of_tiny_err (by omega) (by norm_num) (by norm_num)
  · have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16]
    exact tdeg_majorityFn_pow_two_eq_of_tiny_err (by omega) (by norm_num) (by norm_num)
  · exact exists_symTorusApprox_deg_pred_of_ge (by omega) le_rfl isSymmetric_majority

end Papers.arxiv_2607_12346
