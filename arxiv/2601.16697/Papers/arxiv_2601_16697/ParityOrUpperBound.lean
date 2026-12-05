module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16697.BooleanComplexity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Bounded-Error Upper Bound for `PARITY_n ∘ OR_m`

Exact zero-error damped Grover search per block establishing the `O(n √m)` upper bound and
combining with `parityOr_bounded_lower_bound` to obtain Lemma 3 (`lem:parity_or`),
`Q_ε(PARITY_n ∘ OR_m) = Θ(n √m)`, of Mori, Kikuchi, Benedetti, and Rosenkranz, *"Sparsity-dependent
Complexity Lower Bound of Quantum Linear System Solvers"* (`arXiv:2601.16697`).

## Main definitions

* `Papers.arxiv_2601_16697.exactGroverSteps`: damped Grover iteration count
  `k = ⌈π / (4 arcsin(1 / √m)) - 1 / 2⌉₊` achieving zero error on unique-marked `OR_m`.

## Main results

* `Papers.arxiv_2601_16697.two_mul_exactGroverSteps_add_one_le`:
  `2 * exactGroverSteps m + 1 ≤ 5 * √m` for `m ≥ 1`.
* `Papers.arxiv_2601_16697.parityOr_bounded_upper_bound`: exact zero-error algorithm for
  `PARITY_n ∘ OR_m` using `n * (2 * exactGroverSteps m + 1)` queries.
* `Papers.arxiv_2601_16697.boundedQuantumQueryComplexity_parityOr_theta` (Lemma 3,
  `lem:parity_or`): `ε² · n √m / 2 ≤ Q_ε(PARITY_n ∘ OR_m) ≤ 5 · n √m`.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Function Cslib Cslib.BitString Cslib.Quantum

/-! ### Exact zero-error `O(n √m)` upper bound for `PARITY_n ∘ OR_m` (Lemma 3 upper bound) -/

/-- Exact damped Grover step count for a single `m`-bit block (`m ≥ 1`):
`k = ⌈π / (4 arcsin(1 / √m)) - 1 / 2⌉₊`. -/
noncomputable def exactGroverSteps (m : ℕ) : ℕ :=
  ⌈Real.pi / (4 * Real.arcsin (1 / Real.sqrt m)) - 1 / 2⌉₊

/-- Asymptotic upper bound on `exactGroverSteps m`: `2 * exactGroverSteps m + 1 ≤ 5 * √m` for
every `m ≥ 1`. -/
theorem two_mul_exactGroverSteps_add_one_le {m : ℕ} (hm : 1 ≤ m) :
    (2 * exactGroverSteps m + 1 : ℝ) ≤ 5 * Real.sqrt m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hsqrt_ge : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  have hinv_le : 1 / Real.sqrt m ≤ 1 := by
    rw [div_le_one hsqrt_pos]; exact hsqrt_ge
  have harcsin_ge : 1 / Real.sqrt m ≤ Real.arcsin (1 / Real.sqrt m) := by
    have hnn : 0 ≤ Real.arcsin (1 / Real.sqrt m) :=
      Real.arcsin_nonneg.mpr (by positivity)
    have hsin : Real.sin (Real.arcsin (1 / Real.sqrt m)) ≤ Real.arcsin (1 / Real.sqrt m) :=
      Real.sin_le hnn
    rwa [Real.sin_arcsin (by linarith [div_pos one_pos hsqrt_pos]) hinv_le] at hsin
  have harcsin_pos : 0 < Real.arcsin (1 / Real.sqrt m) :=
    lt_of_lt_of_le (by positivity) harcsin_ge
  have hratio : Real.pi / (4 * Real.arcsin (1 / Real.sqrt m)) ≤ Real.pi * Real.sqrt m / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1 ≤ Real.sqrt m * Real.arcsin (1 / Real.sqrt m) := by
      have := mul_le_mul_of_nonneg_left harcsin_ge hsqrt_pos.le
      rwa [mul_one_div_cancel hsqrt_pos.ne'] at this
    nlinarith [Real.pi_pos]
  have hceil : (exactGroverSteps m : ℝ) ≤ Real.pi * Real.sqrt m / 4 + 1 := by
    by_cases h0 : Real.pi / (4 * Real.arcsin (1 / Real.sqrt m)) - 1 / 2 ≤ 0
    · have hk0 : exactGroverSteps m = 0 := Nat.ceil_eq_zero.mpr h0
      rw [hk0]; simp only [Nat.cast_zero]; positivity
    · have hlt := Nat.ceil_lt_add_one (le_of_not_ge h0)
      change (⌈Real.pi / (4 * Real.arcsin (1 / Real.sqrt m)) - 1 / 2⌉₊ : ℝ) ≤ _
      linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith

/-- **Lemma 3 upper bound (`lem:parity_or`)**: For every `n ≥ 1` and `m ≥ 1`, there is an exact
zero-error (bias `1 / 2`) quantum query algorithm solving `PARITY_n ∘ OR_m` on
`parityOrPromise n m` using `n * (2 * exactGroverSteps m + 1) ≤ 5 * n * √m` queries. -/
theorem parityOr_bounded_upper_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    QuantumQuerySolvesWithBias (parityOrPromise n m) (parityOrFun n m)
      (n * (2 * exactGroverSteps m + 1)) (1 / 2) := by
  classical
  let k : ℕ := exactGroverSteps m
  let Bsteps : ℕ := 2 * k + 1
  have hm1 : 1 ≤ m := hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hsqrt_ge : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm1)
  let θ₀ : ℝ := Real.arcsin (1 / Real.sqrt m)
  have hθ₀_pos : 0 < θ₀ :=
    Real.arcsin_pos.mpr (by positivity)
  have hθ₀_le : θ₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  let θ : ℝ := Real.pi / (2 * (2 * k + 1))
  have hθ_pos : 0 < θ := by positivity [Real.pi_pos]
  have hθ_le_θ₀ : θ ≤ θ₀ := by
    have hk_ge : Real.pi / (4 * θ₀) - 1 / 2 ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : Real.pi / (2 * θ₀) = 2 * (Real.pi / (4 * θ₀)) := by ring
    have h2k1 : Real.pi / (2 * θ₀) ≤ 2 * (k : ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at h2k1
    rw [show θ = Real.pi / (2 * (2 * (k : ℝ) + 1)) by rfl, div_le_iff₀ (by positivity)]
    linarith
  have hθ_le_half_pi : θ ≤ Real.pi / 2 := hθ_le_θ₀.trans hθ₀_le
  have hsin_θ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin_θ_le : Real.sin θ ≤ 1 / Real.sqrt m := by
    calc Real.sin θ ≤ Real.sin θ₀ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ₀_le hθ_le_θ₀
      _ = 1 / Real.sqrt m :=
          Real.sin_arcsin (by linarith [div_pos one_pos hsqrt_pos])
            ((div_le_one hsqrt_pos).mpr hsqrt_ge)
  let α : ℝ := Real.sqrt m * Real.sin θ
  have hα_pos : 0 < α := mul_pos hsqrt_pos hsin_θ_pos
  have hα_le : α ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsin_θ_le hsqrt_pos.le
    rwa [mul_one_div_cancel hsqrt_pos.ne'] at this
  have h1_sub_α2 : 0 ≤ 1 - α ^ 2 := by nlinarith
  let i₀ : Fin m := ⟨0, hm⟩
  -- Single-block damped uniform state `ψ_u` on `Fin m × Bool`.
  let ψu : EuclideanSpace ℂ (Fin m × Bool) := WithLp.toLp 2 fun (i, b) =>
    if b then ((Real.sin θ : ℝ) : ℂ)
    else if i = i₀ then ((Real.sqrt (1 - α ^ 2) : ℝ) : ℂ)
    else 0
  have hψu_norm : ‖ψu‖ = 1 := by
    have hsq : ‖ψu‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hrow (i : Fin m) : ∑ b : Bool, ‖ψu.ofLp (i, b)‖ ^ 2 =
          Real.sin θ ^ 2 + (if i = i₀ then 1 - α ^ 2 else 0) := by
        rw [Fintype.sum_bool]
        by_cases hi : i = i₀
        · simp only [ψu, hi, Bool.false_eq_true, ↓reduceIte, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1_sub_α2]
        · simp only [ψu, hi, Bool.false_eq_true, ↓reduceIte, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero]
      simp_rw [hrow]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq']
      simp only [mem_univ, ↓reduceIte]
      have hαsq : (m : ℝ) * Real.sin θ ^ 2 = α ^ 2 := by
        simp only [α, mul_pow, Real.sq_sqrt hmpos.le]
      linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψu])
  -- Householder reflection `D` about `ψu` on `EuclideanSpace ℂ (Fin m × Bool)`.
  let D : EuclideanSpace ℂ (Fin m × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m × Bool) :=
    { toFun := fun φ => (2 * inner ℂ ψu φ) • ψu - φ
      map_add' := fun φ₁ φ₂ => by rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun c φ => by
        simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
        congr 1; congr 1; ring
      norm_map' := fun φ => by
        have hsq : ‖(2 * inner ℂ ψu φ) • ψu - φ‖ ^ 2 = ‖φ‖ ^ 2 := by
          rw [@norm_sub_sq ℂ, norm_smul, hψu_norm, mul_one, norm_mul, Complex.norm_ofNat, mul_pow,
            inner_smul_left]
          have hre : RCLike.re ((starRingEnd ℂ) (2 * inner ℂ ψu φ) * inner ℂ ψu φ) =
              2 * ‖inner ℂ ψu φ‖ ^ 2 := by
            change ((starRingEnd ℂ) (2 * inner ℂ ψu φ) * inner ℂ ψu φ).re = _
            rw [(starRingEnd ℂ).map_mul, map_ofNat, mul_assoc, mul_comm ((starRingEnd ℂ) _),
              Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have h2 : ((2 : ℂ) * ((‖inner ℂ ψu φ‖ ^ 2 : ℝ) : ℂ)).re = 2 * ‖inner ℂ ψu φ‖ ^ 2 := by
              rw [show (2 : ℂ) * ((‖inner ℂ ψu φ‖ ^ 2 : ℝ) : ℂ) =
                ((2 * ‖inner ℂ ψu φ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
            exact h2
          rw [hre]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hD_involution (φ : EuclideanSpace ℂ (Fin m × Bool)) : D (D φ) = φ := by
    simp only [D, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hψu_norm]
    norm_num
    rw [show (2 : ℂ) * (2 * inner ℂ ψu φ - inner ℂ ψu φ) = 2 * inner ℂ ψu φ by ring]
    abel
  -- Single-block phase oracle on `EuclideanSpace ℂ (Fin m × Bool)`.
  let blkPhase (x : BitString m) :
      EuclideanSpace ℂ (Fin m × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m × Bool) :=
    { toFun := fun φ =>
        WithLp.toLp 2 fun (i, b) => (if b && x i then (-1 : ℂ) else 1) * φ.ofLp (i, b)
      map_add' := fun φ₁ φ₂ => by ext ⟨i, b⟩; simp [mul_add]
      map_smul' := fun c φ => by ext ⟨i, b⟩; simp
      norm_map' := fun φ => by
        have hsq : ‖(WithLp.toLp 2 fun (i, b) =>
            (if b && x i then (-1 : ℂ) else 1) * φ.ofLp (i, b) :
              EuclideanSpace ℂ (Fin m × Bool))‖ ^ 2 = ‖φ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, norm_mul]
          refine sum_congr rfl fun ⟨i, b⟩ _ => ?_
          split_ifs <;> simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hblkPhase_sq (x : BitString m) (φ : EuclideanSpace ℂ (Fin m × Bool)) :
      blkPhase x (blkPhase x φ) = φ := by
    ext ⟨i, b⟩
    simp only [blkPhase, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    split_ifs <;> simp
  -- Exact Grover correctness on a single block satisfying `orPromise m x`.
  have hgrover_zero : ∀ r : ℕ, (fun φ => D (blkPhase (fun _ => false) φ))^[r] ψu = ψu := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      have hbp : blkPhase (fun _ => false) ψu = ψu := by
        ext ⟨i, b⟩; simp [blkPhase]
      rw [hbp]
      simp only [D, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        inner_self_eq_norm_sq_to_K, hψu_norm]
      norm_num
      exact two_smul ℂ ψu |> fun h => by rw [h]; abel
  have hgrover_marked (z : Fin m) :
      (fun φ => D (blkPhase (marked z) φ))^[k] ψu = ket (z, true) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, Function.iterate_zero_apply]
      have hθ_pi2 : θ = Real.pi / 2 := by simp [θ, hk0]
      have hsin1 : Real.sin θ = 1 := by rw [hθ_pi2, Real.sin_pi_div_two]
      have hm_eq1 : m = 1 := by
        have hle1 : Real.sqrt m ≤ 1 := by
          have := hsin_θ_le
          rw [hsin1, one_le_div hsqrt_pos] at this
          exact this
        have hsq : (m : ℝ) ≤ 1 := by
          have := pow_le_pow_left₀ hsqrt_pos.le hle1 2
          rwa [Real.sq_sqrt hmpos.le, one_pow] at this
        have hmle1 : m ≤ 1 := by exact_mod_cast hsq
        omega
      have hα1 : α = 1 := by
        simp [α, hm_eq1, hsin1]
      ext ⟨i, b⟩
      cases b
      · simp only [ψu, Bool.false_eq_true, ↓reduceIte, hα1, one_pow, sub_self,
          Real.sqrt_zero, Complex.ofReal_zero, ite_self, ket_apply, Prod.mk.injEq, and_false]
      · have hiz : i = z := Fin.ext (by omega)
        simp [ψu, hsin1, hiz]
    · have hθ_lt : θ < Real.pi / 2 := by
        have hgt : (1 : ℝ) < 2 * (k : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          linarith
        have : Real.pi / (2 * (2 * (k : ℝ) + 1)) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]
        exact this
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
      let ez : EuclideanSpace ℂ (Fin m × Bool) := ket (z, true)
      let uz : EuclideanSpace ℂ (Fin m × Bool) :=
        ((Real.cos θ)⁻¹ : ℂ) • (ψu - (Real.sin θ : ℂ) • ez)
      have hez_inner_ψu : inner ℂ ez ψu = (Real.sin θ : ℂ) := by
        rw [PiLp.inner_apply, sum_eq_single (z, true)]
        · simp [ez, ψu]
        · intro p _ hp
          simp [ez, ket_apply, hp]
        · intro habs; exact absurd (mem_univ _) habs
      have hψu_inner_ez : inner ℂ ψu ez = (Real.sin θ : ℂ) := by
        rw [← inner_conj_symm, hez_inner_ψu, Complex.conj_ofReal]
      have hψu_decomp : ψu = (Real.sin θ : ℂ) • ez + (Real.cos θ : ℂ) • uz := by
        simp only [uz, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcos_pos.ne'),
          one_smul]
        abel
      have hψu_inner_uz : inner ℂ ψu uz = (Real.cos θ : ℂ) := by
        simp only [uz, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, hψu_norm,
          hψu_inner_ez]
        have h1 : (1 : ℂ) - (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = (Real.cos θ : ℂ) ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ
          have hreal : 1 - Real.sin θ * Real.sin θ = Real.cos θ ^ 2 := by nlinarith
          exact_mod_cast hreal
        simp only [map_one, one_pow]
        rw [h1]
        field_simp [Complex.ofReal_ne_zero.mpr hcos_pos.ne']
      have hbp_ez : blkPhase (marked z) ez = -ez := by
        ext ⟨i, b⟩
        simp only [blkPhase, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, ez, ket_apply, PiLp.neg_apply, marked]
        by_cases h : (i, b) = (z, true)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        · simp [h]
      have hbp_uz : blkPhase (marked z) uz = uz := by
        ext ⟨i, b⟩
        simp only [blkPhase, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, marked]
        by_cases h : (i, b) = (z, true)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          have huz0 : uz.ofLp (i, true) = 0 := by
            simp [uz, ψu, ez]
          simp [huz0]
        · have hcond : (b && decide (i = z)) = false := by
            cases b
            · rfl
            · simp only [Bool.true_and, decide_eq_false_iff_not]
              intro hi; exact h (Prod.ext hi rfl)
          simp [hcond]
      have hstep_rot (φ : ℝ) :
          D (blkPhase (marked z) ((Real.sin φ : ℂ) • ez + (Real.cos φ : ℂ) • uz)) =
            (Real.sin (φ + 2 * θ) : ℂ) • ez + (Real.cos (φ + 2 * θ) : ℂ) • uz := by
        rw [map_add, map_smul, map_smul, hbp_ez, hbp_uz, smul_neg]
        simp only [D, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          inner_add_right, inner_neg_right, inner_smul_right, hψu_inner_ez, hψu_inner_uz]
        rw [hψu_decomp, smul_add, smul_smul, smul_smul]
        have hsin_id : 2 * (-(Real.sin φ * Real.sin θ) + Real.cos φ * Real.cos θ) * Real.sin θ +
            Real.sin φ = Real.sin (φ + 2 * θ) := by
          have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
            rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ]
          rw [Real.sin_add, Real.sin_two_mul, hcos2]
          ring
        have hcos_id : 2 * (-(Real.sin φ * Real.sin θ) + Real.cos φ * Real.cos θ) * Real.cos θ -
            Real.cos φ = Real.cos (φ + 2 * θ) := by
          rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
          ring
        have hc1 : (2 * (-((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) +
              (Real.cos φ : ℂ) * (Real.cos θ : ℂ)) * (Real.sin θ : ℂ) + (Real.sin φ : ℂ)) =
            (Real.sin (φ + 2 * θ) : ℂ) := by
          rw [← hsin_id]; push_cast; ring
        have hc2 : (2 * (-((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) +
              (Real.cos φ : ℂ) * (Real.cos θ : ℂ)) * (Real.cos θ : ℂ) - (Real.cos φ : ℂ)) =
            (Real.cos (φ + 2 * θ) : ℂ) := by
          rw [← hcos_id]; push_cast; ring
        calc ((2 * (-((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) +
              (Real.cos φ : ℂ) * (Real.cos θ : ℂ)) * (Real.sin θ : ℂ)) • ez +
            (2 * (-((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) +
              (Real.cos φ : ℂ) * (Real.cos θ : ℂ)) * (Real.cos θ : ℂ)) • uz) -
            (-((Real.sin φ : ℂ) • ez) + (Real.cos φ : ℂ) • uz)
            = (2 * (-((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) +
                (Real.cos φ : ℂ) * (Real.cos θ : ℂ)) * (Real.sin θ : ℂ) +
                (Real.sin φ : ℂ)) • ez +
              (2 * (-((Real.sin φ : ℂ) * (Real.sin θ : ℂ)) +
                (Real.cos φ : ℂ) * (Real.cos θ : ℂ)) * (Real.cos θ : ℂ) -
                (Real.cos φ : ℂ)) • uz := by
                simp only [add_smul, sub_smul]; abel
          _ = _ := by rw [hc1, hc2]
      have hiter : ∀ r : ℕ, (fun φ => D (blkPhase (marked z) φ))^[r] ψu =
          (Real.sin ((2 * r + 1 : ℝ) * θ) : ℂ) • ez +
            (Real.cos ((2 * r + 1 : ℝ) * θ) : ℂ) • uz := by
        intro r
        induction r with
        | zero => simpa using hψu_decomp
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih, hstep_rot]
          have hang : (2 * (r : ℝ) + 1) * θ + 2 * θ = (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ := by
            push_cast; ring
          rw [hang]
      rw [hiter k]
      have hang_k : (2 * (k : ℝ) + 1) * θ = Real.pi / 2 := by
        simp only [θ]
        field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]
      rw [hang_k, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp [ez]
  -- Now lift single-block operations to `State (n * m) Bool` (workspace `Bool` = parity acc).
  let Dfull : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    { toFun := fun ψ => WithLp.toLp 2 fun (idx, b, acc) =>
        (D (WithLp.toLp 2 fun p : Fin m × Bool =>
          ψ.ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc))).ofLp
          ((finProdFinEquiv.symm idx).2, b)
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨idx, b, acc⟩
        have harg : (WithLp.toLp 2 fun p : Fin m × Bool =>
              (ψ₁ + ψ₂).ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc) :
                EuclideanSpace ℂ (Fin m × Bool)) =
            (WithLp.toLp 2 fun p : Fin m × Bool =>
              ψ₁.ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc)) +
            (WithLp.toLp 2 fun p : Fin m × Bool =>
              ψ₂.ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc)) := by
          ext ⟨i', b'⟩; rfl
        change (D _).ofLp _ = _
        rw [harg, map_add]; rfl
      map_smul' := fun c ψ => by
        ext ⟨idx, b, acc⟩
        have harg : (WithLp.toLp 2 fun p : Fin m × Bool =>
              (c • ψ).ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc) :
                EuclideanSpace ℂ (Fin m × Bool)) =
            c • (WithLp.toLp 2 fun p : Fin m × Bool =>
              ψ.ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc)) := by
          ext ⟨i', b'⟩; rfl
        change (D _).ofLp _ = _
        rw [harg, map_smul]; rfl
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (idx, b, acc) =>
            (D (WithLp.toLp 2 fun p : Fin m × Bool =>
              ψ.ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, p.1), p.2, acc))).ofLp
              ((finProdFinEquiv.symm idx).2, b) : State (n * m) Bool)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          conv_rhs => rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine sum_congr rfl fun t _ => ?_
          -- Swap `i`, `b`, `acc` to group by `acc` then `(i, b)`.
          have hlhs : ∑ i : Fin m, ∑ b : Bool, ∑ acc : Bool,
                ‖(D (WithLp.toLp 2 fun (i', b') =>
                  ψ.ofLp (finProdFinEquiv (t, i'), b', acc))).ofLp (i, b)‖ ^ 2 =
              ∑ acc : Bool, ∑ p : Fin m × Bool,
                ‖(D (WithLp.toLp 2 fun (i', b') =>
                  ψ.ofLp (finProdFinEquiv (t, i'), b', acc))).ofLp p‖ ^ 2 := by
            conv_lhs => enter [2, i]; rw [sum_comm]
            rw [sum_comm]
            refine sum_congr rfl fun acc _ => ?_
            rw [Fintype.sum_prod_type]
          have hrhs : ∑ i : Fin m, ∑ b : Bool, ∑ acc : Bool,
                ‖ψ.ofLp (finProdFinEquiv (t, i), b, acc)‖ ^ 2 =
              ∑ acc : Bool, ∑ p : Fin m × Bool,
                ‖(WithLp.toLp 2 fun (i', b') =>
                  ψ.ofLp (finProdFinEquiv (t, i'), b', acc) :
                    EuclideanSpace ℂ (Fin m × Bool)).ofLp p‖ ^ 2 := by
            conv_lhs => enter [2, i]; rw [sum_comm]
            rw [sum_comm]
            refine sum_congr rfl fun acc _ => ?_
            rw [Fintype.sum_prod_type]
          simpa only [Equiv.symm_apply_apply] using hlhs.trans <|
            (sum_congr rfl fun acc _ => by
              have hD := congrArg (· ^ 2) (D.norm_map
                (WithLp.toLp 2 fun (i', b') => ψ.ofLp (finProdFinEquiv (t, i'), b', acc)))
              simpa only [EuclideanSpace.norm_sq_eq] using hD).trans hrhs.symm
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  -- Swap `ctrl` and `acc` (`|idx, b, acc⟩ ↦ |idx, acc, b⟩`).
  let swapCtrlAcc : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    (permute
      { toFun := fun (idx, b, acc) => (idx, acc, b)
        invFun := fun (idx, b, acc) => (idx, acc, b)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }).toLinearIsometry
  -- Cyclic shift of block index `t ↦ (t + 1) mod n`.
  let shiftBlockPerm : Equiv.Perm (Fin (n * m) × Bool × Bool) :=
    { toFun := fun (idx, b, acc) =>
        (finProdFinEquiv (finAddMod (finProdFinEquiv.symm idx).1 ⟨1 % n, Nat.mod_lt _ hn⟩,
          (finProdFinEquiv.symm idx).2), b, acc)
      invFun := fun (idx, b, acc) =>
        (finProdFinEquiv (finSubMod (finProdFinEquiv.symm idx).1 ⟨1 % n, Nat.mod_lt _ hn⟩,
          (finProdFinEquiv.symm idx).2), b, acc)
      left_inv := fun (idx, b, acc) => by
        simp only [Equiv.symm_apply_apply, finSubMod_finAddMod, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun (idx, b, acc) => by
        simp only [Equiv.symm_apply_apply, finAddMod_finSubMod, Prod.mk.eta,
          Equiv.apply_symm_apply] }
  let shiftBlock : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    (permute shiftBlockPerm).toLinearIsometry
  -- Bit-query check step: `swapCtrlAcc ∘ hadCtrl` before and `hadCtrl ∘ swapCtrlAcc` after.
  let preCheck : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    hadCtrl.comp swapCtrlAcc
  let postCheck : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    swapCtrlAcc.comp hadCtrl
  -- Embed a single-block state `φ` at block `t` with accumulator `acc`.
  let embedBlk (t : Fin n) (acc : Bool) (φ : EuclideanSpace ℂ (Fin m × Bool)) :
      State (n * m) Bool :=
    WithLp.toLp 2 fun (idx, b, a) =>
      if (finProdFinEquiv.symm idx).1 = t ∧ a = acc then
        φ.ofLp ((finProdFinEquiv.symm idx).2, b)
      else 0
  have hDfull_embed (t : Fin n) (acc : Bool) (φ : EuclideanSpace ℂ (Fin m × Bool)) :
      Dfull (embedBlk t acc φ) = embedBlk t acc (D φ) := by
    ext ⟨idx, b, a⟩
    change (D (WithLp.toLp 2 fun (i', b') =>
      (embedBlk t acc φ).ofLp (finProdFinEquiv ((finProdFinEquiv.symm idx).1, i'), b', a))).ofLp
      ((finProdFinEquiv.symm idx).2, b) = _
    simp only [embedBlk, Equiv.symm_apply_apply]
    by_cases hta : (finProdFinEquiv.symm idx).1 = t ∧ a = acc
    · simp only [hta]
      rfl
    · simp only [hta, ↓reduceIte]
      have h0 : (WithLp.toLp 2 fun (i', b') => (0 : ℂ) : EuclideanSpace ℂ (Fin m × Bool)) = 0 :=
        by ext ⟨_, _⟩; rfl
      rw [h0, map_zero]; rfl
  have hphase_embed (X : BitString (n * m)) (t : Fin n) (acc : Bool)
      (φ : EuclideanSpace ℂ (Fin m × Bool)) :
      phaseOracle X (embedBlk t acc φ) = embedBlk t acc (blkPhase (blockOf n m X t) φ) := by
    ext ⟨idx, b, a⟩
    simp only [phaseOracle_apply, embedBlk, WithLp.ofLp_toLp, blkPhase, LinearIsometry.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, blockOf_apply]
    by_cases hta : (finProdFinEquiv.symm idx).1 = t ∧ a = acc
    · rcases hta with ⟨ht, ha⟩
      simp only [ht, ha, and_self, ↓reduceIte]
      have hidx : finProdFinEquiv (t, (finProdFinEquiv.symm idx).2) = idx := by
        rw [← ht, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hidx]
    · simp only [hta, ↓reduceIte, mul_zero]
  have hcheck_embed (X : BitString (n * m)) (t : Fin n) (acc : Bool)
      (hprom : orPromise m (blockOf n m X t)) :
      postCheck (phaseOracle X (preCheck (embedBlk t acc
        ((fun φ => D (blkPhase (blockOf n m X t) φ))^[k] ψu)))) =
      embedBlk t (acc ^^ partialOrFun m (blockOf n m X t))
        ((fun φ => D (blkPhase (blockOf n m X t) φ))^[k] ψu) := by
    have hcomp : postCheck (phaseOracle X (preCheck (embedBlk t acc
        ((fun φ => D (blkPhase (blockOf n m X t) φ))^[k] ψu)))) =
        swapCtrlAcc (permute (bitFlip X) (swapCtrlAcc (embedBlk t acc
          ((fun φ => D (blkPhase (blockOf n m X t) φ))^[k] ψu)))) := by
      simp only [postCheck, preCheck, LinearIsometry.coe_comp, Function.comp_apply,
        hadCtrl_phaseOracle_hadCtrl_eq_permute]
    rw [hcomp]
    by_cases hex : ∃ z : Fin m, blockOf n m X t z = true
    · obtain ⟨z, hz⟩ := hex
      have hblk_eq : blockOf n m X t = marked z := by
        funext i
        by_cases hiz : i = z
        · subst hiz; rw [hz]; simp [marked]
        · have hf : blockOf n m X t i = false := by
            cases hi : blockOf n m X t i
            · rfl
            · exact absurd (orPromise_iff.mp hprom i z hi hz) hiz
          rw [hf]; simp [marked, hiz]
      have hor : partialOrFun m (blockOf n m X t) = true :=
        partialOrFun_eq_true_iff.mpr ⟨z, hz⟩
      rw [hor, hblk_eq, hgrover_marked z]
      ext ⟨idx, b, a⟩
      simp only [swapCtrlAcc, LinearIsometryEquiv.coe_toLinearIsometry, permute_apply,
        Equiv.coe_fn_symm_mk, bitFlip_symm, bitFlip_apply, embedBlk, ket_apply]
      by_cases hidx : (finProdFinEquiv.symm idx).1 = t ∧ (finProdFinEquiv.symm idx).2 = z ∧
          b = true
      · rcases hidx with ⟨ht, hi, rfl⟩
        have hXidx : X idx = true := by
          have h1 := hz
          rw [blockOf_apply, ← ht, ← hi, Prod.mk.eta, Equiv.apply_symm_apply] at h1
          exact h1
        simp only [ht, hi, hXidx, Bool.xor_true, true_and, ↓reduceIte]
        cases a <;> cases acc <;> simp
      · have hzero_lhs : (if (finProdFinEquiv.symm idx).1 = t ∧ (a ^^ X idx) = acc then
            if ((finProdFinEquiv.symm idx).2, b) = (z, true) then (1 : ℂ) else 0 else 0) = 0 := by
          split_ifs with h1 h2
          · exfalso; exact hidx ⟨h1.1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩
          · rfl
          · rfl
        have hzero_rhs : (if (finProdFinEquiv.symm idx).1 = t ∧ a = (acc ^^ true) then
            if ((finProdFinEquiv.symm idx).2, b) = (z, true) then (1 : ℂ) else 0 else 0) = 0 := by
          split_ifs with h1 h2
          · exfalso; exact hidx ⟨h1.1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩
          · rfl
          · rfl
        exact hzero_lhs.trans hzero_rhs.symm
    · push Not at hex
      have hblk_zero : blockOf n m X t = fun _ => false :=
        funext fun i => Bool.eq_false_iff.mpr (hex i)
      have hor : partialOrFun m (blockOf n m X t) = false :=
        partialOrFun_eq_false_iff.mpr fun z => Bool.eq_false_iff.mpr (hex z)
      rw [hor, hblk_zero, hgrover_zero k, Bool.xor_false]
      ext ⟨idx, b, a⟩
      simp only [swapCtrlAcc, LinearIsometryEquiv.coe_toLinearIsometry, permute_apply,
        Equiv.coe_fn_symm_mk, bitFlip_symm, bitFlip_apply, embedBlk]
      by_cases ht : (finProdFinEquiv.symm idx).1 = t
      · have hXidx : X idx = false := by
          have h1 := congrFun hblk_zero (finProdFinEquiv.symm idx).2
          rw [blockOf_apply, ← ht, Prod.mk.eta, Equiv.apply_symm_apply] at h1
          exact h1
        simp only [ht, hXidx, Bool.xor_false]
      · simp only [ht, false_and, ↓reduceIte]
  -- Define the `n * (2k + 1)`-query algorithm processing blocks `0, 1, …, n - 1`.
  let ψ₀ : State (n * m) Bool := embedBlk ⟨0, hn⟩ false ψu
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← Equiv.sum_comp finProdFinEquiv]
      simp only [Fintype.sum_prod_type]
      rw [sum_eq_single ⟨0, hn⟩]
      · simp only [ψ₀, embedBlk, Equiv.symm_apply_apply, true_and]
        have h1 : ∑ i : Fin m, ∑ b : Bool, ∑ a : Bool,
              ‖if a = false then ψu.ofLp (i, b) else 0‖ ^ 2 = ‖ψu‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
          simp
        rw [h1, hψu_norm, one_pow]
      · intro t _ ht
        refine sum_eq_zero fun i _ => sum_eq_zero fun b _ => sum_eq_zero fun a _ => ?_
        simp [ψ₀, embedBlk, ht]
      · intro habs; exact absurd (mem_univ (⟨0, hn⟩ : Fin n)) habs
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ₀])
  -- Per-query pre- and post-processing unitaries for phase `r ∈ {0, …, 2k}` inside a block:
  -- queries `0 .. k - 1` apply `Dfull ∘ phaseOracle`, query `k` applies the bit-check sandwich
  -- `postCheck ∘ phaseOracle ∘ preCheck`, and queries `k + 1 .. 2k` uncompute via
  -- `phaseOracle ∘ Dfull`; `shiftBlock` advances between consecutive blocks.
  let afterQuery (r : ℕ) : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    if r < k then Dfull
    else if r = k then postCheck
    else LinearIsometry.id
  let beforeQuery (r : ℕ) : State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool :=
    if r < k then LinearIsometry.id
    else if r = k then preCheck
    else Dfull
  -- Notice: for query `q` (`0 ≤ q < Bsteps`), we apply `beforeQuery q` BEFORE query `q` and
  -- `afterQuery q` AFTER query `q`!
  -- Check the composition across all `Bsteps = 2k + 1` queries of one block!
  -- * Queries `0 .. k - 1`: each does `Dfull ∘ phaseOracle X ∘ id` = `D ∘ O` (`k` times!).
  -- * Query `k`: does `postCheck ∘ phaseOracle X ∘ preCheck` (1 bit-check query!).
  -- * Queries `k + 1 .. 2k`: each does `id ∘ phaseOracle X ∘ Dfull` = `O ∘ D` (`k` times!).
  -- And between block `j` (ending after query `2k`) and block `j + 1` (starting before query `0`),
  -- we apply `shiftBlock`!
  let totalT : ℕ := n * Bsteps
  let U : ℕ → State (n * m) Bool →ₗᵢ[ℂ] State (n * m) Bool := fun t =>
    if t = 0 then beforeQuery 0
    else if t < totalT then
      if t % Bsteps = 0 then
        (beforeQuery 0).comp (shiftBlock.comp (afterQuery (Bsteps - 1)))
      else
        (beforeQuery (t % Bsteps)).comp (afterQuery (t % Bsteps - 1))
    else if t = totalT then afterQuery (Bsteps - 1)
    else LinearIsometry.id
  -- Helper: running `Bsteps` queries starting from `beforeQuery 0 (embedBlk j acc ψu)` reaches
  -- `afterQuery (Bsteps - 1) ... = embedBlk j (acc ^^ f_OR(X_j)) ψu`!
  have hblk_uncompute (x : BitString m) (φ : EuclideanSpace ℂ (Fin m × Bool)) :
      (fun ψ => blkPhase x (D ψ))^[k] ((fun ψ => D (blkPhase x ψ))^[k] φ) = φ := by
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hD_involution,
        hblkPhase_sq]
      exact ih
  -- Prove the invariant by induction on query count `t` (tracking block `j = t / Bsteps` and
  -- phase `r = t % Bsteps` for `t < totalT`)!
  let accUpTo (X : BitString (n * m)) (j : ℕ) : Bool :=
    Cslib.parityOn (univ.filter fun t : Fin n => t.val < j)
      (fun t => partialOrFun m (blockOf n m X t))
  have hacc_zero (X : BitString (n * m)) : accUpTo X 0 = false := by
    simp [accUpTo, Cslib.parityOn_empty]
  have hacc_succ (X : BitString (n * m)) {j : ℕ} (hj : j < n) :
      accUpTo X (j + 1) = (accUpTo X j ^^ partialOrFun m (blockOf n m X ⟨j, hj⟩)) := by
    have hset : (univ.filter fun t : Fin n => t.val < j + 1) =
        insert ⟨j, hj⟩ (univ.filter fun t : Fin n => t.val < j) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    change Cslib.parityOn (univ.filter fun t : Fin n => t.val < j + 1) _ = _
    rw [hset, Cslib.parityOn_insert (by simp), Bool.xor_comm]
  have hacc_n (X : BitString (n * m)) : accUpTo X n = parityOrFun n m X := by
    have hset : (univ.filter fun t : Fin n => t.val < n) = univ := by
      ext t; simp
    change Cslib.parityOn (univ.filter fun t : Fin n => t.val < n) _ = _
    rw [hset, parityOrFun_apply, parityFun_apply, Cslib.parity]
  let blkStage (X : BitString (n * m)) (j : Fin n) (r : ℕ) : State (n * m) Bool :=
    if r ≤ k then
      embedBlk j (accUpTo X j.val) ((fun φ => D (blkPhase (blockOf n m X j) φ))^[r] ψu)
    else
      embedBlk j (accUpTo X (j.val + 1))
        ((fun φ => blkPhase (blockOf n m X j) (D φ))^[r - k - 1]
          ((fun φ => D (blkPhase (blockOf n m X j) φ))^[k] ψu))
  have hshift_embed (j : Fin n) (hj : j.val + 1 < n) (acc : Bool)
      (φ : EuclideanSpace ℂ (Fin m × Bool)) :
      shiftBlock (embedBlk j acc φ) = embedBlk ⟨j.val + 1, hj⟩ acc φ := by
    ext ⟨idx, b, a⟩
    simp only [shiftBlock, LinearIsometryEquiv.coe_toLinearIsometry, permute_apply,
      shiftBlockPerm, Equiv.coe_fn_symm_mk, embedBlk, Equiv.symm_apply_apply]
    have hiff : finSubMod (finProdFinEquiv.symm idx).1 ⟨1 % n, Nat.mod_lt _ hn⟩ = j ↔
        (finProdFinEquiv.symm idx).1 = ⟨j.val + 1, hj⟩ := by
      constructor
      · intro h
        have h' := congrArg (fun x => finAddMod x ⟨1 % n, Nat.mod_lt _ hn⟩) h
        rw [finAddMod_finSubMod] at h'
        rw [h']
        ext
        rw [finAddMod_val]
        have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1mod, Nat.mod_eq_of_lt hj]
      · intro h
        rw [h]
        ext
        rw [finSubMod_val]
        have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1mod, show j.val + 1 + (n - 1) = j.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
    simp only [hiff]
  -- Single query step inside a block:
  -- `afterQuery r (phaseOracle X (beforeQuery r (blkStage X j r))) = blkStage X j (r + 1)`!
  have hinner_step (X : BitString (n * m)) (hprom : parityOrPromise n m X) (j : Fin n)
      {r : ℕ} (hr : r < Bsteps) :
      afterQuery r (phaseOracle X (beforeQuery r (blkStage X j r))) =
        blkStage X j (r + 1) := by
    by_cases hrk : r < k
    · have hle : r ≤ k := hrk.le
      have hle' : r + 1 ≤ k := hrk
      simp only [afterQuery, beforeQuery, blkStage, hrk, hle, hle', ↓reduceIte,
        LinearIsometry.id_apply, hphase_embed, hDfull_embed, Function.iterate_succ_apply']
    · by_cases hreq : r = k
      · subst hreq
        have hle : k ≤ k := le_rfl
        have hnotle : ¬k + 1 ≤ k := by omega
        simp only [afterQuery, beforeQuery, blkStage, lt_self_iff_false, hle, hnotle, ↓reduceIte]
        rw [hcheck_embed X j (accUpTo X j.val) (parityOrPromise_iff.mp hprom j), hacc_succ X j.isLt]
        rw [show k + 1 - k - 1 = 0 by omega, Function.iterate_zero_apply]
      · have hgt : k < r := by omega
        have hnotle1 : ¬r ≤ k := by omega
        have hnotle2 : ¬r + 1 ≤ k := by omega
        simp only [afterQuery, beforeQuery, blkStage, hrk, hreq, hnotle1, hnotle2, ↓reduceIte,
          LinearIsometry.id_apply, hDfull_embed, hphase_embed]
        have hsub : r + 1 - k - 1 = (r - k - 1) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
  have hBsteps_pos : 0 < Bsteps := by omega
  have htotalT_pos : 0 < totalT := Nat.mul_pos hn hBsteps_pos
  have hmod_succ_zero (t : ℕ) (h : (t + 1) % Bsteps = 0) :
      t % Bsteps = Bsteps - 1 ∧ (t + 1) / Bsteps = t / Bsteps + 1 := by
    have hlt := Nat.mod_lt t hBsteps_pos
    have hmod_t : t % Bsteps = Bsteps - 1 := by
      by_contra hne
      have hlt' : t % Bsteps + 1 < Bsteps := by omega
      have h1 : (t + 1) % Bsteps = t % Bsteps + 1 := by
        have hdm := Nat.div_add_mod t Bsteps
        have heq : t + 1 = Bsteps * (t / Bsteps) + (t % Bsteps + 1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
      omega
    have hdiv_eq : (t + 1) / Bsteps = t / Bsteps + 1 := by
      have h1 := Nat.div_add_mod (t + 1) Bsteps
      have h2 := Nat.div_add_mod t Bsteps
      have hmul : Bsteps * ((t + 1) / Bsteps) = Bsteps * (t / Bsteps + 1) := by
        rw [mul_add, mul_one]; omega
      exact Nat.eq_of_mul_eq_mul_left hBsteps_pos hmul
    exact ⟨hmod_t, hdiv_eq⟩
  have hmod_succ_ne (t : ℕ) (h : (t + 1) % Bsteps ≠ 0) :
      (t + 1) % Bsteps = t % Bsteps + 1 ∧ (t + 1) / Bsteps = t / Bsteps := by
    have hlt := Nat.mod_lt t hBsteps_pos
    have hlt' : t % Bsteps + 1 < Bsteps := by
      by_contra hge
      have heq : t % Bsteps + 1 = Bsteps := by omega
      have h0 : (t + 1) % Bsteps = 0 := by
        have hdm := Nat.div_add_mod t Bsteps
        have hmul : t + 1 = Bsteps * (t / Bsteps + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      exact h h0
    have hmod_t : (t + 1) % Bsteps = t % Bsteps + 1 := by
      have hdm := Nat.div_add_mod t Bsteps
      have h1 : t + 1 = Bsteps * (t / Bsteps) + (t % Bsteps + 1) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
    have hdiv_eq : (t + 1) / Bsteps = t / Bsteps := by
      have h1 := Nat.div_add_mod (t + 1) Bsteps
      have h2 := Nat.div_add_mod t Bsteps
      have hmul : Bsteps * ((t + 1) / Bsteps) = Bsteps * (t / Bsteps) := by omega
      exact Nat.eq_of_mul_eq_mul_left hBsteps_pos hmul
    exact ⟨hmod_t, hdiv_eq⟩
  -- Main invariant for `t < totalT`:
  -- `run U ψ₀ X t = beforeQuery (t % Bsteps) (blkStage X ⟨t / Bsteps, _⟩ (t % Bsteps))`.
  have hinv (X : BitString (n * m)) (hprom : parityOrPromise n m X) :
      ∀ (t : ℕ) (ht : t < totalT),
        run U ψ₀ X t =
          beforeQuery (t % Bsteps)
            (blkStage X ⟨t / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht⟩ (t % Bsteps)) := by
    intro t ht
    induction t with
    | zero =>
      simp only [run, U, ↓reduceIte, Nat.zero_div, Nat.zero_mod, blkStage, Nat.zero_le,
        Function.iterate_zero_apply, hacc_zero]
      rfl
    | succ t ih =>
      have ht_lt : t < totalT := by omega
      have hprev := ih ht_lt
      rw [run, hprev]
      simp only [U, Nat.succ_ne_zero, ht, ↓reduceIte]
      by_cases hmod : (t + 1) % Bsteps = 0
      · -- Crossing block boundary from block `j = t / Bsteps` to `j + 1`.
        obtain ⟨ht_mod, hdiv⟩ := hmod_succ_zero t hmod
        have hj_lt : t / Bsteps + 1 < n := by
          rw [← hdiv]
          exact (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht
        simp only [hmod, ↓reduceIte, LinearIsometry.coe_comp, Function.comp_apply]
        congr 1
        rw [← ht_mod, hinner_step X hprom
          ⟨t / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht_lt⟩
          (Nat.mod_lt t hBsteps_pos)]
        have hfin : blkStage X ⟨t / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht_lt⟩
            (t % Bsteps + 1) = embedBlk ⟨t / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht_lt⟩
              (accUpTo X (t / Bsteps + 1)) ψu := by
          have hstep_eq : t % Bsteps + 1 = Bsteps := by omega
          rw [hstep_eq]
          simp only [blkStage, show ¬Bsteps ≤ k by omega, ↓reduceIte,
            show Bsteps - k - 1 = k by omega, hblk_uncompute]
        rw [hfin, hshift_embed _ hj_lt]
        have hstage0 : blkStage X ⟨(t + 1) / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht⟩ 0 =
            embedBlk ⟨t / Bsteps + 1, hj_lt⟩ (accUpTo X (t / Bsteps + 1)) ψu := by
          simp only [blkStage, Nat.zero_le, ↓reduceIte, Function.iterate_zero_apply, hdiv]
        exact hstage0.symm
      · -- Staying within the same block `j = t / Bsteps`.
        obtain ⟨ht_mod, hdiv⟩ := hmod_succ_ne t hmod
        simp only [hmod, ↓reduceIte, LinearIsometry.coe_comp, Function.comp_apply]
        rw [ht_mod, Nat.add_sub_cancel]
        congr 1
        have hstep := hinner_step X hprom
          ⟨t / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr ht_lt⟩ (Nat.mod_lt t hBsteps_pos)
        rw [hstep]
        congr 1
        exact Fin.ext hdiv.symm
  -- Accepting set: parity accumulator `acc = true`.
  let S_acc : Finset (Fin (n * m) × Bool × Bool) := univ.filter fun p => p.2.2 = true
  refine quantumQuerySolvesWithBias_of_measureProb (by norm_num) U hψ₀_norm S_acc
    (fun X hprom hf => ?_) (fun X hprom hf => ?_)
  all_goals
    have hfinal : run U ψ₀ X totalT = embedBlk ⟨n - 1, by omega⟩ (parityOrFun n m X) ψu := by
      cases hT : totalT with
      | zero => omega
      | succ T' =>
        rw [run]
        have hprev := hinv X hprom T' (by omega)
        rw [hprev]
        simp only [U, hT, Nat.succ_ne_zero, lt_self_iff_false, ↓reduceIte]
        have hdiv_eq : (T' + 1) % Bsteps = 0 := by rw [← hT]; exact Nat.mul_mod_left n Bsteps
        have hT'_mod : T' % Bsteps = Bsteps - 1 := (hmod_succ_zero T' hdiv_eq).1
        have hT'_div : T' / Bsteps = n - 1 := by
          have h1 := Nat.div_add_mod T' Bsteps
          have h2 : T' + 1 = n * Bsteps := hT.symm
          have h3 : Bsteps * (T' / Bsteps) + (Bsteps - 1) + 1 = Bsteps * n := by
            rw [← hT'_mod, h1, h2, mul_comm]
          have h4 : Bsteps * (T' / Bsteps + 1) = Bsteps * n := by rw [mul_add, mul_one]; omega
          have h5 := Nat.eq_of_mul_eq_mul_left hBsteps_pos h4
          omega
        rw [← hT'_mod, hinner_step X hprom
          ⟨T' / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr (by omega)⟩
          (Nat.mod_lt T' hBsteps_pos)]
        have hstep_eq : T' % Bsteps + 1 = Bsteps := by omega
        rw [hstep_eq]
        simp only [blkStage, show ¬Bsteps ≤ k by omega, ↓reduceIte,
          show Bsteps - k - 1 = k by omega, hblk_uncompute]
        have hfin_idx : (⟨T' / Bsteps, (Nat.div_lt_iff_lt_mul hBsteps_pos).mpr (by omega)⟩ :
            Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hT'_div
        have hacc_eq : accUpTo X (T' / Bsteps + 1) = parityOrFun n m X := by
          rw [hT'_div, Nat.sub_add_cancel hn, hacc_n]
        rw [hacc_eq, hfin_idx]
    have hprob_val : measureProb (embedBlk ⟨n - 1, by omega⟩ (parityOrFun n m X) ψu) S_acc =
        if parityOrFun n m X = true then 1 else 0 := by
      rw [measureProb, sum_filter, Fintype.sum_prod_type, ← Equiv.sum_comp finProdFinEquiv]
      simp only [Fintype.sum_prod_type]
      rw [sum_eq_single ⟨n - 1, by omega⟩]
      · simp only [embedBlk, Equiv.symm_apply_apply, true_and]
        cases parityOrFun n m X
        · refine sum_eq_zero fun i _ => sum_eq_zero fun b _ => ?_
          simp
        · have h1 : ∑ i : Fin m, ∑ b : Bool, ∑ a : Bool,
                (if a = true then ‖if a = true then ψu.ofLp (i, b) else 0‖ ^ 2 else 0) =
              ‖ψu‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
            simp
          simpa using h1.trans (by rw [hψu_norm, one_pow])
      · intro t _ ht
        refine sum_eq_zero fun i _ => sum_eq_zero fun b _ => sum_eq_zero fun a _ => ?_
        simp [embedBlk, ht]
      · intro habs; exact absurd (mem_univ (⟨n - 1, by omega⟩ : Fin n)) habs
    rw [hfinal, hprob_val, hf]
    norm_num

/-- **Lemma 3 (`lem:parity_or`)**: For every `n ≥ 1`, `m ≥ 1`, and constant bias `0 < ε ≤ 1 / 2`,
the bounded-error quantum query complexity of `PARITY_n ∘ OR_m` satisfies
`ε² · n √m / 2 ≤ Q_ε(PARITY_n ∘ OR_m) ≤ 5 · n √m`, i.e., `Q(PARITY_n ∘ OR_m) = Θ(n √m)`. -/
theorem boundedQuantumQueryComplexity_parityOr_theta {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ 2 * (n : ℝ) * Real.sqrt m / 2 ≤
      boundedQuantumQueryComplexity (parityOrPromise n m) (parityOrFun n m) ε ∧
    (boundedQuantumQueryComplexity (parityOrPromise n m) (parityOrFun n m) ε : ℝ) ≤
      5 * (n : ℝ) * Real.sqrt m := by
  have hup : QuantumQuerySolvesWithBias (parityOrPromise n m) (parityOrFun n m)
      (n * (2 * exactGroverSteps m + 1)) ε := by
    obtain ⟨W, hW, U, ψ₀, S_acc, hψ₀, _, h1, h0⟩ :=
      exists_measureProb_of_quantumQuerySolvesWithBias (parityOr_bounded_upper_bound hn hm)
    exact quantumQuerySolvesWithBias_of_measureProb hε0 U hψ₀ S_acc
      (fun x hx hf => by linarith [h1 x hx hf])
      (fun x hx hf => by linarith [h0 x hx hf])
  have hlb_nat : ⌈ε ^ 2 * (n : ℝ) * Real.sqrt m / 2⌉₊ ≤
      boundedQuantumQueryComplexity (parityOrPromise n m) (parityOrFun n m) ε :=
    le_boundedQuantumQueryComplexity ⟨_, hup⟩ fun T hT =>
      Nat.ceil_le.mpr (parityOr_bounded_lower_bound hε1 hT)
  refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast hlb_nat), ?_⟩
  have hle : boundedQuantumQueryComplexity (parityOrPromise n m) (parityOrFun n m) ε ≤
      n * (2 * exactGroverSteps m + 1) := boundedQuantumQueryComplexity_le hup
  have hcast : (boundedQuantumQueryComplexity (parityOrPromise n m) (parityOrFun n m) ε : ℝ) ≤
      (n : ℝ) * (2 * exactGroverSteps m + 1 : ℝ) := by exact_mod_cast hle
  have hstep := two_mul_exactGroverSteps_add_one_le hm
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Papers.arxiv_2601_16697
