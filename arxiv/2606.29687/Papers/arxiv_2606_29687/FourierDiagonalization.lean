module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29687.HeisenbergFlow
public import Papers.arxiv_2606_29687.TrigPolyQuadrature

import Mathlib.Tactic.LinearCombination

/-!
# Fourier Block-Diagonalization and Exact Mode Decomposition for the Ring of Disagrees

This module establishes the discrete antiperiodic Fourier block-diagonalization of the
$2N \times 2N$ Heisenberg Majorana flow for the Ring of Disagrees, identifies the $2 \times 2$
decoupled momentum blocks with the $\mathrm{SU}(2)$ Bloch-sphere dynamics, and proves the exact
$p$-mode energy decomposition formula and universal lower bound
$\varepsilon^{\mathrm{res}}_p \ge 1/(2p+2)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.29687».modeResidual_neg_angles`,
  `Papers.«arxiv-2606.29687».modeResidual_neg_left`: angle-negation reflection symmetries of the
  per-mode residual energy.
- `Papers.«arxiv-2606.29687».antiperiodicMom`,
  `Papers.«arxiv-2606.29687».fourierTransformMat`: antiperiodic Fourier unitary matrix $U_N$ at
  momenta $\theta_q = (2q + 1)\pi / N$.
- `Papers.«arxiv-2606.29687».blockDiagMat`, `Papers.«arxiv-2606.29687».omegaBlock`,
  `Papers.«arxiv-2606.29687».costBlock`, `Papers.«arxiv-2606.29687».heisenbergBlock`,
  `Papers.«arxiv-2606.29687».blochMat`: $2 \times 2$ block-diagonal algebra and Bloch-matrix
  embedding.
- `Papers.«arxiv-2606.29687».qaoaEnergy_eq_sum_modeResidual`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_eq_avg_modeResidual`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_eq_decomp`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_lower_bound`,
  `Papers.«arxiv-2606.29687».ringResidualEnergy_eq_opt_of_modeResidual_zero`: exact mode
  decomposition, $p$-mode quadrature reduction, and lower bound for $2p + 2 \le N$.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:review}`, `\label{eq:decomp}`, `\label{eq:mvec}`, `\label{sec:symmetry}`,
    `\label{eq:qaoa-ring-ratio}`: `fourierTransformMat`, `heisenbergBlock`, `blochMat`,
    `qaoaEnergy_eq_sum_modeResidual`, `ringResidualEnergy_eq_decomp`,
    `ringResidualEnergy_lower_bound`.

-/

public section

namespace Papers.arxiv_2606_29687

open Matrix Complex
open scoped ComplexConjugate BigOperators

section ReflectionSymmetry

private def reflectYOnly (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 (v 0) (-v 1) (v 2)

private lemma reflectYOnly_zHat : reflectYOnly zHat = zHat := by
  ext i; fin_cases i <;> simp [reflectYOnly]

private lemma reflectYOnly_costAxis (k : ℝ) : reflectYOnly (costAxis k) = costAxis k := by
  ext i; fin_cases i <;> simp [reflectYOnly]

private lemma reflectYOnly_dot (u v : Fin 3 → ℝ) :
    reflectYOnly u ⬝ᵥ reflectYOnly v = u ⬝ᵥ v := by
  simp [reflectYOnly, dotProduct, Fin.sum_univ_three]

private lemma reflectYOnly_cross (u v : Fin 3 → ℝ) :
    reflectYOnly (u ⨯₃ v) = -(reflectYOnly u ⨯₃ reflectYOnly v) := by
  ext i; fin_cases i <;> simp [reflectYOnly, cross_apply] <;> ring

private lemma reflectYOnly_rodrigues (n v : Fin 3 → ℝ) (θ : ℝ) :
    rodriguesMat (reflectYOnly n) (-θ) *ᵥ reflectYOnly v =
      reflectYOnly (rodriguesMat n θ *ᵥ v) := by
  rw [rodriguesMat_mulVec, rodriguesMat_mulVec, reflectYOnly_dot]
  have hcross : reflectYOnly n ⨯₃ reflectYOnly v = -reflectYOnly (n ⨯₃ v) := by
    rw [reflectYOnly_cross, neg_neg]
  rw [hcross]
  ext i; fin_cases i <;> simp [reflectYOnly]; ring

private lemma blochMagnetization_neg_angles (k : ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      blochMagnetization k (-γ) (-β) = reflectYOnly (blochMagnetization k γ β)
  | 0, _, _ => by
      rw [blochMagnetization_zero_depth, blochMagnetization_zero_depth, reflectYOnly_zHat]
  | p + 1, γ, β => by
      rw [blochMagnetization_succ, blochMagnetization_succ]
      have hcast_g : ((-γ) ∘ Fin.castSucc) = -(γ ∘ Fin.castSucc) := rfl
      have hcast_b : ((-β) ∘ Fin.castSucc) = -(β ∘ Fin.castSucc) := rfl
      rw [hcast_g, hcast_b, blochMagnetization_neg_angles k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)]
      have hg : 4 * (-γ) (Fin.last p) = -(4 * γ (Fin.last p)) := by simp [mul_neg]
      have hb : 4 * (-β) (Fin.last p) = -(4 * β (Fin.last p)) := by simp [mul_neg]
      rw [hg, hb]
      nth_rw 1 [← reflectYOnly_costAxis k]; rw [reflectYOnly_rodrigues]
      nth_rw 1 [← reflectYOnly_zHat]; rw [reflectYOnly_rodrigues]

/-- Negating all QAOA angles $(\gamma, \beta)$ leaves `modeResidual` invariant. -/
theorem modeResidual_neg_angles (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual k (-γ) (-β) = modeResidual k γ β := by
  rw [modeResidual_def, modeResidual_def, blochMagnetization_neg_angles]
  nth_rw 1 [← reflectYOnly_costAxis k]; rw [reflectYOnly_dot]

/-- Negating $\gamma$ in `modeResidual` is equivalent to negating $\beta$. -/
theorem modeResidual_neg_left (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual k (-γ) β = modeResidual k γ (-β) := by
  simpa using (modeResidual_neg_angles k (-γ) β).symm

end ReflectionSymmetry

section AntiperiodicFourier

/-- Antiperiodic momentum $\theta_q = (2q + 1)\pi / N$ for mode index $q \in \mathrm{Fin}(N)$. -/
noncomputable def antiperiodicMom (N : ℕ) (q : Fin N) : ℝ :=
  (2 * (q : ℝ) + 1) * Real.pi / N

lemma antiperiodicMom_def (N : ℕ) (q : Fin N) :
    antiperiodicMom N q = (2 * (q : ℝ) + 1) * Real.pi / N := by
  rfl

/-- Antiperiodic discrete Fourier transform matrix $U_N \in M_{2N}(\mathbb{C})$. -/
noncomputable def fourierTransformMat (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun α μ ↦
    if α.val % 2 = μ.val % 2 then
      (1 / Real.sqrt N : ℂ) *
        Complex.exp (Complex.I * ((α.val / 2 : ℕ) : ℝ) *
          antiperiodicMom N ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
    else 0

lemma fourierTransformMat_apply (N : ℕ) (α μ : Fin (2 * N)) :
    fourierTransformMat N α μ =
      if α.val % 2 = μ.val % 2 then
        (1 / Real.sqrt N : ℂ) *
          Complex.exp (Complex.I * ((α.val / 2 : ℕ) : ℝ) *
            antiperiodicMom N ⟨μ.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
      else 0 := by
  rfl

private def siteParityEquiv (N : ℕ) : Fin N × Fin 2 ≃ Fin (2 * N) where
  toFun ja := ⟨2 * ja.1.val + ja.2.val, by omega⟩
  invFun α :=
    (⟨α.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨α.val % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv ja := by ext <;> dsimp <;> omega
  right_inv α := by ext; dsimp; omega

private lemma siteParityEquiv_apply (N : ℕ) (j : Fin N) (a : Fin 2) :
    (siteParityEquiv N (j, a)).val = 2 * j.val + a.val :=
  rfl

private lemma fourierTransformMat_siteParity (N : ℕ) (j q : Fin N) (a b : Fin 2) :
    fourierTransformMat N (siteParityEquiv N (j, a)) (siteParityEquiv N (q, b)) =
      if a = b then
        (1 / Real.sqrt N : ℂ) * Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q)
      else 0 := by
  rw [fourierTransformMat_apply]
  have ha : (siteParityEquiv N (j, a)).val % 2 = a.val := by
    simp only [siteParityEquiv_apply]; omega
  have hb : (siteParityEquiv N (q, b)).val % 2 = b.val := by
    simp only [siteParityEquiv_apply]; omega
  have hj : (siteParityEquiv N (j, a)).val / 2 = j.val := by
    simp only [siteParityEquiv_apply]; omega
  have hq : (⟨(siteParityEquiv N (q, b)).val / 2,
      Nat.div_lt_of_lt_mul (by omega)⟩ : Fin N) = q := by
    ext; simp only [siteParityEquiv_apply]; omega
  simp only [ha, hb, hj, hq]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.val ≠ b.val := fun hv ↦ hab (Fin.ext hv)
    simp [hab, hne]

private lemma star_fourierTransformMat_entry (N : ℕ) (j q : Fin N) :
    starRingEnd ℂ ((1 / Real.sqrt N : ℂ) *
        Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q)) =
      (1 / Real.sqrt N : ℂ) *
        Complex.exp (-Complex.I * (j : ℝ) * antiperiodicMom N q) := by
  rw [map_mul, map_div₀, map_one, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_I]

private lemma exp_I_nat_mul_antiperiodicMom (N : ℕ) (hN : 0 < N) (q : Fin N) :
    Complex.exp (Complex.I * (N : ℝ) * antiperiodicMom N q) = -1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : Complex.I * (N : ℝ) * antiperiodicMom N q =
      ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    rw [antiperiodicMom_def]; push_cast; field_simp [hN0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

/-- Columns of `fourierTransformMat N` are orthonormal for $0 < N$: $U_N^* U_N = I$. -/
theorem fourierTransformMat_conjTranspose_mul_self {N : ℕ} (hN : 0 < N) :
    (fourierTransformMat N)ᴴ * fourierTransformMat N = 1 := by
  ext μ ν
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective μ
  obtain ⟨⟨q', b'⟩, rfl⟩ := (siteParityEquiv N).surjective ν
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ α : Fin (2 * N),
        (fourierTransformMat N)ᴴ (siteParityEquiv N (q, b)) α *
          fourierTransformMat N α (siteParityEquiv N (q', b'))) =
      ∑ p : Fin N × Fin 2,
        star (fourierTransformMat N (siteParityEquiv N p) (siteParityEquiv N (q, b))) *
          fourierTransformMat N (siteParityEquiv N p) (siteParityEquiv N (q', b')) :=
    Fintype.sum_equiv (siteParityEquiv N).symm _ _ fun α ↦ by
      simp [Matrix.conjTranspose_apply, (siteParityEquiv N).apply_symm_apply]
  rw [hsum, Fintype.sum_prod_type]
  by_cases hbb' : b = b'
  · subst hbb'
    have hinner : ∀ j : Fin N,
        (∑ a : Fin 2,
          star (fourierTransformMat N (siteParityEquiv N (j, a)) (siteParityEquiv N (q, b))) *
            fourierTransformMat N (siteParityEquiv N (j, a)) (siteParityEquiv N (q', b))) =
        (1 / (N : ℂ)) *
          Complex.exp (Complex.I * (j : ℝ) * (antiperiodicMom N q' - antiperiodicMom N q)) := by
      intro j
      rw [Finset.sum_eq_single b]
      · simp only [fourierTransformMat_siteParity, ↓reduceIte, RCLike.star_def,
          star_fourierTransformMat_entry]
        have hsqrt : (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) = (1 / (N : ℂ)) := by
          have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
            norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg N)
          rw [div_mul_div_comm, one_mul, hsq]
        have hexp :
            Complex.exp (-Complex.I * (j : ℝ) * antiperiodicMom N q) *
              Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q') =
            Complex.exp (Complex.I * (j : ℝ) * (antiperiodicMom N q' - antiperiodicMom N q)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          (1 / (Real.sqrt N : ℂ)) * Complex.exp (-Complex.I * (j : ℝ) * antiperiodicMom N q) *
              ((1 / (Real.sqrt N : ℂ)) *
                Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q'))
            = ((1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ))) *
                (Complex.exp (-Complex.I * (j : ℝ) * antiperiodicMom N q) *
                  Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q')) := by ring
          _ = (1 / (N : ℂ)) *
                Complex.exp (Complex.I * (j : ℝ) *
                  (antiperiodicMom N q' - antiperiodicMom N q)) := by rw [hsqrt, hexp]
      · intro a _ hab; simp [fourierTransformMat_siteParity, hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hinner]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    by_cases hqq' : q = q'
    · subst hqq'; simp [sub_self, hN0]
    · have hne : siteParityEquiv N (q, b) ≠ siteParityEquiv N (q', b) := fun h ↦
        hqq' (congrArg Prod.fst ((siteParityEquiv N).injective h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      set d : ℤ := (q' : ℤ) - (q : ℤ)
      set ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi * d / N))
      have hd0 : d ≠ 0 := fun hd ↦ hqq' (Fin.ext (by dsimp [d] at hd; omega))
      have hd_abs : |d| < (N : ℤ) := by
        have hq := q.isLt; have hq' := q'.isLt; dsimp [d]; exact abs_lt.mpr ⟨by omega, by omega⟩
      have hterm : ∀ j : Fin N,
          (1 / (N : ℂ)) *
            Complex.exp (Complex.I * (j : ℝ) * (antiperiodicMom N q' - antiperiodicMom N q)) =
          (1 / (N : ℂ)) * ω ^ (j : ℕ) := fun j ↦ by
        congr 1; rw [← Complex.exp_nat_mul]; congr 1
        rw [antiperiodicMom_def, antiperiodicMom_def]; dsimp [d]; push_cast; field_simp [hN0]; ring
      simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      have hω_pow : ω ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (Complex.I * (2 * Real.pi * d / N)) =
            ↑d * (2 * Real.pi * Complex.I) := by field_simp [hN0]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I d
      have hω_ne : ω ≠ 1 := by
        intro h1; rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨m, hm⟩
        have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h1' : ((d : ℂ) / N) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hm
        have hd_eq : d = m * (N : ℤ) := by
          exact_mod_cast (div_eq_iff hN0).mp (mul_right_cancel₀ hpi0 h1')
        have hm_ne : m ≠ 0 := fun hm0 ↦ hd0 (by simp [hd_eq, hm0])
        have hle : (N : ℤ) ≤ |d| := by
          rw [hd_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
          exact le_mul_of_one_le_left (Int.natCast_nonneg N) (Int.one_le_abs hm_ne)
        omega
      have hgeom : (∑ x ∈ Finset.range N, ω ^ x) * (ω - 1) = 0 := by
        rw [geom_sum_mul, hω_pow, sub_self]
      rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne), mul_zero]
  · have hne : siteParityEquiv N (q, b) ≠ siteParityEquiv N (q', b') := fun h ↦
      hbb' (congrArg Prod.snd ((siteParityEquiv N).injective h))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp [fourierTransformMat_siteParity, hbb']
    · simp [fourierTransformMat_siteParity, hab]

/-- Unitarity of `fourierTransformMat N` for $0 < N$: $U_N U_N^* = I$. -/
theorem fourierTransformMat_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    fourierTransformMat N * (fourierTransformMat N)ᴴ = 1 :=
  mul_eq_one_comm.mp (fourierTransformMat_conjTranspose_mul_self hN)

end AntiperiodicFourier

section BlockDiagonalAndBloch

/-- Block-diagonal $2N \times 2N$ complex matrix formed by placing $B_q \in M_2(\mathbb{C})$ on
each $2 \times 2$ block $q \in \mathrm{Fin}(N)$. -/
def blockDiagMat (N : ℕ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun α β ↦
    if α.val / 2 = β.val / 2 then
      B ⟨α.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        ⟨α.val % 2, Nat.mod_lt _ (by decide)⟩
        ⟨β.val % 2, Nat.mod_lt _ (by decide)⟩
    else 0

lemma blockDiagMat_apply (N : ℕ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (α β : Fin (2 * N)) :
    blockDiagMat N B α β =
      if α.val / 2 = β.val / 2 then
        B ⟨α.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨α.val % 2, Nat.mod_lt _ (by decide)⟩
          ⟨β.val % 2, Nat.mod_lt _ (by decide)⟩
      else 0 := by
  rfl

private lemma blockDiagMat_siteParity (N : ℕ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (j q : Fin N) (a b : Fin 2) :
    blockDiagMat N B (siteParityEquiv N (j, a)) (siteParityEquiv N (q, b)) =
      if j = q then B q a b else 0 := by
  rw [blockDiagMat_apply]
  have hj : (siteParityEquiv N (j, a)).val / 2 = j.val := by
    simp only [siteParityEquiv_apply]; omega
  have hq : (siteParityEquiv N (q, b)).val / 2 = q.val := by
    simp only [siteParityEquiv_apply]; omega
  have ha : (⟨(siteParityEquiv N (j, a)).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = a := by
    ext; simp only [siteParityEquiv_apply]; omega
  have hb : (⟨(siteParityEquiv N (q, b)).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b := by
    ext; simp only [siteParityEquiv_apply]; omega
  simp only [hj, hq, ha, hb]
  by_cases hjq : j = q
  · subst hjq; simp
  · have hne : j.val ≠ q.val := fun hv ↦ hjq (Fin.ext hv)
    simp [hjq, hne]

@[simp]
lemma blockDiagMat_one (N : ℕ) : blockDiagMat N (fun _ ↦ 1) = 1 := by
  ext α β
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective β
  rw [blockDiagMat_siteParity, Matrix.one_apply]
  by_cases hjq : j = q
  · subst hjq; by_cases hab : a = b
    · subst hab; simp
    · have hne : siteParityEquiv N (j, a) ≠ siteParityEquiv N (j, b) := fun h ↦
        hab (congrArg Prod.snd ((siteParityEquiv N).injective h))
      simp [hab, hne]
  · have hne : siteParityEquiv N (j, a) ≠ siteParityEquiv N (q, b) := fun h ↦
      hjq (congrArg Prod.fst ((siteParityEquiv N).injective h))
    simp [hjq, hne]

@[simp]
lemma blockDiagMat_add (N : ℕ) (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat N (fun q ↦ A q + B q) = blockDiagMat N A + blockDiagMat N B := by
  ext α β
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective β
  simp only [Matrix.add_apply, blockDiagMat_siteParity]; split_ifs <;> simp

@[simp]
lemma blockDiagMat_sub (N : ℕ) (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat N (fun q ↦ A q - B q) = blockDiagMat N A - blockDiagMat N B := by
  ext α β
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective β
  simp only [Matrix.sub_apply, blockDiagMat_siteParity]; split_ifs <;> simp

@[simp]
lemma blockDiagMat_smul (N : ℕ) (c : ℂ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat N (fun q ↦ c • B q) = c • blockDiagMat N B := by
  ext α β
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective β
  simp only [Matrix.smul_apply, smul_eq_mul, blockDiagMat_siteParity]; split_ifs <;> simp

lemma blockDiagMat_mul (N : ℕ) (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat N (fun q ↦ A q * B q) = blockDiagMat N A * blockDiagMat N B := by
  ext α γ
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨k, c⟩, rfl⟩ := (siteParityEquiv N).surjective γ
  rw [blockDiagMat_siteParity]
  conv_rhs => rw [Matrix.mul_apply]
  have hsum : (∑ β : Fin (2 * N),
        blockDiagMat N A (siteParityEquiv N (j, a)) β *
          blockDiagMat N B β (siteParityEquiv N (k, c))) =
      ∑ p : Fin N × Fin 2,
        blockDiagMat N A (siteParityEquiv N (j, a)) (siteParityEquiv N p) *
          blockDiagMat N B (siteParityEquiv N p) (siteParityEquiv N (k, c)) :=
    Fintype.sum_equiv (siteParityEquiv N).symm _ _ fun β ↦ by
      simp [(siteParityEquiv N).apply_symm_apply]
  rw [hsum, Fintype.sum_prod_type]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · simp [blockDiagMat_siteParity]
    · intro l _ hlj; simp [blockDiagMat_siteParity, hlj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), eq_comm]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hjl : j = l
    · subst hjl; simp [blockDiagMat_siteParity, hjk]
    · simp [blockDiagMat_siteParity, hjl]

@[simp]
lemma blockDiagMat_conjTranspose (N : ℕ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagMat N B)ᴴ = blockDiagMat N (fun q ↦ (B q)ᴴ) := by
  ext α β
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective β
  simp only [Matrix.conjTranspose_apply, blockDiagMat_siteParity]
  by_cases hjq : j = q
  · subst hjq; simp
  · simp [hjq, Ne.symm hjq]

@[simp]
lemma trace_blockDiagMat (N : ℕ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (blockDiagMat N B) = ∑ q : Fin N, Matrix.trace (B q) := by
  change ∑ α : Fin (2 * N), blockDiagMat N B α α = ∑ q : Fin N, ∑ a : Fin 2, B q a a
  have hsum : (∑ α : Fin (2 * N), blockDiagMat N B α α) =
      ∑ p : Fin N × Fin 2, blockDiagMat N B (siteParityEquiv N p) (siteParityEquiv N p) :=
    Fintype.sum_equiv (siteParityEquiv N).symm _ _ fun α ↦ by
      simp [(siteParityEquiv N).apply_symm_apply]
  rw [hsum, Fintype.sum_prod_type]
  simp [blockDiagMat_siteParity]

/-- Symplectic $2 \times 2$ block for the initial covariance matrix $\Omega_0$. -/
def omegaBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 0 1 (-1) 0

lemma omegaBlock_def : omegaBlock = mat2 0 1 (-1) 0 := by rfl

/-- Skew-Hermitian $2 \times 2$ block for the ring cost matrix $C_N$ at momentum $\theta$. -/
noncomputable def costBlock (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 0 (Complex.exp (-Complex.I * θ)) (-Complex.exp (Complex.I * θ)) 0

lemma costBlock_def (θ : ℝ) :
    costBlock θ = mat2 0 (Complex.exp (-Complex.I * θ)) (-Complex.exp (Complex.I * θ)) 0 := by
  rfl

private lemma mul_blockDiagMat_entry (N : ℕ) (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (j q : Fin N) (a b : Fin 2) :
    (fourierTransformMat N * blockDiagMat N B) (siteParityEquiv N (j, a))
        (siteParityEquiv N (q, b)) =
      (1 / Real.sqrt N : ℂ) * Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q) *
        B q a b := by
  rw [Matrix.mul_apply]
  have hsum : (∑ γ : Fin (2 * N),
        fourierTransformMat N (siteParityEquiv N (j, a)) γ *
          blockDiagMat N B γ (siteParityEquiv N (q, b))) =
      ∑ p : Fin N × Fin 2,
        fourierTransformMat N (siteParityEquiv N (j, a)) (siteParityEquiv N p) *
          blockDiagMat N B (siteParityEquiv N p) (siteParityEquiv N (q, b)) :=
    Fintype.sum_equiv (siteParityEquiv N).symm _ _ fun γ ↦ by
      simp [(siteParityEquiv N).apply_symm_apply]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · simp [fourierTransformMat_siteParity, blockDiagMat_siteParity]
    · intro c _ hca; simp [fourierTransformMat_siteParity, Ne.symm hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro l _ hlq
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [blockDiagMat_siteParity, hlq]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- Fourier diagonalization of the initial covariance matrix $\Omega_0$. -/
theorem initCovMat_map_mul_fourierTransformMat (N : ℕ) :
    (initCovMat N).map Complex.ofReal * fourierTransformMat N =
      fourierTransformMat N * blockDiagMat N (fun _ ↦ omegaBlock) := by
  ext α μ
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective μ
  rw [mul_blockDiagMat_entry, Matrix.mul_apply]
  have hsum : (∑ γ : Fin (2 * N),
        ((initCovMat N).map Complex.ofReal) (siteParityEquiv N (j, a)) γ *
          fourierTransformMat N γ (siteParityEquiv N (q, b))) =
      ∑ p : Fin N × Fin 2,
        ((initCovMat N).map Complex.ofReal) (siteParityEquiv N (j, a)) (siteParityEquiv N p) *
          fourierTransformMat N (siteParityEquiv N p) (siteParityEquiv N (q, b)) :=
    Fintype.sum_equiv (siteParityEquiv N).symm _ _ fun γ ↦ by
      simp [(siteParityEquiv N).apply_symm_apply]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · fin_cases a <;> fin_cases b <;>
      simp [Matrix.map_apply, initCovMat_apply, siteParityEquiv_apply,
        fourierTransformMat_siteParity, omegaBlock_def]
  · intro l _ hlj
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : j.val ≠ l.val := fun hv ↦ hlj.symm (Fin.ext hv)
    have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases ha01 with rfl | rfl <;> rcases hc01 with rfl | rfl
    · have heven : ∀ x y : ℕ, 2 * x ≠ 2 * y + 1 := fun x y ↦ by omega
      simp [Matrix.map_apply, initCovMat_apply, siteParityEquiv_apply, heven j l, heven l j]
    · simp [Matrix.map_apply, initCovMat_apply, siteParityEquiv_apply, hne.symm]
    · simp [Matrix.map_apply, initCovMat_apply, siteParityEquiv_apply, hne]
    · simp [Matrix.map_apply, initCovMat_apply, siteParityEquiv_apply]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma costSkewMat_row_zero {N : ℕ} (hN : 2 ≤ N) (j l : Fin N) (c : Fin 2) :
    costSkewMat N (siteParityEquiv N (j, 0)) (siteParityEquiv N (l, c)) =
      if l = prevSite N j ∧ c = 1 then (if j.val = 0 then -1 else 1) else 0 := by
  have hj := j.isLt; have hl := l.isLt
  have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc01 with rfl | rfl
  · have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp only [costSkewMat_apply, siteParityEquiv_apply, h01, and_false, ↓reduceIte,
      Fin.val_zero, add_zero]
    split_ifs <;> first | rfl | (exfalso; omega)
  · by_cases hj0 : j.val = 0
    · have hpv : (prevSite N j).val = N - 1 := by
        rw [prevSite_val, hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlj : l = prevSite N j
      · have hlhs : 2 * j.val = 0 ∧ 2 * (prevSite N j).val + 1 = 2 * N - 1 :=
          ⟨by omega, by omega⟩
        simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, hj0, Fin.val_zero, add_zero,
          Fin.val_one, hlhs, or_true, ↓reduceIte, and_true]
      · have hlv : l.val ≠ N - 1 := fun h ↦ hlj (Fin.ext (h.trans hpv.symm))
        simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, ↓reduceIte, and_true,
          Fin.val_zero, Fin.val_one, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
    · have hpv : (prevSite N j).val = j.val - 1 := by
        rw [prevSite_val, show j.val + (N - 1) = N + (j.val - 1) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      by_cases hlj : l = prevSite N j
      · simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, hj0, hpv, ↓reduceIte, and_true,
          Fin.val_zero, Fin.val_one, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      · have hlv : l.val ≠ j.val - 1 := fun h ↦ hlj (Fin.ext (h.trans hpv.symm))
        simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, ↓reduceIte, and_true,
          Fin.val_zero, Fin.val_one, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)

private lemma costSkewMat_row_one {N : ℕ} (hN : 2 ≤ N) (j l : Fin N) (c : Fin 2) :
    costSkewMat N (siteParityEquiv N (j, 1)) (siteParityEquiv N (l, c)) =
      if l = nextSite N j ∧ c = 0 then (if j.val + 1 < N then -1 else 1) else 0 := by
  have hj := j.isLt; have hl := l.isLt
  have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc01 with rfl | rfl
  · by_cases hjl : j.val + 1 < N
    · have hnv : (nextSite N j).val = j.val + 1 := by
        rw [nextSite_val]; exact Nat.mod_eq_of_lt hjl
      by_cases hlj : l = nextSite N j
      · simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, hjl, hnv, ↓reduceIte, and_true,
          Fin.val_zero, Fin.val_one, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      · have hlv : l.val ≠ j.val + 1 := fun h ↦ hlj (Fin.ext (h.trans hnv.symm))
        simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, ↓reduceIte, and_true,
          Fin.val_zero, Fin.val_one, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
    · have hnv : (nextSite N j).val = 0 := by
        rw [nextSite_val, show j.val + 1 = N by omega, Nat.mod_self]
      by_cases hlj : l = nextSite N j
      · have h1 : 2 * j.val + 1 = 2 * N - 1 := by omega
        simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, hjl, Fin.val_zero, add_zero,
          Fin.val_one, hnv, h1, mul_zero, eq_self, and_self, or_true, ↓reduceIte]
        rw [ite_eq_right_iff]; intro h; exfalso; omega
      · have hlv : l.val ≠ 0 := fun h ↦ hlj (Fin.ext (h.trans hnv.symm))
        simp only [costSkewMat_apply, siteParityEquiv_apply, hlj, ↓reduceIte, and_true,
          Fin.val_zero, Fin.val_one, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
  · have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    have hv1 : ((1 : Fin 2) : ℕ) = 1 := by decide
    simp only [costSkewMat_apply, siteParityEquiv_apply, h10, and_false, ↓reduceIte, hv1]
    have hA : ∀ x y : ℕ, ¬ ((2 * x + 1) % 2 = 1 ∧ 2 * x + 1 + 1 < 2 * N ∧
        2 * y + 1 = 2 * x + 1 + 1) := fun x y ↦ by omega
    have hB : ∀ x y : ℕ, ¬ (2 * x + 1 = 0 ∧ 2 * y + 1 = 2 * N - 1) := fun x y ↦ by omega
    simp only [hA, hB, or_self, ↓reduceIte]

/-- Fourier diagonalization of the Ring of Disagrees cost skew matrix $C_N$ for $N \ge 2$. -/
theorem costSkewMat_map_mul_fourierTransformMat {N : ℕ} (hN : 2 ≤ N) :
    (costSkewMat N).map Complex.ofReal * fourierTransformMat N =
      fourierTransformMat N * blockDiagMat N (fun q ↦ costBlock (antiperiodicMom N q)) := by
  ext α μ
  obtain ⟨⟨j, a⟩, rfl⟩ := (siteParityEquiv N).surjective α
  obtain ⟨⟨q, b⟩, rfl⟩ := (siteParityEquiv N).surjective μ
  rw [mul_blockDiagMat_entry, Matrix.mul_apply]
  have hsum : (∑ γ : Fin (2 * N),
        ((costSkewMat N).map Complex.ofReal) (siteParityEquiv N (j, a)) γ *
          fourierTransformMat N γ (siteParityEquiv N (q, b))) =
      ∑ p : Fin N × Fin 2,
        ((costSkewMat N).map Complex.ofReal) (siteParityEquiv N (j, a)) (siteParityEquiv N p) *
          fourierTransformMat N (siteParityEquiv N p) (siteParityEquiv N (q, b)) :=
    Fintype.sum_equiv (siteParityEquiv N).symm _ _ fun γ ↦ by
      simp [(siteParityEquiv N).apply_symm_apply]
  rw [hsum, Fintype.sum_prod_type]
  have h0N : 0 < N := by omega
  have hexpN := exp_I_nat_mul_antiperiodicMom N h0N q
  have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb01 : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rcases ha01 with rfl | rfl
  · rw [Finset.sum_eq_single (prevSite N j)]
    · simp only [Fin.sum_univ_two, Matrix.map_apply, costSkewMat_row_zero hN, ↓reduceIte,
        h01, and_false, and_true, fourierTransformMat_siteParity, costBlock_def]
      rcases hb01 with rfl | rfl
      · simp [h10]
      · simp only [↓reduceIte, h01, Complex.ofReal_zero, zero_mul, zero_add, mat2_01]
        by_cases hj0 : j.val = 0
        · have hp : (prevSite N j).val = N - 1 := by
            rw [prevSite_val, hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            simp [Nat.cast_sub (by omega : 1 ≤ N)]
          have harg : Complex.I * ((prevSite N j : ℕ) : ℝ) * antiperiodicMom N q =
              Complex.I * (N : ℝ) * antiperiodicMom N q +
                (-Complex.I * antiperiodicMom N q) := by
            rw [hp, hN1]; push_cast; ring
          have hexpj0 : Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q) = 1 := by
            simp [hj0]
          rw [hexpj0, mul_one]
          simp only [hj0, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
          rw [harg, Complex.exp_add, hexpN]; ring
        · have hp : (prevSite N j).val = j.val - 1 := by
            rw [prevSite_val]
            have hlt : j.val + (N - 1) = N + (j.val - 1) := by omega
            rw [hlt, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
          have hjcast : ((j.val - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            simp [Nat.cast_sub (by omega : 1 ≤ j.val)]
          have harg : Complex.I * ((prevSite N j : ℕ) : ℝ) * antiperiodicMom N q =
              Complex.I * (j : ℝ) * antiperiodicMom N q + (-Complex.I * antiperiodicMom N q) := by
            rw [hp, hjcast]; push_cast; ring
          simp only [hj0, ↓reduceIte, Complex.ofReal_one, one_mul]
          rw [harg, Complex.exp_add]; ring
    · intro l _ hl
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Matrix.map_apply, costSkewMat_row_zero hN, hl]
    · intro hl; exact absurd (Finset.mem_univ _) hl
  · rw [Finset.sum_eq_single (nextSite N j)]
    · simp only [Fin.sum_univ_two, Matrix.map_apply, costSkewMat_row_one hN, ↓reduceIte,
        h10, and_false, and_true, fourierTransformMat_siteParity, costBlock_def]
      rcases hb01 with rfl | rfl
      · simp only [↓reduceIte, h10, Complex.ofReal_zero, zero_mul, add_zero, mat2_10]
        by_cases hjl : j.val + 1 < N
        · have hn : (nextSite N j).val = j.val + 1 := by
            rw [nextSite_val]; exact Nat.mod_eq_of_lt hjl
          have harg : Complex.I * ((nextSite N j : ℕ) : ℝ) * antiperiodicMom N q =
              Complex.I * (j : ℝ) * antiperiodicMom N q + Complex.I * antiperiodicMom N q := by
            rw [hn]; push_cast; ring
          simp only [hjl, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
          rw [harg, Complex.exp_add]; ring
        · have hj_last : j.val = N - 1 := by have hj := j.isLt; omega
          have hn : (nextSite N j).val = 0 := by
            rw [nextSite_val, hj_last, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]
          have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            simp [Nat.cast_sub (by omega : 1 ≤ N)]
          have harg : Complex.I * (N : ℝ) * antiperiodicMom N q =
              Complex.I * (j : ℝ) * antiperiodicMom N q + Complex.I * antiperiodicMom N q := by
            rw [hj_last, hN1]; push_cast; ring
          have hexp0 : Complex.exp (Complex.I * ((nextSite N j : ℕ) : ℝ) * antiperiodicMom N q) =
              1 := by
            simp [hn]
          simp only [hjl, ↓reduceIte, Complex.ofReal_one, one_mul, hexp0]
          have hexp : Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q) *
              -Complex.exp (Complex.I * antiperiodicMom N q) = 1 := by
            calc
              Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q) *
                  -Complex.exp (Complex.I * antiperiodicMom N q)
                = -Complex.exp (Complex.I * (N : ℝ) * antiperiodicMom N q) := by
                    rw [harg, Complex.exp_add]; ring
              _ = 1 := by rw [hexpN]; ring
          calc
            1 / (Real.sqrt N : ℂ) * 1 = (1 / (Real.sqrt N : ℂ)) * 1 := by ring
            _ = (1 / (Real.sqrt N : ℂ)) *
                  (Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q) *
                    -Complex.exp (Complex.I * antiperiodicMom N q)) := by rw [hexp]
            _ = (1 / (Real.sqrt N : ℂ)) *
                  Complex.exp (Complex.I * (j : ℝ) * antiperiodicMom N q) *
                  -Complex.exp (Complex.I * antiperiodicMom N q) := by ring
      · simp [h01]
    · intro l _ hl
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Matrix.map_apply, costSkewMat_row_one hN, hl]
    · intro hl; exact absurd (Finset.mem_univ _) hl

/-- Single-mode $2 \times 2$ Heisenberg mixer block $M_{\mathrm{mix}}(\beta)$. -/
noncomputable def heisenbergMixerBlock (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (2 * β) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Real.sin (2 * β) : ℂ) • omegaBlock

lemma heisenbergMixerBlock_def (β : ℝ) :
    heisenbergMixerBlock β =
      (Real.cos (2 * β) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin (2 * β) : ℂ) • omegaBlock := by
  rfl

/-- Single-mode $2 \times 2$ Heisenberg cost block $M_{\mathrm{cost}}(\theta, \gamma)$. -/
noncomputable def heisenbergCostBlock (θ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (2 * γ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Real.sin (2 * γ) : ℂ) • costBlock θ

lemma heisenbergCostBlock_def (θ γ : ℝ) :
    heisenbergCostBlock θ γ =
      (Real.cos (2 * γ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Real.sin (2 * γ) : ℂ) • costBlock θ := by
  rfl

/-- Depth-$p$ single-mode $2 \times 2$ Heisenberg propagator block at momentum $\theta$. -/
noncomputable def heisenbergBlock (θ : ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
    (heisenbergMixerBlock (β (Fin.last p)) * heisenbergCostBlock θ (γ (Fin.last p))) *
      heisenbergBlock θ (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

lemma heisenbergBlock_zero (θ : ℝ) (γ β : Fin 0 → ℝ) :
    heisenbergBlock θ γ β = 1 := by
  rfl

lemma heisenbergBlock_succ (θ : ℝ) {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    heisenbergBlock θ γ β =
      (heisenbergMixerBlock (β (Fin.last p)) * heisenbergCostBlock θ (γ (Fin.last p))) *
        heisenbergBlock θ (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := by
  rfl

private lemma map_ofReal_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma map_ofReal_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_smul {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (r • A).map Complex.ofReal = (r : ℂ) • A.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_one (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal = (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma heisenbergMixerMat_map_mul_fourierTransformMat (N : ℕ) (β : ℝ) :
    (heisenbergMixerMat N β).map Complex.ofReal * fourierTransformMat N =
      fourierTransformMat N * blockDiagMat N (fun _ ↦ heisenbergMixerBlock β) := by
  rw [heisenbergMixerMat_eq, map_ofReal_add, map_ofReal_smul, map_ofReal_smul, map_ofReal_one,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    initCovMat_map_mul_fourierTransformMat]
  simp only [heisenbergMixerBlock_def, blockDiagMat_add, blockDiagMat_smul, blockDiagMat_one,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]

private lemma heisenbergCostMat_map_mul_fourierTransformMat {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) :
    (heisenbergCostMat N γ).map Complex.ofReal * fourierTransformMat N =
      fourierTransformMat N *
        blockDiagMat N (fun q ↦ heisenbergCostBlock (antiperiodicMom N q) γ) := by
  rw [heisenbergCostMat_eq hN, map_ofReal_sub, map_ofReal_smul, map_ofReal_smul, map_ofReal_one,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    costSkewMat_map_mul_fourierTransformMat hN]
  simp only [heisenbergCostBlock_def, blockDiagMat_sub, blockDiagMat_smul, blockDiagMat_one,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

private lemma heisenbergMat_map_mul_fourierTransformMat {N : ℕ} (hN : 2 ≤ N) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      (heisenbergMat N γ β).map Complex.ofReal * fourierTransformMat N =
        fourierTransformMat N * blockDiagMat N (fun q ↦ heisenbergBlock (antiperiodicMom N q) γ β)
  | 0, _, _ => by
      rw [heisenbergMat_zero, map_ofReal_one, Matrix.one_mul]; simp [heisenbergBlock_zero]
  | p + 1, γ, β => by
      rw [heisenbergMat_succ]; simp_rw [heisenbergBlock_succ]
      rw [map_ofReal_mul, map_ofReal_mul, Matrix.mul_assoc,
        heisenbergMat_map_mul_fourierTransformMat hN (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc ((heisenbergMixerMat N (β (Fin.last p))).map _),
        heisenbergCostMat_map_mul_fourierTransformMat hN (γ (Fin.last p))]
      rw [← Matrix.mul_assoc, heisenbergMixerMat_map_mul_fourierTransformMat]
      simp only [Matrix.mul_assoc, ← blockDiagMat_mul]

/-- Fourier block-diagonalization of the depth-$p$ Heisenberg transition matrix for $N \ge 2$:
$U_N^* M(\gamma, \beta) U_N = \bigoplus_{q=0}^{N-1} M_{\theta_q}(\gamma, \beta)$. -/
theorem fourierTransformMat_conjTranspose_mul_heisenbergMat {N : ℕ} (hN : 2 ≤ N)
    {p : ℕ} (γ β : Fin p → ℝ) :
    (fourierTransformMat N)ᴴ * (heisenbergMat N γ β).map Complex.ofReal *
        fourierTransformMat N =
      blockDiagMat N (fun q ↦ heisenbergBlock (antiperiodicMom N q) γ β) := by
  rw [Matrix.mul_assoc, heisenbergMat_map_mul_fourierTransformMat hN, ← Matrix.mul_assoc,
    fourierTransformMat_conjTranspose_mul_self (by omega), Matrix.one_mul]

/-- Lie-algebra embedding of a real 3-vector $v \in \mathbb{R}^3$ into skew-Hermitian traceless
$2 \times 2$ complex matrices $\mathfrak{su}(2)$. -/
noncomputable def blochMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • (Complex.I • TauCeti.pauli xHat) +
    (v 1 : ℂ) • (-Complex.I • TauCeti.pauli zHat) +
    (v 2 : ℂ) • (Complex.I • TauCeti.pauli yHat)

lemma blochMat_def (v : Fin 3 → ℝ) :
    blochMat v =
      (v 0 : ℂ) • (Complex.I • TauCeti.pauli xHat) +
        (v 1 : ℂ) • (-Complex.I • TauCeti.pauli zHat) +
        (v 2 : ℂ) • (Complex.I • TauCeti.pauli yHat) := by
  rfl

private lemma blochMat_eq_mat2 (v : Fin 3 → ℝ) :
    blochMat v =
      mat2 (-Complex.I * v 1) (Complex.I * v 0 + v 2)
        (Complex.I * v 0 - v 2) (Complex.I * v 1) := by
  rw [blochMat_def, pauli_xHat_eq, pauli_yHat_eq, pauli_zHat_eq]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp <;> ring

/-- Embedding of $\hat{z}$ recovers `omegaBlock`. -/
@[simp]
lemma blochMat_zHat : blochMat zHat = omegaBlock := by
  rw [blochMat_eq_mat2, omegaBlock_def]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Embedding of `costAxis θ` recovers `costBlock θ`. -/
@[simp]
lemma blochMat_costAxis (θ : ℝ) : blochMat (costAxis θ) = costBlock θ := by
  rw [blochMat_eq_mat2, costBlock_def]
  have hneg : (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hpos : (Complex.I * (θ : ℂ)) = (θ : ℂ) * Complex.I := by ring
  rw [hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Complex.ofReal_cos, Complex.ofReal_sin] <;> ring

private lemma blochMat_mul (u w : Fin 3 → ℝ) :
    blochMat u * blochMat w =
      -((u ⬝ᵥ w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - blochMat (u ⨯₃ w) := by
  rw [blochMat_eq_mat2, blochMat_eq_mat2, blochMat_eq_mat2]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, dotProduct, cross_apply, Fin.sum_univ_three];
     ring_nf; simp only [Complex.I_sq]; ring)

private lemma trace_blochMat (v : Fin 3 → ℝ) : Matrix.trace (blochMat v) = 0 := by
  rw [blochMat_eq_mat2]; simp [Matrix.trace, Fin.sum_univ_two]

/-- Trace pairing of `blochMat`: $\frac{1}{2} \mathrm{tr}(\mathcal{B}(u) \mathcal{B}(w)) =
-(u \cdot w)$. -/
theorem half_trace_blochMat_mul (u w : Fin 3 → ℝ) :
    (1 / 2 : ℂ) * Matrix.trace (blochMat u * blochMat w) = -((u ⬝ᵥ w : ℝ) : ℂ) := by
  rw [blochMat_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, trace_blochMat, sub_zero]
  ring

private lemma conjTranspose_blochMat (v : Fin 3 → ℝ) : (blochMat v)ᴴ = -blochMat v := by
  rw [blochMat_eq_mat2]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.conjTranspose_apply, Complex.conj_ofReal] <;> ring

private lemma blochMat_add (u w : Fin 3 → ℝ) :
    blochMat (u + w) = blochMat u + blochMat w := by
  ext i j; simp [blochMat_def, add_smul]; abel

private lemma blochMat_smul (r : ℝ) (v : Fin 3 → ℝ) :
    blochMat (r • v) = (r : ℂ) • blochMat v := by
  ext i j; simp [blochMat_def, smul_smul, Complex.ofReal_mul]; ring

private lemma cross_cross_self_right (n v : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    (n ⨯₃ v) ⨯₃ n = v - (n ⬝ᵥ v) • n := by
  have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  refine vec3_ext ?_ ?_ ?_ <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · linear_combination (v 0) * h1
  · linear_combination (v 1) * h1
  · linear_combination (v 2) * h1

private lemma su2Block_conj_blochMat (α : ℝ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (v : Fin 3 → ℝ) :
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin α : ℂ) • blochMat n
    U * blochMat v * Uᴴ = blochMat (rodriguesMat n (-2 * α) *ᵥ v) := by
  intro U
  have hUadj : Uᴴ =
      (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Real.sin α : ℂ) • blochMat n := by
    dsimp [U]
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, conjTranspose_blochMat,
      sub_eq_add_neg, smul_neg]
  set c : ℂ := (Real.cos α : ℂ)
  set s : ℂ := (Real.sin α : ℂ)
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq α
  have hcos2 : (Real.cos (-2 * α) : ℂ) = c ^ 2 - s ^ 2 := by
    rw [show (-2 * α) = -(2 * α) by ring, Real.cos_neg]
    dsimp [c, s]; exact_mod_cast Real.cos_two_mul' α
  have hsin2 : (Real.sin (-2 * α) : ℂ) = -(2 * c * s) := by
    rw [show (-2 * α) = -(2 * α) by ring, Real.sin_neg, Real.sin_two_mul]
    dsimp [c, s]; push_cast; ring
  have h1mcs2 : (1 : ℂ) - (c ^ 2 - s ^ 2) = 2 * s ^ 2 := by linear_combination -hcs1
  have hcomm : blochMat n * blochMat v - blochMat v * blochMat n =
      (-2 : ℂ) • blochMat (n ⨯₃ v) := by
    rw [blochMat_mul n v, blochMat_mul v n]
    have hdot : v ⬝ᵥ n = n ⬝ᵥ v := dotProduct_comm v n
    have hcr : v ⨯₃ n = -(n ⨯₃ v) := by rw [← cross_anticomm v n, neg_neg]
    have hneg : blochMat (-(n ⨯₃ v)) = -blochMat (n ⨯₃ v) := by
      simpa using blochMat_smul (-1) (n ⨯₃ v)
    rw [hdot, hcr, hneg]; ext i j; simp; ring
  have hsandwich : blochMat n * blochMat v * blochMat n =
      blochMat v - (2 * (n ⬝ᵥ v) : ℂ) • blochMat n := by
    rw [blochMat_mul n v, sub_mul, smul_mul_assoc, one_mul, blochMat_mul (n ⨯₃ v) n]
    have hperp : (n ⨯₃ v) ⬝ᵥ n = 0 := by
      simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring
    rw [hperp, Complex.ofReal_zero, neg_zero, zero_smul, zero_sub, sub_neg_eq_add,
      cross_cross_self_right n v hn]
    have hsub : blochMat (v - (n ⬝ᵥ v) • n) =
        blochMat v - ((n ⬝ᵥ v : ℝ) : ℂ) • blochMat n := by
      have h1 := blochMat_add v (-(n ⬝ᵥ v) • n)
      have h2 := blochMat_smul (-(n ⬝ᵥ v)) n
      rw [sub_eq_add_neg, ← neg_smul, h1, h2]; ext i j; simp [sub_eq_add_neg]
    rw [hsub]; ext i j; simp; ring
  rw [hUadj]
  calc
    (c • 1 + s • blochMat n) * blochMat v * (c • 1 - s • blochMat n)
      = (c ^ 2) • blochMat v + (c * s) • (blochMat n * blochMat v - blochMat v * blochMat n) -
          (s ^ 2) • (blochMat n * blochMat v * blochMat n) := by
        simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
          smul_smul]; ext i j; simp; ring
    _ = (c ^ 2 - s ^ 2) • blochMat v - (2 * c * s) • blochMat (n ⨯₃ v) +
          (2 * s ^ 2 * ((n ⬝ᵥ v : ℝ) : ℂ)) • blochMat n := by
        rw [hcomm, hsandwich, smul_sub, smul_smul, smul_smul]; ext i j; simp; ring
    _ = (Real.cos (-2 * α) : ℂ) • blochMat v +
          (Real.sin (-2 * α) : ℂ) • blochMat (n ⨯₃ v) +
          (((1 - Real.cos (-2 * α)) * (n ⬝ᵥ v) : ℝ) : ℂ) • blochMat n := by
        rw [hcos2, hsin2, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, hcos2,
          h1mcs2]; ext i j; simp; ring
    _ = blochMat (rodriguesMat n (-2 * α) *ᵥ v) := by
        rw [rodriguesMat_mulVec, blochMat_add, blochMat_add, blochMat_smul, blochMat_smul,
          blochMat_smul]

/-- Adjoint Bloch action of `heisenbergMixerBlock β`: rotation around $\hat{z}$ by $-4\beta$. -/
theorem heisenbergMixerBlock_conj_blochMat (β : ℝ) (v : Fin 3 → ℝ) :
    heisenbergMixerBlock β * blochMat v * (heisenbergMixerBlock β)ᴴ =
      blochMat (rodriguesMat zHat (-4 * β) *ᵥ v) := by
  have h := su2Block_conj_blochMat (2 * β) zHat_dot_self v
  rw [blochMat_zHat] at h
  simpa [heisenbergMixerBlock_def, show -2 * (2 * β) = -4 * β by ring] using h

/-- Adjoint Bloch action of `heisenbergCostBlock θ γ`: rotation around $\hat{b}_\theta$ by
$4\gamma$. -/
theorem heisenbergCostBlock_conj_blochMat (θ γ : ℝ) (v : Fin 3 → ℝ) :
    heisenbergCostBlock θ γ * blochMat v * (heisenbergCostBlock θ γ)ᴴ =
      blochMat (rodriguesMat (costAxis θ) (4 * γ) *ᵥ v) := by
  have h := su2Block_conj_blochMat (-2 * γ) (costAxis_dot_self θ) v
  rw [blochMat_costAxis, show -2 * (-2 * γ) = 4 * γ by ring] at h
  have hcos : Real.cos (-2 * γ) = Real.cos (2 * γ) := by
    rw [show (-2 * γ) = -(2 * γ) by ring, Real.cos_neg]
  have hsin : Real.sin (-2 * γ) = -Real.sin (2 * γ) := by
    rw [show (-2 * γ) = -(2 * γ) by ring, Real.sin_neg]
  simpa [heisenbergCostBlock_def, hcos, hsin, neg_smul, sub_eq_add_neg] using h

/-- Depth-$p$ Bloch trajectory of `heisenbergBlock θ γ β` acting on `omegaBlock`. -/
theorem heisenbergBlock_conj_omegaBlock (θ : ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      heisenbergBlock θ γ β * omegaBlock * (heisenbergBlock θ γ β)ᴴ =
        blochMat (blochMagnetization θ γ (-β))
  | 0, _, _ => by simp [heisenbergBlock_zero, blochMagnetization_zero_depth]
  | p + 1, γ, β => by
      rw [heisenbergBlock_succ, blochMagnetization_succ]
      have hcast_b : ((-β) ∘ Fin.castSucc) = -(β ∘ Fin.castSucc) := rfl
      have hlast_b : (-β) (Fin.last p) = -(β (Fin.last p)) := rfl
      rw [hcast_b, hlast_b]
      set H := heisenbergBlock θ (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)
      set C := heisenbergCostBlock θ (γ (Fin.last p))
      set M := heisenbergMixerBlock (β (Fin.last p))
      calc
        M * C * H * omegaBlock * (M * C * H)ᴴ
          = M * (C * (H * omegaBlock * Hᴴ) * Cᴴ) * Mᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = M * (C * blochMat (blochMagnetization θ (γ ∘ Fin.castSucc) (-(β ∘ Fin.castSucc))) *
              Cᴴ) * Mᴴ := by
              rw [heisenbergBlock_conj_omegaBlock θ (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)]
        _ = M * blochMat (rodriguesMat (costAxis θ) (4 * γ (Fin.last p)) *ᵥ
              blochMagnetization θ (γ ∘ Fin.castSucc) (-(β ∘ Fin.castSucc))) * Mᴴ := by
              rw [heisenbergCostBlock_conj_blochMat]
        _ = blochMat (rodriguesMat zHat (4 * -(β (Fin.last p))) *ᵥ
              (rodriguesMat (costAxis θ) (4 * γ (Fin.last p)) *ᵥ
                blochMagnetization θ (γ ∘ Fin.castSucc) (-(β ∘ Fin.castSucc)))) := by
              rw [heisenbergMixerBlock_conj_blochMat,
                show 4 * -(β (Fin.last p)) = -4 * β (Fin.last p) by ring]

end BlockDiagonalAndBloch

section MainDecomposition

private lemma conj_blockDiagMat_mul {N : ℕ} (hN : 0 < N)
    (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (fourierTransformMat N * blockDiagMat N A * (fourierTransformMat N)ᴴ) *
        (fourierTransformMat N * blockDiagMat N B * (fourierTransformMat N)ᴴ) =
      fourierTransformMat N * blockDiagMat N (fun q ↦ A q * B q) * (fourierTransformMat N)ᴴ := by
  calc
    (fourierTransformMat N * blockDiagMat N A * (fourierTransformMat N)ᴴ) *
        (fourierTransformMat N * blockDiagMat N B * (fourierTransformMat N)ᴴ)
      = fourierTransformMat N * blockDiagMat N A *
          ((fourierTransformMat N)ᴴ * fourierTransformMat N) *
          blockDiagMat N B * (fourierTransformMat N)ᴴ := by
            simp only [Matrix.mul_assoc]
    _ = fourierTransformMat N * (blockDiagMat N A * blockDiagMat N B) *
          (fourierTransformMat N)ᴴ := by
            rw [fourierTransformMat_conjTranspose_mul_self hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = fourierTransformMat N * blockDiagMat N (fun q ↦ A q * B q) *
          (fourierTransformMat N)ᴴ := by
            rw [blockDiagMat_mul]

/-- Exact $N$-mode decomposition of the Ring of Disagrees QAOA energy for $N \ge 2$:
$\langle H_C \rangle = \sum_{q=0}^{N-1} (\varepsilon_{\theta_q}(-\gamma, \beta) - 1)$. -/
theorem qaoaEnergy_eq_sum_modeResidual {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (γ β : Fin p → ℝ) :
    QuantumInformation.qaoaEnergy (ringCost N) γ β (plusState N) =
      ∑ q : Fin N, (modeResidual (antiperiodicMom N q) (-γ) β - 1) := by
  have h0N : 0 < N := by omega
  let U := fourierTransformMat N
  let M := heisenbergMat N γ β
  let B := fun q : Fin N ↦ heisenbergBlock (antiperiodicMom N q) γ β
  have hUU : U * Uᴴ = 1 := fourierTransformMat_mul_conjTranspose h0N
  have hMmap : M.map Complex.ofReal = U * blockDiagMat N B * Uᴴ := by
    rw [← Matrix.mul_one (M.map Complex.ofReal), ← hUU, ← Matrix.mul_assoc,
      heisenbergMat_map_mul_fourierTransformMat hN]
  have hMtmap : (Mᵀ).map Complex.ofReal = U * blockDiagMat N (fun q ↦ (B q)ᴴ) * Uᴴ := by
    have hconj : (M.map Complex.ofReal)ᴴ = (Mᵀ).map Complex.ofReal := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [← hconj, hMmap]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      blockDiagMat_conjTranspose, Matrix.mul_assoc]
  have hCmap : (costSkewMat N).map Complex.ofReal =
      U * blockDiagMat N (fun q ↦ costBlock (antiperiodicMom N q)) * Uᴴ := by
    rw [← Matrix.mul_one ((costSkewMat N).map Complex.ofReal), ← hUU, ← Matrix.mul_assoc,
      costSkewMat_map_mul_fourierTransformMat hN]
  have hOmap : (initCovMat N).map Complex.ofReal =
      U * blockDiagMat N (fun _ ↦ omegaBlock) * Uᴴ := by
    rw [← Matrix.mul_one ((initCovMat N).map Complex.ofReal), ← hUU, ← Matrix.mul_assoc,
      initCovMat_map_mul_fourierTransformMat]
  have hprod :
      ((costSkewMat N * M * initCovMat N * Mᵀ).map Complex.ofReal) =
        U * blockDiagMat N (fun q ↦
          costBlock (antiperiodicMom N q) * (B q * omegaBlock * (B q)ᴴ)) * Uᴴ := by
    rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, hCmap, hMmap, hOmap, hMtmap]
    dsimp only [U]
    rw [conj_blockDiagMat_mul h0N, conj_blockDiagMat_mul h0N, conj_blockDiagMat_mul h0N]
    simp only [Matrix.mul_assoc]
  have htr :
      ((Matrix.trace (costSkewMat N * M * initCovMat N * Mᵀ) : ℝ) : ℂ) =
        ∑ q : Fin N,
          Matrix.trace (costBlock (antiperiodicMom N q) * (B q * omegaBlock * (B q)ᴴ)) := by
    have htc : ((Matrix.trace (costSkewMat N * M * initCovMat N * Mᵀ) : ℝ) : ℂ) =
        Matrix.trace ((costSkewMat N * M * initCovMat N * Mᵀ).map Complex.ofReal) := by
      simp [Matrix.trace, Complex.ofReal_sum]
    rw [htc, hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      fourierTransformMat_conjTranspose_mul_self h0N, Matrix.one_mul, trace_blockDiagMat]
  have hce :
      ((QuantumInformation.qaoaEnergy (ringCost N) γ β (plusState N) : ℝ) : ℂ) =
        (((∑ q : Fin N, (modeResidual (antiperiodicMom N q) (-γ) β - 1) : ℝ)) : ℂ) := by
    rw [qaoaEnergy_eq_trace_heisenbergMat hN γ β, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, htr, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmul :
        costBlock (antiperiodicMom N q) * (B q * omegaBlock * (B q)ᴴ) =
          blochMat (costAxis (antiperiodicMom N q)) *
            blochMat (blochMagnetization (antiperiodicMom N q) γ (-β)) := by
      rw [heisenbergBlock_conj_omegaBlock, blochMat_costAxis]
    rw [hmul, half_trace_blochMat_mul, modeResidual_neg_left, modeResidual_def]
    push_cast; ring
  exact_mod_cast hce

/-- Exact $N$-mode average representation of the Ring of Disagrees residual energy for $N \ge 2$:
$\varepsilon^{\mathrm{res}}_p(\gamma, \beta) =
\frac{1}{2N} \sum_{q=0}^{N-1} \varepsilon_{\theta_q}(-\gamma, \beta)$. -/
theorem ringResidualEnergy_eq_avg_modeResidual {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (γ β : Fin p → ℝ) :
    ringResidualEnergy N γ β =
      (1 / (2 * (N : ℝ))) * ∑ q : Fin N, modeResidual (antiperiodicMom N q) (-γ) β := by
  have h0N : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0N.ne'
  rw [ringResidualEnergy_eq_qaoaEnergy h0N, qaoaEnergy_eq_sum_modeResidual hN]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

/-- Exact $p$-mode decomposition formula (`\label{eq:decomp}`) for $2p + 2 \le N$:
$\varepsilon^{\mathrm{res}}_p(\gamma, \beta) =
\frac{1}{2p + 2} + \frac{1}{2p + 2} \sum_{\ell=1}^{p}
\varepsilon_{\ell \pi / (p + 1)}(-\gamma, \beta)$. -/
theorem ringResidualEnergy_eq_decomp {N p : ℕ} (hN : 2 * p + 2 ≤ N) (γ β : Fin p → ℝ) :
    ringResidualEnergy N γ β =
      1 / (2 * (p : ℝ) + 2) +
        (1 / (2 * (p : ℝ) + 2)) *
          ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) (-γ) β := by
  have h2N : 2 ≤ N := by omega
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hquad := avg_modeResidual_eq hN (-γ) β
  rw [ringResidualEnergy_eq_avg_modeResidual h2N]
  have hrewrite :
      (1 / (2 * (N : ℝ))) * ∑ q : Fin N, modeResidual (antiperiodicMom N q) (-γ) β =
        (1 / 2 : ℝ) *
          ((N : ℝ)⁻¹ * ∑ q : Fin N, modeResidual ((2 * (q : ℝ) + 1) * Real.pi / N) (-γ) β) := by
    simp only [antiperiodicMom_def]; ring
  set S : ℝ := ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) (-γ) β
  rw [hrewrite, hquad]
  change (1 / 2 : ℝ) * (1 / (p + 1 : ℝ) + (1 / (p + 1 : ℝ)) * S) =
    1 / (2 * (p : ℝ) + 2) + (1 / (2 * (p : ℝ) + 2)) * S
  field_simp [hp1]

/-- Universal lower bound $\varepsilon^{\mathrm{res}}_p(\gamma, \beta) \ge \frac{1}{2p + 2}$
for $2p + 2 \le N$. -/
theorem ringResidualEnergy_lower_bound {N p : ℕ} (hN : 2 * p + 2 ≤ N) (γ β : Fin p → ℝ) :
    1 / (2 * (p : ℝ) + 2) ≤ ringResidualEnergy N γ β := by
  rw [ringResidualEnergy_eq_decomp hN]
  have hnonneg :
      0 ≤ (1 / (2 * (p : ℝ) + 2)) *
        ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) (-γ) β :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ modeResidual_nonneg _ _ _)
  linarith

/-- Attainability criterion: if every critical mode vanishes at $(\gamma, \beta)$, then
$(-\gamma, \beta)$ attains the exact lower bound $1 / (2p + 2)$ for $2p + 2 \le N$. -/
theorem ringResidualEnergy_eq_opt_of_modeResidual_zero {N p : ℕ} (hN : 2 * p + 2 ≤ N)
    {γ β : Fin p → ℝ}
    (hzero : ∀ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) γ β = 0) :
    ringResidualEnergy N (-γ) β = 1 / (2 * (p : ℝ) + 2) := by
  rw [ringResidualEnergy_eq_decomp hN (-γ) β, neg_neg]
  have hsum : (∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) γ β) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ hzero ℓ
  rw [hsum, mul_zero, add_zero]

end MainDecomposition

end Papers.arxiv_2606_29687
