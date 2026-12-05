module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewoong Cheong, Hunseok Kang, Jinbeom Kim,
   "The Mattila-Sjölin problem for the k-distance over a finite field", arXiv:2601.00529,
   https://arxiv.org/abs/2601.00529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00529.SphereFourier

/-!
# Fourier Representation and Estimates for the $k$-Distance Multiplicity

This module formalizes Section 4 and Section 5(i) / sharp Plancherel estimates of
Cheong–Kang–Kim, *"The Mattila-Sjölin problem for the $k$-distance over a
finite field"* (`arXiv:2601.00529v1`). The Section 5(ii) combinatorial decomposition of `B(m)` is
formalized in `SphereBDecomposition.lean`.

## Main declarations

- `Papers.arxiv_2601_00529.kDistCount_eq_sum_kSphereIndicator`,
  `Papers.arxiv_2601_00529.sum_sub_eq_fourier_sum`,
  `Papers.arxiv_2601_00529.kDistCount_eq_fourier_sum`,
  `Papers.arxiv_2601_00529.kDistCount_eq_sphereTerm_sum`: Section 4 Fourier identities for
  $\nu_E(t)$.
- `Papers.arxiv_2601_00529.norm_sphereTermA_le`,
  `Papers.arxiv_2601_00529.norm_sum_normSq_vecFourier_mul_sphereTermA_le`: Section 5(i)
  exponential-sum bound with explicit constant $2 \cdot 3^d$.
- `Papers.arxiv_2601_00529.sphereTermBReal`,
  `Papers.arxiv_2601_00529.sphereTermB_eq_ofReal`: real-valued zero-frequency term `B(m)`.
- `Papers.arxiv_2601_00529.sum_normSq_vecFourier_mul_sphereTermB_eq`,
  `Papers.arxiv_2601_00529.sum_normSq_vecFourier_mul_sphereTermB_ge_sharp`: unconditional
  Plancherel identity and sharp lower bound for the `B`-term sum.

## Source correspondence

- `20260101_MS_k-distance_Arxiv.tex` (`arXiv:2601.00529v1`):
  - : `kDistCount_eq_sum_kSphereIndicator`.
  - : `kDistCount_eq_fourier_sum`.
  - : `kDistCount_eq_sphereTerm_sum`.
  - : `norm_sphereTermA_le`, `norm_sum_normSq_vecFourier_mul_sphereTermA_le`.
  -  (sharp constant $\binom{d}{k}$): `sum_normSq_vecFourier_mul_sphereTermB_eq`,
    `sum_normSq_vecFourier_mul_sphereTermB_ge_sharp`.
-/

public section

namespace Papers.arxiv_2601_00529

open PaperLib.FiniteFieldDistance Finset

/-! ### Section 4: Fourier representation of `kDistCount` -/

section FourierMultiplicity

variable {F : Type*} {d : ℕ}

/-- Express `(kDistCount k t E : ℂ)` as the double sum of `kSphereIndicator k t (x - y)` over
`x, y ∈ E`. -/
theorem kDistCount_eq_sum_kSphereIndicator [CommRing F] [DecidableEq F]
    (k : ℕ) (t : F) (E : Finset (Fin d → F)) :
    (kDistCount k t E : ℂ) = ∑ x ∈ E, ∑ y ∈ E, kSphereIndicator k t (x - y) := by
  rw [kDistCount_def, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [kSphereIndicator_apply]
  split_ifs <;> simp

/-- General Fourier convolution identity on `Fin d → F`: for any `f : (Fin d → F) → ℂ` and
primitive additive character `e`,
`∑ x ∈ E, ∑ y ∈ E, f (x - y) = |F| ^ (2 * d) * ∑ m, vecFourier e f m * ‖vecFourier e 1_E m‖ ^ 2`.
-/
theorem sum_sub_eq_fourier_sum [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (f : (Fin d → F) → ℂ) (E : Finset (Fin d → F)) :
    ∑ x ∈ E, ∑ y ∈ E, f (x - y) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          vecFourier e f m * ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL :
      ∑ x ∈ E, ∑ y ∈ E, f (x - y) =
        ∑ m : Fin d → F,
          vecFourier e f m *
            ((∑ x : Fin d → F, finsetIndicator E x * e (x ⬝ᵥ m)) *
              ∑ y : Fin d → F, finsetIndicator E y * e (-(y ⬝ᵥ m))) := by
    have hexp :
        ∑ x ∈ E, ∑ y ∈ E, f (x - y) =
          ∑ x : Fin d → F, ∑ y : Fin d → F,
            finsetIndicator E x * finsetIndicator E y *
              ∑ m : Fin d → F, e (m ⬝ᵥ (x - y)) * vecFourier e f m := by
      rw [← Finset.sum_subset (Finset.subset_univ E) (fun x _ hx ↦ by
        simp [finsetIndicator_apply, hx])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ E) (fun y _ hy ↦ by
        simp [finsetIndicator_apply, hy])]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [finsetIndicator_eq_one_iff.mpr hx, finsetIndicator_eq_one_iff.mpr hy, one_mul, one_mul,
        fourier_inversion he f (x - y)]
    have hinner :
        (∑ x : Fin d → F, ∑ y : Fin d → F,
            finsetIndicator E x * finsetIndicator E y *
              ∑ m : Fin d → F, e (m ⬝ᵥ (x - y)) * vecFourier e f m) =
          ∑ x : Fin d → F, ∑ y : Fin d → F, ∑ m : Fin d → F,
            vecFourier e f m * (finsetIndicator E x * e (x ⬝ᵥ m)) *
              (finsetIndicator E y * e (-(y ⬝ᵥ m))) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hdot : m ⬝ᵥ (x - y) = x ⬝ᵥ m + (-(y ⬝ᵥ m)) := by
        rw [dotProduct_sub, dotProduct_comm m x, dotProduct_comm m y, sub_eq_add_neg]
      rw [hdot, e.map_add_eq_mul]
      ring
    rw [hexp, hinner, Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm (f := fun x m : Fin d → F ↦ ∑ y : Fin d → F,
      vecFourier e f m * (finsetIndicator E x * e (x ⬝ᵥ m)) *
        (finsetIndicator E y * e (-(y ⬝ᵥ m))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_assoc]
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 :
      (∑ x : Fin d → F, finsetIndicator E x * e (x ⬝ᵥ m)) =
        (Fintype.card F : ℂ) ^ d * star (vecFourier e (finsetIndicator E) m) := by
    rw [star_vecFourier_finsetIndicator, vecFourier_def]
    have hneg :
        (∑ x : Fin d → F, finsetIndicator E x * e (-(x ⬝ᵥ -m))) =
          ∑ x : Fin d → F, finsetIndicator E x * e (x ⬝ᵥ m) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dotProduct_neg, neg_neg]
    rw [hneg, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hq), one_mul]
  have h2 :
      (∑ y : Fin d → F, finsetIndicator E y * e (-(y ⬝ᵥ m))) =
        (Fintype.card F : ℂ) ^ d * vecFourier e (finsetIndicator E) m := by
    rw [vecFourier_def, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hq), one_mul]
  rw [h1, h2]
  have hconj :
      star (vecFourier e (finsetIndicator E) m) * vecFourier e (finsetIndicator E) m =
        ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  calc vecFourier e f m *
        (((Fintype.card F : ℂ) ^ d * star (vecFourier e (finsetIndicator E) m)) *
          ((Fintype.card F : ℂ) ^ d * vecFourier e (finsetIndicator E) m))
      = (Fintype.card F : ℂ) ^ (2 * d) *
          (vecFourier e f m *
            (star (vecFourier e (finsetIndicator E) m) *
              vecFourier e (finsetIndicator E) m)) := by
          rw [two_mul, pow_add]; ring
    _ = (Fintype.card F : ℂ) ^ (2 * d) *
          (vecFourier e f m *
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ)) := by rw [hconj]

/-- Fourier expression for the $k$-distance pair count $\nu_E(t)$:
`ν_E(t) = q ^ (2 * d) * ∑ m, vecFourier e (kSphereIndicator k t) m * ‖vecFourier e 1_E m‖ ^ 2`. -/
theorem kDistCount_eq_fourier_sum [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (k : ℕ) (t : F) (E : Finset (Fin d → F)) :
    (kDistCount k t E : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          vecFourier e (kSphereIndicator k t) m *
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) := by
  rw [kDistCount_eq_sum_kSphereIndicator, sum_sub_eq_fourier_sum he]

/-- Decomposition of $\nu_E(t)$ into the $A$-term and $B$-term sums for $t \ne 0$:
`ν_E(t) = q ^ (d - 1) * ∑ m, ‖vecFourier e 1_E m‖ ^ 2 * (sphereTermA e d k m t +`
`sphereTermB d k m)` for `1 ≤ d`, `k ≤ d`, and odd characteristic. -/
theorem kDistCount_eq_sphereTerm_sum [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d) {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F)) :
    (kDistCount k t E : ℂ) =
      (Fintype.card F : ℂ) ^ (d - 1) *
        ∑ m : Fin d → F,
          ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
            (sphereTermA e d k m t + sphereTermB (F := F) d k m) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [kDistCount_eq_fourier_sum he]
  have hsum_eq :
      (∑ m : Fin d → F,
          vecFourier e (kSphereIndicator k t) m *
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ)) =
        ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
          ∑ m : Fin d → F,
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              (sphereTermA e d k m t + sphereTermB (F := F) d k m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [vecFourier_kSphereIndicator hF he hk ht]
    ring
  have hpow :
      (Fintype.card F : ℂ) ^ (2 * d) * ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ =
        (Fintype.card F : ℂ) ^ (d - 1) := by
    have hsplit : 2 * d = (d - 1) + (d + 1) := by omega
    rw [hsplit, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (d + 1) hq), mul_one]
  rw [hsum_eq, ← mul_assoc, hpow]

end FourierMultiplicity

/-! ### Section 5(i): Exponential-sum bound on `sphereTermA` -/

section EstimatePartOne

private lemma addChar_map_sum {F ι : Type*} [AddCommMonoid F] (e : AddChar F ℂ)
    (S : Finset ι) (g : ι → F) :
    e (∑ i ∈ S, g i) = ∏ i ∈ S, e (g i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, e.map_add_eq_mul, ih]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Pointwise bound on `sphereTermA e d k m t` for `k ≤ d` and `t ≠ 0` in odd characteristic:
`‖sphereTermA e d k m t‖ ≤ 2 * 3 ^ d * (√|F|) ^ (d + 1)`. -/
theorem norm_sphereTermA_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d k : ℕ} (hk : k ≤ d) (m : Fin d → F) {t : F} (ht : t ≠ 0) :
    ‖sphereTermA e d k m t‖ ≤
      2 * (3 : ℝ) ^ d * (Real.sqrt (Fintype.card F)) ^ (d + 1) := by
  have hq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    have hcard : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    simpa using Real.sqrt_le_sqrt hcard
  have he1 : e ≠ 1 := by simpa using he one_ne_zero
  have hexp (I : Finset (Fin d)) (s : F) :
      e (-(s * t)) *
          ∏ i ∈ I,
            ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) - 1) =
        ∑ J ∈ I.powerset,
          (-1 : ℂ) ^ (I.card - J.card) * gaussSumQuad F e ^ J.card *
            ((quadraticChar F s : ℂ) ^ J.card *
              e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹)) := by
    have hsub :
        ∏ i ∈ I,
            ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) - 1) =
          ∏ i ∈ I,
            ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) + (-1)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJsub : J ⊆ I := Finset.mem_powerset.mp hJ
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hJsub, Finset.prod_mul_distrib,
      Finset.prod_const, ← addChar_map_sum, quadNormSqOn_def]
    have hphase :
        e (-(s * t)) * e (∑ i ∈ J, -(m i ^ 2 / (4 * s))) =
          e ((-t) * s + (-(∑ j ∈ J, m j ^ 2) / 4) * s⁻¹) := by
      rw [← e.map_add_eq_mul]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    calc e (-(s * t)) *
          (((quadraticChar F s : ℂ) * gaussSumQuad F e) ^ J.card *
              e (∑ i ∈ J, -(m i ^ 2 / (4 * s))) *
            (-1 : ℂ) ^ (I.card - J.card))
        = (-1 : ℂ) ^ (I.card - J.card) *
            ((quadraticChar F s : ℂ) * gaussSumQuad F e) ^ J.card *
            (e (-(s * t)) * e (∑ i ∈ J, -(m i ^ 2 / (4 * s)))) := by ring
      _ = (-1 : ℂ) ^ (I.card - J.card) * gaussSumQuad F e ^ J.card *
            ((quadraticChar F s : ℂ) ^ J.card *
              e ((-t) * s + (-(∑ j ∈ J, m j ^ 2) / 4) * s⁻¹)) := by
          rw [hphase, mul_pow]; ring
  have hterm_bound (I : Finset (Fin d)) (J : Finset (Fin d)) (hJ : J ⊆ I) :
      ‖(-1 : ℂ) ^ (I.card - J.card) * gaussSumQuad F e ^ J.card *
          ∑ s ∈ Finset.univ.erase (0 : F),
            (quadraticChar F s : ℂ) ^ J.card *
              e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹)‖ ≤
        2 * (Real.sqrt (Fintype.card F)) ^ (d + 1) := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_gaussSumQuad hF he]
    have hkl :
        ‖∑ s ∈ Finset.univ.erase (0 : F),
            (quadraticChar F s : ℂ) ^ J.card *
              e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹)‖ ≤
          2 * Real.sqrt (Fintype.card F) :=
      norm_twistedQuadKloostermanSum_le hF he1 J.card (Or.inl (neg_ne_zero.mpr ht))
    have hJle : J.card ≤ d := le_trans (Finset.card_le_card hJ) (by
      simpa using Finset.card_le_univ I)
    calc (Real.sqrt (Fintype.card F)) ^ J.card *
          ‖∑ s ∈ Finset.univ.erase (0 : F),
              (quadraticChar F s : ℂ) ^ J.card *
                e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹)‖
        ≤ (Real.sqrt (Fintype.card F)) ^ J.card * (2 * Real.sqrt (Fintype.card F)) :=
          mul_le_mul_of_nonneg_left hkl (by positivity)
      _ = 2 * (Real.sqrt (Fintype.card F)) ^ (J.card + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * (Real.sqrt (Fintype.card F)) ^ (d + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ hq1 (Nat.add_le_add_right hJle 1)
  rw [sphereTermA_def]
  calc ‖∑ α ∈ Finset.range k,
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
            ∑ s ∈ Finset.univ.erase (0 : F),
              e (-(s * t)) *
                ∏ i ∈ I,
                  ((quadraticChar F s : ℂ) * gaussSumQuad F e *
                    e (-(m i ^ 2 / (4 * s))) - 1)‖
      ≤ ∑ α ∈ Finset.range k,
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
            ‖∑ s ∈ Finset.univ.erase (0 : F),
              e (-(s * t)) *
                ∏ i ∈ I,
                  ((quadraticChar F s : ℂ) * gaussSumQuad F e *
                    e (-(m i ^ 2 / (4 * s))) - 1)‖ :=
        le_trans (norm_sum_le _ _)
          (Finset.sum_le_sum fun α _ ↦ norm_sum_le _ _)
    _ ≤ ∑ α ∈ Finset.range k,
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
            ((2 : ℝ) ^ I.card * (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1))) := by
        refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun I _ ↦ ?_
        have hswap :
            (∑ s ∈ Finset.univ.erase (0 : F),
                e (-(s * t)) *
                  ∏ i ∈ I,
                    ((quadraticChar F s : ℂ) * gaussSumQuad F e *
                      e (-(m i ^ 2 / (4 * s))) - 1)) =
              ∑ J ∈ I.powerset,
                (-1 : ℂ) ^ (I.card - J.card) * gaussSumQuad F e ^ J.card *
                  ∑ s ∈ Finset.univ.erase (0 : F),
                    (quadraticChar F s : ℂ) ^ J.card *
                      e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹) := by
          simp_rw [hexp, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hswap]
        calc ‖∑ J ∈ I.powerset,
                (-1 : ℂ) ^ (I.card - J.card) * gaussSumQuad F e ^ J.card *
                  ∑ s ∈ Finset.univ.erase (0 : F),
                    (quadraticChar F s : ℂ) ^ J.card *
                      e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹)‖
            ≤ ∑ J ∈ I.powerset,
                ‖(-1 : ℂ) ^ (I.card - J.card) * gaussSumQuad F e ^ J.card *
                  ∑ s ∈ Finset.univ.erase (0 : F),
                    (quadraticChar F s : ℂ) ^ J.card *
                      e ((-t) * s + (-quadNormSqOn J m / 4) * s⁻¹)‖ := norm_sum_le _ _
          _ ≤ ∑ _J ∈ I.powerset, (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1)) :=
              Finset.sum_le_sum fun J hJ ↦ hterm_bound I J (Finset.mem_powerset.mp hJ)
          _ = (2 : ℝ) ^ I.card * (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1)) := by
              rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow]
              norm_num
    _ ≤ 2 * (3 : ℝ) ^ d * (Real.sqrt (Fintype.card F)) ^ (d + 1) := by
        have hcount :
            (∑ α ∈ Finset.range k,
                ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                  (2 : ℝ) ^ I.card * (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1))) =
              (∑ α ∈ Finset.range k, (d.choose α : ℝ) * (2 : ℝ) ^ (d - α)) *
                (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hαd : α ≤ d := le_trans (Finset.mem_range.mp hα).le hk
          have hI :
              (∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                  (2 : ℝ) ^ I.card * (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1))) =
                ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                  (2 : ℝ) ^ (d - α) * (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1)) :=
            Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
          rw [hI, Finset.sum_const, nsmul_eq_mul]
          have hcard :
              ((Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α)).card =
                d.choose α := by
            have h1 :
                ((Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α)).card =
                  d.choose (d - α) := by
              simp [Fintype.card_fin]
            rw [h1, Nat.choose_symm hαd]
          rw [hcard, mul_assoc]
        rw [hcount]
        have hbinom :
            ∑ α ∈ Finset.range k, (d.choose α : ℝ) * (2 : ℝ) ^ (d - α) ≤ (3 : ℝ) ^ d := by
          have hsub : Finset.range k ⊆ Finset.range (d + 1) :=
            Finset.range_mono (Nat.le_succ_of_le hk)
          calc ∑ α ∈ Finset.range k, (d.choose α : ℝ) * (2 : ℝ) ^ (d - α)
              ≤ ∑ α ∈ Finset.range (d + 1), (d.choose α : ℝ) * (2 : ℝ) ^ (d - α) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ = ∑ α ∈ Finset.range (d + 1), (1 : ℝ) ^ α * (2 : ℝ) ^ (d - α) * (d.choose α : ℝ) :=
                Finset.sum_congr rfl fun α _ ↦ by ring
            _ = (1 + 2 : ℝ) ^ d := (add_pow (1 : ℝ) 2 d).symm
            _ = (3 : ℝ) ^ d := by norm_num
        calc (∑ α ∈ Finset.range k, (d.choose α : ℝ) * (2 : ℝ) ^ (d - α)) *
              (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1))
            ≤ (3 : ℝ) ^ d * (2 * (Real.sqrt (Fintype.card F)) ^ (d + 1)) :=
              mul_le_mul_of_nonneg_right hbinom (by positivity)
          _ = 2 * (3 : ℝ) ^ d * (Real.sqrt (Fintype.card F)) ^ (d + 1) := by ring

/-- **Lemma (i)**: for `k ≤ d`, `t ≠ 0`, primitive `e`, and odd
characteristic,
`‖∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermA e d k m t‖ ≤ 2 * 3 ^ d * |F| ^ (-((d - 1) / 2)) *`
`|E|`. -/
theorem norm_sum_normSq_vecFourier_mul_sphereTermA_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {d k : ℕ} (hk : k ≤ d) {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F)) :
    ‖∑ m : Fin d → F,
        ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) * sphereTermA e d k m t‖ ≤
      2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpow :
      (Real.sqrt (Fintype.card F)) ^ (d + 1) * ((E.card : ℝ) / (Fintype.card F : ℝ) ^ d) =
        (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Fintype.card F : ℝ) d,
      ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 2)) (d + 1),
      ← Real.rpow_mul hqpos.le]
    have hdiv :
        (Fintype.card F : ℝ) ^ ((1 / 2 : ℝ) * ↑(d + 1)) / (Fintype.card F : ℝ) ^ (d : ℝ) =
          (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_sub hqpos]
      congr 1
      push_cast
      ring
    calc (Fintype.card F : ℝ) ^ ((1 / 2 : ℝ) * ↑(d + 1)) *
          ((E.card : ℝ) / (Fintype.card F : ℝ) ^ (d : ℝ))
        = ((Fintype.card F : ℝ) ^ ((1 / 2 : ℝ) * ↑(d + 1)) /
            (Fintype.card F : ℝ) ^ (d : ℝ)) * (E.card : ℝ) := by ring
      _ = (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ) := by rw [hdiv]
  calc ‖∑ m : Fin d → F,
          ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) * sphereTermA e d k m t‖
      ≤ ∑ m : Fin d → F,
          ‖((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) * sphereTermA e d k m t‖ :=
        norm_sum_le _ _
    _ = ∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ‖sphereTermA e d k m t‖ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            (2 * (3 : ℝ) ^ d * (Real.sqrt (Fintype.card F)) ^ (d + 1)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_sphereTermA_le hF he hk m ht) (sq_nonneg _)
    _ = (2 * (3 : ℝ) ^ d * (Real.sqrt (Fintype.card F)) ^ (d + 1)) *
          ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
    _ = (2 * (3 : ℝ) ^ d * (Real.sqrt (Fintype.card F)) ^ (d + 1)) *
          ((E.card : ℝ) / (Fintype.card F : ℝ) ^ d) := by
        rw [plancherel_finsetIndicator he E]
    _ = 2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ) := by
        rw [mul_assoc, hpow]; ring

end EstimatePartOne

/-! ### Sharp Plancherel identity and explicit lower bound on `kDistCount` -/

section SharpPlancherelAndLowerBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Real-valued version of `sphereTermB d k m` on `Fin d → F`. -/
noncomputable def sphereTermBReal (d k : ℕ) (m : Fin d → F) : ℝ :=
  ∑ α ∈ Finset.range k,
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
      ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m * (-1 : ℝ) ^ (d - α - zeroCountOn I m)

/-- Definitional formula for `sphereTermBReal`. -/
theorem sphereTermBReal_def (d k : ℕ) (m : Fin d → F) :
    sphereTermBReal (F := F) d k m =
      ∑ α ∈ Finset.range k,
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
            (-1 : ℝ) ^ (d - α - zeroCountOn I m) := by
  rfl

/-- `sphereTermB` is the complex cast of `sphereTermBReal`. -/
theorem sphereTermB_eq_ofReal (d k : ℕ) (m : Fin d → F) :
    sphereTermB (F := F) d k m = (sphereTermBReal (F := F) d k m : ℂ) := by
  rw [sphereTermB_def, sphereTermBReal_def]
  push_cast
  rfl

/-- Unconditional Plancherel identity for `sphereTermBReal`: for `k ≤ d` and primitive `e`,
`∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m` equals
`|(E ×ˢ E).filter (zeroCount (p.1 - p.2) < k)| / |F| ^ d`. -/
theorem sum_normSq_vecFourier_mul_sphereTermB_eq {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d k : ℕ} (hk : k ≤ d) (E : Finset (Fin d → F)) :
    ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m =
      (((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℝ) /
        (Fintype.card F : ℝ) ^ d := by
  let S : Finset (Fin d → F) := Finset.univ.filter fun x ↦ zeroCount x < k
  have hB (m : Fin d → F) :
      sphereTermB (F := F) d k m =
        (Fintype.card F : ℂ) ^ d * vecFourier e (finsetIndicator S) m := by
    have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [vecFourier_def, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hq), one_mul]
    have hS : S = (Finset.range k).biUnion (coordZeroSlice (F := F) d) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, mem_coordZeroSlice_iff]
      exact ⟨fun hx ↦ ⟨zeroCount x, hx, rfl⟩, fun ⟨α, hα, hzx⟩ ↦ hzx ▸ hα⟩
    have hsum_S :
        (∑ x : Fin d → F, finsetIndicator S x * e (-(x ⬝ᵥ m))) =
          ∑ α ∈ Finset.range k, ∑ x ∈ coordZeroSlice (F := F) d α, e (-(m ⬝ᵥ x)) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ by
        simp [finsetIndicator_apply, hx])]
      have hcongr :
          (∑ x ∈ S, finsetIndicator S x * e (-(x ⬝ᵥ m))) =
            ∑ x ∈ S, e (-(m ⬝ᵥ x)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [finsetIndicator_eq_one_iff.mpr hx, one_mul, dotProduct_comm]
      rw [hcongr, hS, Finset.sum_biUnion (fun α _ β _ hαβ ↦ disjoint_coordZeroSlice hαβ)]
    rw [hsum_S, sphereTermB_def]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαd : α ≤ d := le_trans (Finset.mem_range.mp hα).le hk
    exact (sum_coordZeroSlice_addChar_neg_dotProduct he hαd m).symm
  have hC :
      (∑ m : Fin d → F,
          ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
            sphereTermB (F := F) d k m) =
        (((((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℝ) /
            (Fintype.card F : ℝ) ^ d : ℝ) : ℂ) := by
    have h1 :
        (∑ m : Fin d → F,
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              sphereTermB (F := F) d k m) =
          (Fintype.card F : ℂ) ^ d *
            ∑ m : Fin d → F,
              vecFourier e (finsetIndicator S) m *
                ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hB m]
      ring
    have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hconv := sum_sub_eq_fourier_sum he (finsetIndicator S) E
    have hpair :
        (∑ x ∈ E, ∑ y ∈ E, finsetIndicator S (x - y)) =
          (((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℂ) := by
      rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [finsetIndicator_apply]
      simp [S]
    rw [h1]
    have hinv :
        ∑ m : Fin d → F,
            vecFourier e (finsetIndicator S) m *
              ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) =
          (((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℂ) /
            (Fintype.card F : ℂ) ^ (2 * d) := by
      rw [← hpair, hconv, mul_div_cancel_left₀ _ (pow_ne_zero (2 * d) hq)]
    rw [hinv, two_mul, pow_add]
    push_cast
    field_simp [hq]
  have hRe := congrArg Complex.re hC
  have hLre :
      (∑ m : Fin d → F,
          ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
            sphereTermB (F := F) d k m).re =
        ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sphereTermB_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hLre, Complex.ofReal_re] at hRe
  exact hRe

/-- Sharp unconditional lower bound for `sphereTermBReal`: for `k ≤ d` and primitive `e`,
`∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m ≥ |E| ^ 2 / |F| ^ d -`
`d.choose k * |E| / |F| ^ k`. -/
theorem sum_normSq_vecFourier_mul_sphereTermB_ge_sharp {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d k : ℕ} (hk : k ≤ d) (E : Finset (Fin d → F)) :
    (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d -
        (d.choose k : ℝ) * (E.card : ℝ) / (Fintype.card F : ℝ) ^ k ≤
      ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m := by
  rw [sum_normSq_vecFourier_mul_sphereTermB_eq he hk E]
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcomp :
      ((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card +
          ((E ×ˢ E).filter fun p ↦ k ≤ zeroCount (p.1 - p.2)).card =
        E.card ^ 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := E ×ˢ E)
      (p := fun p ↦ zeroCount (p.1 - p.2) < k)
    simpa only [Finset.card_product, sq, not_lt] using hsplit
  have hge_bound :
      ((E ×ˢ E).filter fun p ↦ k ≤ zeroCount (p.1 - p.2)).card ≤
        E.card * (d.choose k * Fintype.card F ^ (d - k)) := by
    rw [Finset.card_filter, Finset.sum_product]
    have hrow (x : Fin d → F) :
        (∑ y ∈ E, if k ≤ zeroCount (x - y) then 1 else 0) ≤
          d.choose k * Fintype.card F ^ (d - k) := by
      have hsub_univ :
          (∑ y ∈ E, if k ≤ zeroCount (x - y) then 1 else 0) ≤
            ∑ y : Fin d → F, if k ≤ zeroCount (x - y) then 1 else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hcover :
          (Finset.univ.filter fun y : Fin d → F ↦ k ≤ zeroCount (x - y)) ⊆
            ((Finset.univ : Finset (Finset (Fin d))).filter (fun K ↦ K.card = k)).biUnion
              (fun K ↦ Finset.univ.filter fun y : Fin d → F ↦ ∀ i ∈ K, y i = x i) := by
        intro y hy
        have hkz : k ≤ (Finset.univ.filter fun i : Fin d ↦ (x - y) i = 0).card := by
          simpa [zeroCount_def] using (Finset.mem_filter.mp hy).2
        obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hkz
        refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKcard⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
        have hi0 : (x - y) i = 0 := (Finset.mem_filter.mp (hKsub hi)).2
        exact (sub_eq_zero.mp hi0).symm
      have hslice (K : Finset (Fin d)) (hK : K.card = k) :
          (Finset.univ.filter fun y : Fin d → F ↦ ∀ i ∈ K, y i = x i).card =
            Fintype.card F ^ (d - k) := by
        let Sslice : Finset (Fin d → F) :=
          Finset.univ.filter fun y : Fin d → F ↦ ∀ i ∈ K, y i = x i
        let eK : Sslice ≃ (↥Kᶜ → F) :=
          { toFun := fun y i ↦ y.1 i.1
            invFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ K then x i else g ⟨i, Finset.mem_compl.mpr hi⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩⟩
            left_inv := fun ⟨y, hy⟩ ↦ by
              ext i
              have hy' := (Finset.mem_filter.mp hy).2
              by_cases hi : i ∈ K
              · simp [hi, hy' i hi]
              · simp [hi]
            right_inv := fun g ↦ by
              ext ⟨i, hi⟩
              simp [Finset.mem_compl.mp hi] }
        change Sslice.card = Fintype.card F ^ (d - k)
        rw [← Fintype.card_coe Sslice, Fintype.card_congr eK, Fintype.card_fun, Fintype.card_coe,
          Finset.card_compl, Fintype.card_fin, hK]
      calc (∑ y ∈ E, if k ≤ zeroCount (x - y) then 1 else 0)
          ≤ (Finset.univ.filter fun y : Fin d → F ↦ k ≤ zeroCount (x - y)).card := by
            rw [Finset.card_filter]
            exact hsub_univ
        _ ≤ (((Finset.univ : Finset (Finset (Fin d))).filter (fun K ↦ K.card = k)).biUnion
              (fun K ↦ Finset.univ.filter fun y : Fin d → F ↦ ∀ i ∈ K, y i = x i)).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ K ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun K ↦ K.card = k),
              (Finset.univ.filter fun y : Fin d → F ↦ ∀ i ∈ K, y i = x i).card :=
            Finset.card_biUnion_le
        _ = ∑ _K ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun K ↦ K.card = k),
              Fintype.card F ^ (d - k) :=
            Finset.sum_congr rfl fun K hK ↦ hslice K (Finset.mem_filter.mp hK).2
        _ = d.choose k * Fintype.card F ^ (d - k) := by
            rw [Finset.sum_const, smul_eq_mul]
            simp [Fintype.card_fin]
    calc (∑ x ∈ E, ∑ y ∈ E, if k ≤ zeroCount (x - y) then 1 else 0)
        ≤ ∑ _x ∈ E, d.choose k * Fintype.card F ^ (d - k) :=
          Finset.sum_le_sum fun x _ ↦ hrow x
      _ = E.card * (d.choose k * Fintype.card F ^ (d - k)) := by simp
  have hreal :
      (E.card : ℝ) ^ 2 - (d.choose k : ℝ) * (Fintype.card F : ℝ) ^ (d - k) * (E.card : ℝ) ≤
        (((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℝ) := by
    have hcompR :
        (((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℝ) =
          (E.card : ℝ) ^ 2 - (((E ×ˢ E).filter fun p ↦ k ≤ zeroCount (p.1 - p.2)).card : ℝ) := by
      have hcomp' :
          (((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < k).card : ℝ) +
            (((E ×ˢ E).filter fun p ↦ k ≤ zeroCount (p.1 - p.2)).card : ℝ) =
            (E.card : ℝ) ^ 2 := by
        exact_mod_cast hcomp
      linarith
    have hgeR :
        (((E ×ˢ E).filter fun p ↦ k ≤ zeroCount (p.1 - p.2)).card : ℝ) ≤
          (d.choose k : ℝ) * (Fintype.card F : ℝ) ^ (d - k) * (E.card : ℝ) := by
      have hge' :
          (((E ×ˢ E).filter fun p ↦ k ≤ zeroCount (p.1 - p.2)).card : ℝ) ≤
            (E.card : ℝ) * ((d.choose k : ℝ) * (Fintype.card F : ℝ) ^ (d - k)) := by
        exact_mod_cast hge_bound
      linarith
    linarith
  have hdiv := div_le_div_of_nonneg_right hreal (pow_nonneg hq.le d)
  have hpow_d :
      (Fintype.card F : ℝ) ^ d = (Fintype.card F : ℝ) ^ (d - k) * (Fintype.card F : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hsub_eq :
      ((E.card : ℝ) ^ 2 - (d.choose k : ℝ) * (Fintype.card F : ℝ) ^ (d - k) * (E.card : ℝ)) /
          (Fintype.card F : ℝ) ^ d =
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d -
          (d.choose k : ℝ) * (E.card : ℝ) / (Fintype.card F : ℝ) ^ k := by
    rw [sub_div]
    congr 1
    rw [hpow_d]
    field_simp [hq.ne']
  rwa [hsub_eq] at hdiv

end SharpPlancherelAndLowerBound

end Papers.arxiv_2601_00529

end
