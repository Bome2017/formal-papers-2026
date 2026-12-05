module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.Defs
public import PaperLib.NumberTheory.QSeries.ThetaDissection
public import PaperLib.NumberTheory.QSeries.CongruenceDissection
public import PaperLib.NumberTheory.QSeries.RamanujanGeneralTheta

/-!
# Theta Function Identities, Frobenius Congruences, and Dissections

Formalizes Section 2 (`Preliminaries`) of `Paper_4.tex`
(`arXiv:2603.01669v3`) on canonical `PaperLib` carriers under standard Lean axioms, together
with 2-adic binomial divisibility and Euler-product reduction tools used in the congruence proofs.

## Main declarations

- `Papers.«arxiv-2603.01669».qPochhammerInf_eq_tauCeti`,
  `Papers.«arxiv-2603.01669».ramanujanTheta_eq_qPochhammerInf_analytic`,
  `Papers.«arxiv-2603.01669».ramanujanTheta_eq_qPochhammerInf_formal`: Jacobi triple product
  identity `\eqref{e2.1}` in both analytic (`|ab| < 1`) and formal power-series forms.
- `Papers.«arxiv-2603.01669».ramanujanPhi_eq_eulerPow`,
  `Papers.«arxiv-2603.01669».ramanujanPhi_rescale_neg_one_eq_eulerPow`,
  `Papers.«arxiv-2603.01669».ramanujanPhiUnit`,
  `Papers.«arxiv-2603.01669».ramanujanPhiPow`: identities `\eqref{phi}` and `\eqref{phim}` for
  $\phi(q)$ and $\phi(-q)$ and invertible integer powers $\phi(q)^z$.
- `Papers.«arxiv-2603.01669».eulerSeries_pow_prime_pow_zmod`,
  `Papers.«arxiv-2603.01669».eulerPow_mul_prime_pow_zmod`: Frobenius congruence
  $f_m^{p^k} \equiv f_{mp}^{p^{k-1}} \pmod{p^k}$ extended to integer powers.
- `Papers.«arxiv-2603.01669».eulerPow_one_neg_two_two_dissect`,
  `Papers.«arxiv-2603.01669».eulerPow_one_neg_two_expand_two`: Hirschhorn's 2-dissection of
  $f_1^{-2}$ (`\label{ld}`).
- `Papers.«arxiv-2603.01669».eulerProd`,
  `Papers.«arxiv-2603.01669».eulerProd_dvd_prime_shift_modEq`: repaired Lemma 2.2
  (`\label{lmodp}`).
- `Papers.«arxiv-2603.01669».ramanujanPhi_pow_two_pow_zmod`,
  `Papers.«arxiv-2603.01669».two_pow_dvd_choose_mul_two_pow`: 2-power congruence and binomial
  divisibility helpers.

## Source correspondence

Corresponds to Section 2 of `Paper_4.tex` (`arXiv:2603.01669v3`):
- L265–271 (`\label{e2.1}`): `ramanujanTheta_eq_qPochhammerInf_analytic`,
  `ramanujanTheta_eq_qPochhammerInf_formal`.
- L273–276 (`\label{phi}`, `\label{phim}`): `ramanujanPhi_eq_eulerPow`,
  `ramanujanPhi_rescale_neg_one_eq_eulerPow`.
- L278–281: `C_prime_pow_dvd_eulerSeries_pow`, `eulerSeries_pow_prime_pow_zmod`.
- L283–288 (`\label{ld}`): `eulerPow_one_neg_two_two_dissect`.
- L290–297 (`\label{lmodp}`): `eulerProd_dvd_prime_shift_modEq` (repaired).

## Formalization notes

Lemma 2.2 (`\label{lmodp}`, L290–297) prints distinct product lengths $l, m$ from $j, k$ with
strictly positive $a_i, b_i$ and places $\forall n \ge 0$ outside the implication;
`eulerProd_dvd_prime_shift_modEq` repairs these by matching index lengths, allowing
$a_i, b_i \in \mathbb{N}$, and assuming $A(p^\lambda m + C) \equiv 0 \pmod p$ for all $m \ge 0$.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Ramanujan Theta Function and Jacobi Triple Product (`\label{e2.1}`) -/

section JacobiTripleProduct

open scoped PowerSeries.WithPiTopology

/-- Bridge between `qPochhammerInf` and `TauCeti.qPochhammerInf` when `‖q‖ < 1` in a complete
normed field. -/
theorem qPochhammerInf_eq_tauCeti {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a q : 𝕜}
    (hq : ‖q‖ < 1) :
    qPochhammerInf a q = TauCeti.qPochhammerInf a q := by
  rw [qPochhammerInf_def, TauCeti.qPochhammerInf_def]
  have hm_congr : Multipliable fun n : ℕ ↦ 1 - a * q ^ (n + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq a).congr fun n ↦ by rw [mul_comm a]
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - a * q ^ n) hm_congr, pow_zero, mul_one]
  exact congrArg ((1 - a) * ·) (tprod_congr fun n ↦ by rw [mul_comm a])

/-- Analytic Jacobi triple product (`\label{e2.1}`): for `‖a * b‖ < 1` in a complete normed
field `𝕜`, $f(a, b) = (-a; a b)_\infty (-b; a b)_\infty (a b; a b)_\infty$. -/
theorem ramanujanTheta_eq_qPochhammerInf_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    QSeries.ramanujanF a b =
      qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) *
        qPochhammerInf (a * b) (a * b) := by
  rw [QSeries.ramanujanF_eq_qPochhammerInf hab, qPochhammerInf_eq_tauCeti hab,
    qPochhammerInf_eq_tauCeti hab, qPochhammerInf_eq_tauCeti hab]

/-- Formal power-series Jacobi triple product (`\label{e2.1}`): for series `a, b : R⟦X⟧` with
vanishing constant coefficients over a topological commutative ring `R`,
$(ab; ab)_\infty (-a; ab)_\infty (-b; ab)_\infty =
  \sum_{k \in \mathbb{Z}} a^{k(k+1)/2} b^{k(k-1)/2}$. -/
theorem ramanujanTheta_eq_qPochhammerInf_formal {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) *
        (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) =
      ∑' k : ℤ, QAnalogue.jacobiTerm a b k :=
  PowerSeries.jacobi_triple_product ha hb

end JacobiTripleProduct

/-! ### Identities `\eqref{phi}` and `\eqref{phim}` and Invertible Powers $\phi(q)^z$ -/

section RamanujanPhi

open scoped PowerSeries.WithPiTopology

/-- Representation of `ramanujanPhi R` as the bilateral series $\sum_{k \in \mathbb{Z}} q^{k^2}$.
-/
theorem ramanujanPhi_eq_tsum_sq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    ramanujanPhi R = ∑' k : ℤ, (X : R⟦X⟧) ^ k.natAbs ^ 2 :=
  ramanujanPhi_eq_tsum

/-- One-sided expansion `\eqref{phi}`: $\phi(q) = 1 + 2 \sum_{n=1}^\infty q^{n^2}$. -/
theorem ramanujanPhi_eq_one_add_two_smul_tsum_sq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    ramanujanPhi R = 1 + (2 : ℕ) • ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) ^ 2 := by
  set S : R⟦X⟧ := mk fun m ↦ if m = 0 then (0 : R) else if Nat.sqrt m ^ 2 = m then 1 else 0
  have hsum : HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n + 1) ^ 2) S := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m
    simp only [coeff_X_pow]
    change HasSum (fun n : ℕ ↦ if m = (n + 1) ^ 2 then (1 : R) else 0) (coeff m S)
    rw [coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      refine hasSum_zero.congr_fun fun n ↦ ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd h (by positivity)
    · simp only [hm0, ↓reduceIte]
      by_cases hsq : Nat.sqrt m ^ 2 = m
      · simp only [hsq, ↓reduceIte]
        have hpos : 0 < Nat.sqrt m := by
          by_contra hle
          have h0 : Nat.sqrt m = 0 := by omega
          rw [h0] at hsq
          exact hm0 (by omega)
        have hsing : HasSum (fun n : ℕ ↦ if n = Nat.sqrt m - 1 then (1 : R) else 0) 1 :=
          hasSum_ite_eq (Nat.sqrt m - 1) (1 : R)
        refine hsing.congr_fun fun n ↦ ?_
        have hiff : m = (n + 1) ^ 2 ↔ n = Nat.sqrt m - 1 := by
          constructor
          · intro h
            have hsr : Nat.sqrt m = n + 1 := by
              rw [h, Nat.sqrt_eq']
            omega
          · intro h
            rw [h, Nat.sub_add_cancel hpos, hsq]
        simp only [hiff]
      · simp only [hsq, ↓reduceIte]
        refine hasSum_zero.congr_fun fun n ↦ ?_
        split_ifs with h
        · exfalso
          apply hsq
          rw [h, Nat.sqrt_eq']
        · rfl
  rw [hsum.tsum_eq]
  ext m
  rw [map_add, coeff_one, map_nsmul, coeff_mk, coeff_ramanujanPhi, two_smul]
  split_ifs
  · simp
  · norm_num
  · simp

end RamanujanPhi

section RamanujanPhiAlgebra

/-- Euler-product identity `\eqref{phi}`: $\phi(q) = f_2^5 f_1^{-2} f_4^{-2}$. -/
theorem ramanujanPhi_eq_eulerPow (R : Type*) [CommRing R] :
    ramanujanPhi R =
      eulerPow R 2 (NeZero.ne 2) 5 * eulerPow R 1 one_ne_zero (-2) *
        eulerPow R 4 (NeZero.ne 4) (-2) := by
  have hmul : ramanujanPhi R * eulerSeries R 1 one_ne_zero ^ 2 *
      eulerSeries R 4 (NeZero.ne 4) ^ 2 = eulerSeries R 2 (NeZero.ne 2) ^ 5 := by
    rw [eulerSeries_one, eulerSeries_def, eulerSeries_def]
    exact ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
  calc ramanujanPhi R
      = (ramanujanPhi R * eulerSeries R 1 one_ne_zero ^ 2 * eulerSeries R 4 (NeZero.ne 4) ^ 2) *
          (eulerPow R 1 one_ne_zero (-2) * eulerPow R 4 (NeZero.ne 4) (-2)) := by
          rw [← eulerPow_natCast R 1 _ 2, ← eulerPow_natCast R 4 _ 2]
          have heq : (ramanujanPhi R * eulerPow R 1 one_ne_zero ((2 : ℕ) : ℤ) *
              eulerPow R 4 (NeZero.ne 4) ((2 : ℕ) : ℤ)) *
              (eulerPow R 1 one_ne_zero (-2) * eulerPow R 4 (NeZero.ne 4) (-2)) =
              ramanujanPhi R *
                ((eulerPow R 1 one_ne_zero 2 * eulerPow R 1 one_ne_zero (-2)) *
                  (eulerPow R 4 (NeZero.ne 4) 2 * eulerPow R 4 (NeZero.ne 4) (-2))) := by
            norm_num; ring
          rw [heq, eulerPow_mul_neg_cancel, eulerPow_mul_neg_cancel, mul_one, mul_one]
    _ = eulerSeries R 2 (NeZero.ne 2) ^ 5 *
          (eulerPow R 1 one_ne_zero (-2) * eulerPow R 4 (NeZero.ne 4) (-2)) := by rw [hmul]
    _ = eulerPow R 2 (NeZero.ne 2) 5 * eulerPow R 1 one_ne_zero (-2) *
          eulerPow R 4 (NeZero.ne 4) (-2) := by
          rw [← eulerPow_natCast R 2 _ 5, mul_assoc]
          norm_num

/-- Euler-product identity `\eqref{phim}`: $\phi(-q) = f_1^2 f_2^{-1}$. -/
theorem ramanujanPhi_rescale_neg_one_eq_eulerPow (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      eulerPow R 1 one_ne_zero 2 * eulerPow R 2 (NeZero.ne 2) (-1) := by
  have hmul : rescale (-1) (ramanujanPhi R) * eulerSeries R 2 (NeZero.ne 2) =
      eulerSeries R 1 one_ne_zero ^ 2 := by
    rw [eulerSeries_one, eulerSeries_def]
    exact rescale_neg_one_ramanujanPhi_mul
  calc rescale (-1) (ramanujanPhi R)
      = (rescale (-1) (ramanujanPhi R) * eulerSeries R 2 (NeZero.ne 2)) *
          eulerPow R 2 (NeZero.ne 2) (-1) := by
          rw [mul_assoc, ← eulerPow_one R 2 (NeZero.ne 2), eulerPow_mul_neg_cancel, mul_one]
    _ = eulerPow R 1 one_ne_zero 2 * eulerPow R 2 (NeZero.ne 2) (-1) := by
          rw [hmul, ← eulerPow_natCast R 1 _ 2]
          norm_num

/-- Index-equality congruence helper for `eulerPow`. -/
theorem eulerPow_congr_index {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) (z : ℤ) : eulerPow R a ha z = eulerPow R b hb z := by
  subst hab
  rfl

/-- Expanded Euler-product identity for $\phi(q^k) = f_{2k}^5 f_k^{-2} f_{4k}^{-2}$. -/
theorem expand_ramanujanPhi_eq_eulerPow (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    expand k hk (ramanujanPhi R) =
      eulerPow R (2 * k) (mul_ne_zero (NeZero.ne 2) hk) 5 *
        eulerPow R k hk (-2) *
        eulerPow R (4 * k) (mul_ne_zero (NeZero.ne 4) hk) (-2) := by
  rw [ramanujanPhi_eq_eulerPow, map_mul, map_mul, expand_eulerPow, expand_eulerPow,
    expand_eulerPow, eulerPow_congr_index _ (mul_ne_zero (NeZero.ne 2) hk) (mul_comm k 2),
    eulerPow_congr_index _ hk (mul_one k),
    eulerPow_congr_index _ (mul_ne_zero (NeZero.ne 4) hk) (mul_comm k 4)]

/-- The invertible formal theta series $\phi(q) \in R⟦X⟧^\times$. -/
noncomputable def ramanujanPhiUnit (R : Type*) [CommRing R] : R⟦X⟧ˣ :=
  (isUnit_ramanujanPhi R).unit

@[simp]
theorem val_ramanujanPhiUnit (R : Type*) [CommRing R] :
    ((ramanujanPhiUnit R : R⟦X⟧ˣ) : R⟦X⟧) = ramanujanPhi R :=
  IsUnit.unit_spec _

@[simp]
theorem map_ramanujanPhiUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧) (ramanujanPhiUnit R) = ramanujanPhiUnit S := by
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, val_ramanujanPhiUnit, map_ramanujanPhi]

/-- Integer powers $\phi(q)^z \in R⟦X⟧$ ($z \in \mathbb{Z}$), realized via `ramanujanPhiUnit`. -/
noncomputable def ramanujanPhiPow (R : Type*) [CommRing R] (z : ℤ) : R⟦X⟧ :=
  ((ramanujanPhiUnit R ^ z : R⟦X⟧ˣ) : R⟦X⟧)

theorem ramanujanPhiPow_def (R : Type*) [CommRing R] (z : ℤ) :
    ramanujanPhiPow R z = ((ramanujanPhiUnit R ^ z : R⟦X⟧ˣ) : R⟦X⟧) := by
  rfl

@[simp]
theorem ramanujanPhiPow_zero (R : Type*) [CommRing R] :
    ramanujanPhiPow R 0 = 1 := by
  simp [ramanujanPhiPow_def]

@[simp]
theorem ramanujanPhiPow_one (R : Type*) [CommRing R] :
    ramanujanPhiPow R 1 = ramanujanPhi R := by
  simp [ramanujanPhiPow_def]

theorem ramanujanPhiPow_natCast (R : Type*) [CommRing R] (k : ℕ) :
    ramanujanPhiPow R (k : ℤ) = ramanujanPhi R ^ k := by
  rw [ramanujanPhiPow_def, zpow_natCast, Units.val_pow_eq_pow_val, val_ramanujanPhiUnit]

theorem ramanujanPhiPow_add (R : Type*) [CommRing R] (z₁ z₂ : ℤ) :
    ramanujanPhiPow R (z₁ + z₂) = ramanujanPhiPow R z₁ * ramanujanPhiPow R z₂ := by
  rw [ramanujanPhiPow_def, ramanujanPhiPow_def, ramanujanPhiPow_def, zpow_add, Units.val_mul]

theorem ramanujanPhiPow_mul_neg_cancel (R : Type*) [CommRing R] (z : ℤ) :
    ramanujanPhiPow R z * ramanujanPhiPow R (-z) = 1 := by
  rw [← ramanujanPhiPow_add, add_neg_cancel, ramanujanPhiPow_zero]

@[simp]
theorem map_ramanujanPhiPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : ℤ) :
    PowerSeries.map φ (ramanujanPhiPow R z) = ramanujanPhiPow S z := by
  change ((Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧)
    (ramanujanPhiUnit R ^ z) : S⟦X⟧ˣ) : S⟦X⟧) = _
  rw [map_zpow, map_ramanujanPhiUnit, ramanujanPhiPow_def]

@[simp]
theorem constantCoeff_ramanujanPhiPow (R : Type*) [CommRing R] (z : ℤ) :
    constantCoeff (ramanujanPhiPow R z) = 1 := by
  cases z with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, ramanujanPhiPow_natCast, map_pow, constantCoeff_ramanujanPhi,
      one_pow]
  | negSucc k =>
    have h1 : constantCoeff (ramanujanPhiPow R (k + 1 : ℕ) * ramanujanPhiPow R (Int.negSucc k)) =
        1 := by
      rw [← ramanujanPhiPow_add]
      have hz : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hz, ramanujanPhiPow_zero, map_one]
    rw [map_mul, ramanujanPhiPow_natCast, map_pow, constantCoeff_ramanujanPhi, one_pow,
      one_mul] at h1
    exact h1

/-- Euler-unit expression for integer powers $\phi(q)^z = f_2^{5z} f_1^{-2z} f_4^{-2z}$. -/
theorem ramanujanPhiPow_eq_eulerPow (R : Type*) [CommRing R] (z : ℤ) :
    ramanujanPhiPow R z =
      eulerPow R 2 (NeZero.ne 2) (5 * z) * eulerPow R 1 one_ne_zero (-2 * z) *
        eulerPow R 4 (NeZero.ne 4) (-2 * z) := by
  have hu : ramanujanPhiUnit R =
      eulerUnit R 2 (NeZero.ne 2) ^ (5 : ℤ) * eulerUnit R 1 one_ne_zero ^ (-2 : ℤ) *
        eulerUnit R 4 (NeZero.ne 4) ^ (-2 : ℤ) := by
    ext1
    push_cast
    rw [val_ramanujanPhiUnit, ramanujanPhi_eq_eulerPow]
    simp only [eulerPow_def]
  rw [ramanujanPhiPow_def, hu, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  simp only [Units.val_mul, eulerPow_def]

/-- Expanded integer powers $\phi(q^k)^z = f_{2k}^{5z} f_k^{-2z} f_{4k}^{-2z}$. -/
theorem expand_ramanujanPhiPow_eq_eulerPow (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0)
    (z : ℤ) :
    expand k hk (ramanujanPhiPow R z) =
      eulerPow R (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (5 * z) *
        eulerPow R k hk (-2 * z) *
        eulerPow R (4 * k) (mul_ne_zero (NeZero.ne 4) hk) (-2 * z) := by
  rw [ramanujanPhiPow_eq_eulerPow, map_mul, map_mul, expand_eulerPow, expand_eulerPow,
    expand_eulerPow, eulerPow_congr_index _ (mul_ne_zero (NeZero.ne 2) hk) (mul_comm k 2),
    eulerPow_congr_index _ hk (mul_one k),
    eulerPow_congr_index _ (mul_ne_zero (NeZero.ne 4) hk) (mul_comm k 4)]

/-- Expanded `ramanujanPhi R ^ n` matches `expand k hk (ramanujanPhiPow R (n : ℤ))`. -/
theorem expand_ramanujanPhi_zpow (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    expand k hk (ramanujanPhi R) ^ n = expand k hk (ramanujanPhiPow R (n : ℤ)) := by
  rw [ramanujanPhiPow_natCast, map_pow]

end RamanujanPhiAlgebra

/-! ### Frobenius Congruence $f_m^{p^k} \equiv f_{mp}^{p^{k-1}} \pmod{p^k}$ -/

section FrobeniusCongruence

/-- Divisibility form of the Frobenius congruence: for prime `p`, `1 ≤ k`, and
`m ≠ 0`, `C ((p ^ k : ℕ) : R) ∣ f_m ^ (p ^ k) - f_{pm} ^ (p ^ (k - 1))`. -/
theorem C_prime_pow_dvd_eulerSeries_pow (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    {k m : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) :
    C ((p ^ k : ℕ) : R) ∣
      eulerSeries R m hm ^ (p ^ k) -
        eulerSeries R (p * m) (mul_ne_zero hp.ne_zero hm) ^ (p ^ (k - 1)) := by
  rw [eulerSeries_def, eulerSeries_def]
  exact C_prime_pow_dvd_pentagonalSeries_pow R hp hk hm

/-- Equality in `(ZMod (p ^ k))⟦X⟧` for the Frobenius congruence $f_m^{p^k} = f_{pm}^{p^{k-1}}$.
-/
theorem eulerSeries_pow_prime_pow_zmod {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : m ≠ 0) :
    eulerSeries (ZMod (p ^ k)) m hm ^ (p ^ k) =
      eulerSeries (ZMod (p ^ k)) (p * m) (mul_ne_zero hp.ne_zero hm) ^ (p ^ (k - 1)) := by
  rw [eulerSeries_def, eulerSeries_def]
  exact expand_pentagonalSeries_pow_eq_zmod hp hk hm (dvd_refl _)

/-- Integer-power Frobenius congruence in `(ZMod (p ^ k))⟦X⟧`:
$f_m^{z p^k} = f_{mp}^{z p^{k-1}}$ for all `z : ℤ`, prime `p`, `1 ≤ k`, `m ≠ 0`. -/
theorem eulerPow_mul_prime_pow_zmod {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : m ≠ 0)
    (z : ℤ) :
    eulerPow (ZMod (p ^ k)) m hm (z * (p ^ k : ℕ)) =
      eulerPow (ZMod (p ^ k)) (p * m) (mul_ne_zero hp.ne_zero hm) (z * (p ^ (k - 1) : ℕ)) := by
  have hu : eulerUnit (ZMod (p ^ k)) m hm ^ (p ^ k) =
      eulerUnit (ZMod (p ^ k)) (p * m) (mul_ne_zero hp.ne_zero hm) ^ (p ^ (k - 1)) := by
    ext1
    push_cast
    rw [val_eulerUnit, val_eulerUnit]
    exact eulerSeries_pow_prime_pow_zmod hp hk hm
  rw [eulerPow_def, eulerPow_def, mul_comm z (p ^ k : ℕ), mul_comm z (p ^ (k - 1) : ℕ),
    zpow_mul, zpow_mul]
  have hL : eulerUnit (ZMod (p ^ k)) m hm ^ ((p ^ k : ℕ) : ℤ) =
      eulerUnit (ZMod (p ^ k)) m hm ^ (p ^ k) := zpow_natCast _ _
  have hR : eulerUnit (ZMod (p ^ k)) (p * m) (mul_ne_zero hp.ne_zero hm) ^
        ((p ^ (k - 1) : ℕ) : ℤ) =
      eulerUnit (ZMod (p ^ k)) (p * m) (mul_ne_zero hp.ne_zero hm) ^ (p ^ (k - 1)) :=
    zpow_natCast _ _
  rw [hL, hR, hu]

/-- Specialization at `k = 1` over `ZMod p`: $f_m^{pz} = f_{pm}^z = \mathrm{expand}\ p\ (f_m^z)$.
-/
theorem eulerPow_mul_prime_zmod {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (z : ℤ) :
    eulerPow (ZMod p) m hm (z * (p : ℤ)) = expand p hp.ne_zero (eulerPow (ZMod p) m hm z) := by
  have hpow : eulerSeries (ZMod p) m hm ^ p =
      eulerSeries (ZMod p) (p * m) (mul_ne_zero hp.ne_zero hm) := by
    have hd := C_prime_pow_dvd_eulerSeries_pow (ZMod p) hp le_rfl hm
    simp only [pow_one, Nat.sub_self, pow_zero, ZMod.natCast_self, map_zero, zero_dvd_iff,
      sub_eq_zero] at hd
    exact hd
  have hu : eulerUnit (ZMod p) m hm ^ (p : ℤ) =
      eulerUnit (ZMod p) (p * m) (mul_ne_zero hp.ne_zero hm) := by
    ext1
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_eulerUnit, val_eulerUnit, hpow]
  rw [eulerPow_def, mul_comm z (p : ℤ), zpow_mul, hu, ← eulerPow_def, expand_eulerPow]

/-- Coefficientwise integer Frobenius congruence modulo `p ^ k`:
$f_m^{z p^k} \equiv f_{mp}^{z p^{k-1}} \pmod{p^k}$. -/
theorem coeff_eulerPow_mul_prime_pow_modEq {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : m ≠ 0)
    (z : ℤ) (n : ℕ) :
    coeff n (eulerPow ℤ m hm (z * (p ^ k : ℕ))) ≡
      coeff n (eulerPow ℤ (p * m) (mul_ne_zero hp.ne_zero hm) (z * (p ^ (k - 1) : ℕ)))
        [ZMOD (p ^ k : ℕ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := congrArg (coeff n) (eulerPow_mul_prime_pow_zmod hp hk hm z)
  simpa only [← Int.coe_castRingHom, ← coeff_map, map_eulerPow] using h

/-- Frobenius congruence for `ramanujanPhi` modulo prime `p`: $\phi(q)^p = \phi(q^p)$ in
`(ZMod p)⟦X⟧`. -/
theorem ramanujanPhi_pow_prime_zmod {p : ℕ} (hp : p.Prime) :
    ramanujanPhi (ZMod p) ^ p = expand p hp.ne_zero (ramanujanPhi (ZMod p)) := by
  rw [← ramanujanPhiPow_natCast, ramanujanPhiPow_eq_eulerPow, ramanujanPhi_eq_eulerPow,
    map_mul, map_mul, expand_eulerPow, expand_eulerPow, expand_eulerPow,
    eulerPow_mul_prime_zmod hp (NeZero.ne 2) 5,
    eulerPow_mul_prime_zmod hp one_ne_zero (-2),
    eulerPow_mul_prime_zmod hp (NeZero.ne 4) (-2),
    expand_eulerPow, expand_eulerPow, expand_eulerPow]

end FrobeniusCongruence

/-! ### Hirschhorn's 2-Dissection of $f_1^{-2}$ (`\label{ld}`) and `dissect` Helpers -/

section TwoDissection

/-- Hirschhorn's 2-dissection of $f_1^{-2}$ (`\label{ld}`):
$f_1^{-2} = f_8^5 f_2^{-5} f_{16}^{-2} + 2 q f_4^2 f_{16}^2 f_2^{-5} f_8^{-1}$. -/
theorem eulerPow_one_neg_two_two_dissect (R : Type*) [CommRing R] :
    eulerPow R 1 one_ne_zero (-2) =
      eulerPow R 8 (NeZero.ne 8) 5 * eulerPow R 2 (NeZero.ne 2) (-5) *
          eulerPow R 16 (NeZero.ne 16) (-2) +
        (2 : ℕ) • (X * eulerPow R 4 (NeZero.ne 4) 2 * eulerPow R 16 (NeZero.ne 16) 2 *
          eulerPow R 2 (NeZero.ne 2) (-5) * eulerPow R 8 (NeZero.ne 8) (-1)) := by
  have hc1 : constantCoeff (expand 1 one_ne_zero (pentagonalSeries R)) = 1 :=
    constantCoeff_expand_pentagonalSeries 1 one_ne_zero
  have hc2 := constantCoeff_expand_pentagonalSeries (R := R) 2 (NeZero.ne 2)
  have hc8 := constantCoeff_expand_pentagonalSeries (R := R) 8 (NeZero.ne 8)
  have hc16 := constantCoeff_expand_pentagonalSeries (R := R) 16 (NeZero.ne 16)
  have hinv : ∀ (m : ℕ) (hm : m ≠ 0) (k : ℕ),
      constantCoeff (expand m hm (pentagonalSeries R)) = 1 →
      invOfUnit (expand m hm (pentagonalSeries R)) 1 ^ k = eulerPow R m hm (-(k : ℤ)) := by
    intro m hm k hc
    apply (isUnit_eulerSeries R m hm).pow k |>.mul_right_cancel
    rw [eulerSeries_def, ← mul_pow, invOfUnit_mul _ 1 hc, one_pow,
      ← eulerSeries_def, ← eulerPow_natCast, eulerPow_neg_mul_cancel]
  have h1 : invOfUnit (pentagonalSeries R) 1 ^ 2 = eulerPow R 1 one_ne_zero (-2) := by
    have h1' := hinv 1 one_ne_zero 2 hc1
    rw [expand_one, AlgHom.id_apply] at h1'
    exact h1'
  have h := invOfUnit_pentagonalSeries_sq_two_dissect R
  rw [h1, hinv 2 (NeZero.ne 2) 5 hc2, hinv 16 (NeZero.ne 16) 2 hc16,
    show invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 =
      invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 ^ 1 by rw [pow_one],
    hinv 8 (NeZero.ne 8) 1 hc8] at h
  simp only [← eulerSeries_def, ← eulerPow_natCast] at h
  exact_mod_cast h

/-- Explicit `expand 2` 2-dissection form of `\label{ld}`:
$f_1^{-2} = \mathrm{expand}\ 2\ (f_4^5 f_1^{-5} f_8^{-2}) +
  X \cdot \mathrm{expand}\ 2\ (2 f_2^2 f_8^2 f_1^{-5} f_4^{-1})$. -/
theorem eulerPow_one_neg_two_expand_two (R : Type*) [CommRing R] :
    eulerPow R 1 one_ne_zero (-2) =
      expand 2 (NeZero.ne 2)
          (eulerPow R 4 (NeZero.ne 4) 5 * eulerPow R 1 one_ne_zero (-5) *
            eulerPow R 8 (NeZero.ne 8) (-2)) +
        X * expand 2 (NeZero.ne 2)
          ((2 : ℕ) • (eulerPow R 2 (NeZero.ne 2) 2 * eulerPow R 8 (NeZero.ne 8) 2 *
            eulerPow R 1 one_ne_zero (-5) * eulerPow R 4 (NeZero.ne 4) (-1))) := by
  rw [eulerPow_one_neg_two_two_dissect]
  simp only [map_nsmul, map_mul, expand_eulerPow, mul_assoc]
  rw [mul_smul_comm]

/-- Even 2-dissection kills odd powers of `X` times `expand 2 g`. -/
@[simp]
theorem dissect_two_zero_X_pow_mul_expand_two {R : Type*} [CommRing R] (m : ℕ) (g : R⟦X⟧) :
    dissect 2 0 (X ^ m * expand 2 (NeZero.ne 2) g) =
      if Even m then X ^ (m / 2) * g else 0 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hev : Even (2 * k) := ⟨k, two_mul k⟩
    simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left _ zero_lt_two]
    have hpow : (X : R⟦X⟧) ^ (2 * k) = expand 2 (NeZero.ne 2) (X ^ k) := by
      rw [pow_mul, map_pow, expand_X]
    rw [hpow, ← map_mul, dissect_expand_zero]
  · have hnot : ¬ Even (2 * k + 1) := by
      rintro ⟨t, ht⟩
      omega
    simp only [hnot, ↓reduceIte]
    have hpow : (X : R⟦X⟧) ^ (2 * k + 1) = X * expand 2 (NeZero.ne 2) (X ^ k) := by
      rw [pow_succ', pow_mul, map_pow, expand_X]
    rw [hpow, mul_assoc, ← map_mul]
    exact dissect_two_zero_of_eq (g := 0) (h := X ^ k * g) (by rw [map_zero, zero_add])

/-- Odd 2-dissection kills even powers of `X` times `expand 2 g` and shifts odd powers. -/
@[simp]
theorem dissect_two_one_X_pow_mul_expand_two {R : Type*} [CommRing R] (m : ℕ) (g : R⟦X⟧) :
    dissect 2 1 (X ^ m * expand 2 (NeZero.ne 2) g) =
      if Even m then 0 else X ^ (m / 2) * g := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hev : Even (2 * k) := ⟨k, two_mul k⟩
    simp only [hev, ↓reduceIte]
    have hpow : (X : R⟦X⟧) ^ (2 * k) = expand 2 (NeZero.ne 2) (X ^ k) := by
      rw [pow_mul, map_pow, expand_X]
    rw [hpow, ← map_mul, dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide)]
  · have hnot : ¬ Even (2 * k + 1) := by
      rintro ⟨t, ht⟩
      omega
    simp only [hnot, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
    have hpow : (X : R⟦X⟧) ^ (2 * k + 1) = X * expand 2 (NeZero.ne 2) (X ^ k) := by
      rw [pow_succ', pow_mul, map_pow, expand_X]
    rw [hpow, mul_assoc, ← map_mul]
    exact dissect_two_one_of_eq (g := 0) (h := X ^ k * g) (by rw [map_zero, zero_add])

/-- If `dissect m r f = 0` in `(ZMod d)⟦X⟧`, then `coeff (m * n + r) f = 0`. -/
theorem coeff_eq_zero_of_dissect_eq_zero {R : Type*} [Semiring R] {m r : ℕ} {f : R⟦X⟧}
    (h : dissect m r f = 0) (n : ℕ) : coeff (m * n + r) f = 0 := by
  have hc := congrArg (coeff n) h
  rwa [coeff_dissect, map_zero] at hc

/-- Extracting `ZMOD d` congruences on arithmetic progressions `m * n + r` from `dissect` over
`ZMod d`. -/
theorem modEq_zero_of_dissect_zmod_eq_zero {d m r : ℕ} {f : ℤ⟦X⟧}
    (h : dissect m r (PowerSeries.map (Int.castRingHom (ZMod d)) f) = 0) (n : ℕ) :
    coeff (m * n + r) f ≡ 0 [ZMOD (d : ℕ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  have h1 := coeff_eq_zero_of_dissect_eq_zero h n
  rwa [coeff_map] at h1

end TwoDissection

/-! ### Repaired Lemma 2.2 (`\label{lmodp}`) -/

section LemmaTwoTwo

/-- General Euler-series product $\prod_{i=1}^j f_{\alpha_i}^{\gamma_i} /
\prod_{i=1}^k f_{\beta_i}^{\delta_i}$ in `R⟦X⟧`, allowing integer exponents. -/
noncomputable def eulerProd (R : Type*) [CommRing R] {j k : ℕ}
    (α : Fin j → ℕ) (hα : ∀ i, α i ≠ 0) (γ : Fin j → ℤ)
    (β : Fin k → ℕ) (hβ : ∀ i, β i ≠ 0) (δ : Fin k → ℤ) : R⟦X⟧ :=
  (∏ i : Fin j, eulerPow R (α i) (hα i) (γ i)) *
    (∏ i : Fin k, eulerPow R (β i) (hβ i) (-δ i))

theorem eulerProd_def (R : Type*) [CommRing R] {j k : ℕ}
    (α : Fin j → ℕ) (hα : ∀ i, α i ≠ 0) (γ : Fin j → ℤ)
    (β : Fin k → ℕ) (hβ : ∀ i, β i ≠ 0) (δ : Fin k → ℤ) :
    eulerProd R α hα γ β hβ δ =
      (∏ i : Fin j, eulerPow R (α i) (hα i) (γ i)) *
        (∏ i : Fin k, eulerPow R (β i) (hβ i) (-δ i)) := by
  rfl

@[simp]
theorem map_eulerProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {j k : ℕ}
    (α : Fin j → ℕ) (hα : ∀ i, α i ≠ 0) (γ : Fin j → ℤ)
    (β : Fin k → ℕ) (hβ : ∀ i, β i ≠ 0) (δ : Fin k → ℤ) :
    PowerSeries.map φ (eulerProd R α hα γ β hβ δ) = eulerProd S α hα γ β hβ δ := by
  simp [eulerProd_def]

/-- Core `ZMod p` shift invariance: multiplying a series `A : (ZMod p)⟦X⟧` satisfying
`dissect (p ^ lam) C A = 0` by `expand (p ^ lam) _ g` preserves `dissect (p ^ lam) C _ = 0`. -/
private lemma dissect_mul_expand_eq_zero {R : Type*} [CommRing R] {M C : ℕ} (hM : M ≠ 0)
    (hCM : C < M) {A g : R⟦X⟧} (hA : dissect M C A = 0) :
    dissect M C (A * expand M hM g) = 0 := by
  rw [dissect_mul_expand hM hCM, hA, zero_mul]

private lemma eulerPow_zmod_prime_pow {p lam m : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam)
    (hm : m ≠ 0) (z : ℤ) :
    eulerPow (ZMod p) m hm (z * (p ^ lam : ℕ)) =
      expand (p ^ lam) (pow_ne_zero lam hp.ne_zero) (eulerPow (ZMod p) m hm z) := by
  induction lam generalizing m z with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa only [zero_add, pow_one] using eulerPow_mul_prime_zmod hp hm z
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hstep := eulerPow_mul_prime_zmod hp hm (z * (p ^ t : ℕ))
      have hexp : expand (p ^ (t + 1)) (pow_ne_zero (t + 1) hp.ne_zero)
          (eulerPow (ZMod p) m hm z) =
          expand p hp.ne_zero
            (expand (p ^ t) (pow_ne_zero t hp.ne_zero) (eulerPow (ZMod p) m hm z)) := by
        rw [← expand_mul, expand_eulerPow, expand_eulerPow]
        exact eulerPow_congr_index _ _ (by ring) _
      conv_lhs => rw [pow_succ, Nat.cast_mul, ← mul_assoc]
      rw [hstep, ih ht1 hm z, ← hexp]

/-- Repaired Euler-product prime-power shift congruence (`\label{lmodp}`): if
$A(q) = \prod_{i=1}^j f_{\alpha_i}^{\gamma_i} / \prod_{i=1}^k f_{\beta_i}^{\delta_i}$ satisfies
$A(p^\lambda m + C) \equiv 0 \pmod p$ for all $m \ge 0$ (where $0 \le C < p^\lambda$), then
shifting the exponents by $a_i p^\lambda$ and $b_i p^\lambda$ ($a_i, b_i \in \mathbb{Z}$) yields
$B(p^\lambda n + C) \equiv 0 \pmod p$ for all $n \ge 0$. -/
theorem eulerProd_dvd_prime_shift_modEq {p lam C j k : ℕ} (hp : p.Prime) (hlam : 1 ≤ lam)
    (hCp : C ≤ p ^ lam - 1)
    (α : Fin j → ℕ) (hα : ∀ i, α i ≠ 0) (γ : Fin j → ℤ) (a : Fin j → ℤ)
    (β : Fin k → ℕ) (hβ : ∀ i, β i ≠ 0) (δ : Fin k → ℤ) (b : Fin k → ℤ)
    (hA : ∀ m : ℕ,
      coeff (p ^ lam * m + C) (eulerProd ℤ α hα γ β hβ δ) ≡ 0 [ZMOD (p : ℕ)]) :
    ∀ n : ℕ,
      coeff (p ^ lam * n + C)
          (eulerProd ℤ α hα (fun i ↦ a i * (p ^ lam : ℕ) + γ i)
            β hβ (fun i ↦ b i * (p ^ lam : ℕ) + δ i)) ≡ 0 [ZMOD (p : ℕ)] := by
  have hplam0 : p ^ lam ≠ 0 := pow_ne_zero lam hp.ne_zero
  have hClt : C < p ^ lam := by
    have hp1 : 1 ≤ p ^ lam := Nat.one_le_pow lam p hp.pos
    omega
  set A := eulerProd (ZMod p) α hα γ β hβ δ
  set B := eulerProd (ZMod p) α hα (fun i ↦ a i * (p ^ lam : ℕ) + γ i)
    β hβ (fun i ↦ b i * (p ^ lam : ℕ) + δ i)
  have hdisA : dissect (p ^ lam) C A = 0 := by
    ext m
    rw [coeff_dissect, map_zero]
    have hm := hA m
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] at hm
    simpa only [← Int.coe_castRingHom, ← coeff_map, map_eulerProd] using hm
  have hB : B = A * expand (p ^ lam) hplam0
      ((∏ i : Fin j, eulerPow (ZMod p) (α i) (hα i) (a i)) *
        (∏ i : Fin k, eulerPow (ZMod p) (β i) (hβ i) (-b i))) := by
    have h1 : (∏ i : Fin j, eulerPow (ZMod p) (α i) (hα i) (a i * (p ^ lam : ℕ) + γ i)) =
        (∏ i : Fin j, eulerPow (ZMod p) (α i) (hα i) (γ i)) *
          expand (p ^ lam) hplam0 (∏ i : Fin j, eulerPow (ZMod p) (α i) (hα i) (a i)) := by
      have ht : ∀ i : Fin j, eulerPow (ZMod p) (α i) (hα i) (a i * (p ^ lam : ℕ) + γ i) =
          eulerPow (ZMod p) (α i) (hα i) (γ i) *
            expand (p ^ lam) hplam0 (eulerPow (ZMod p) (α i) (hα i) (a i)) := fun i ↦ by
        rw [eulerPow_add, mul_comm, eulerPow_zmod_prime_pow hp hlam]
      simp_rw [ht, Finset.prod_mul_distrib, ← map_prod]
    have h2 : (∏ i : Fin k, eulerPow (ZMod p) (β i) (hβ i) (-(b i * (p ^ lam : ℕ) + δ i))) =
        (∏ i : Fin k, eulerPow (ZMod p) (β i) (hβ i) (-δ i)) *
          expand (p ^ lam) hplam0 (∏ i : Fin k, eulerPow (ZMod p) (β i) (hβ i) (-b i)) := by
      have ht : ∀ i : Fin k, eulerPow (ZMod p) (β i) (hβ i) (-(b i * (p ^ lam : ℕ) + δ i)) =
          eulerPow (ZMod p) (β i) (hβ i) (-δ i) *
            expand (p ^ lam) hplam0 (eulerPow (ZMod p) (β i) (hβ i) (-b i)) := fun i ↦ by
        rw [show -(b i * (p ^ lam : ℕ) + δ i) = (-b i) * (p ^ lam : ℕ) + (-δ i) by ring,
          eulerPow_add, mul_comm, eulerPow_zmod_prime_pow hp hlam]
      simp_rw [ht, Finset.prod_mul_distrib, ← map_prod]
    dsimp only [B, A]
    rw [eulerProd_def, eulerProd_def, h1, h2, map_mul]
    ring
  have hdisB : dissect (p ^ lam) C B = 0 := by
    rw [hB]
    exact dissect_mul_expand_eq_zero hplam0 hClt hdisA
  intro n
  have hn := congrArg (coeff n) hdisB
  rw [coeff_dissect, map_zero] at hn
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  simpa only [← Int.coe_castRingHom, ← coeff_map, map_eulerProd] using hn

end LemmaTwoTwo

/-! ### 2-Adic Binomial Divisibility and $\phi(q)^{2^k}$ Congruences -/

section TwoPowerHelpers

/-- The non-constant indicator tail $\sum_{n=1}^\infty q^{n^2}$ of $\phi(q) = 1 + 2 A(q)$. -/
noncomputable def phiTail (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ if n = 0 then (0 : R) else if Nat.sqrt n ^ 2 = n then 1 else 0

theorem phiTail_def (R : Type*) [Semiring R] :
    phiTail R = mk fun n ↦ if n = 0 then (0 : R) else if Nat.sqrt n ^ 2 = n then 1 else 0 := by
  rfl

@[simp]
theorem coeff_phiTail (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (phiTail R) = if n = 0 then (0 : R) else if Nat.sqrt n ^ 2 = n then 1 else 0 := by
  rw [phiTail_def, coeff_mk]

@[simp]
theorem map_phiTail {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (phiTail R) = phiTail S := by
  ext n
  simp only [coeff_map, coeff_phiTail]
  split_ifs <;> simp

theorem ramanujanPhi_eq_one_add_two_mul_phiTail (R : Type*) [CommRing R] :
    ramanujanPhi R = 1 + C (2 : R) * phiTail R := by
  ext n
  rw [coeff_ramanujanPhi, map_add, coeff_one, coeff_C_mul, coeff_phiTail]
  split_ifs <;> ring

theorem ramanujanPhi_eq_one_add_two_nsmul_phiTail (R : Type*) [CommRing R] :
    ramanujanPhi R = 1 + (2 : ℕ) • phiTail R := by
  rw [ramanujanPhi_eq_one_add_two_mul_phiTail, show (2 : R) = 1 + 1 by norm_num, map_add,
    map_one, add_mul, one_mul, two_smul]

/-- For `2 ^ k ∣ M` and `1 ≤ m`, `2 ^ (k + 1) ∣ M.choose m * 2 ^ m`. -/
theorem two_pow_dvd_choose_mul_two_pow {k M m : ℕ} (hM : 2 ^ k ∣ M) (hm : 1 ≤ m) :
    2 ^ (k + 1) ∣ M.choose m * 2 ^ m :=
  Nat.two_pow_dvd_choose_mul_pow_of_ge_one hM hm

/-- For `2 ^ k ∣ M` and `1 ≤ m`, `2 ^ (k + 1) ∣ M.choose (2 * m) * 2 ^ (2 * m)`. -/
theorem two_pow_dvd_choose_two_mul_mul_pow {k M m : ℕ} (hM : 2 ^ k ∣ M) (hm : 1 ≤ m) :
    2 ^ (k + 1) ∣ M.choose (2 * m) * 2 ^ (2 * m) :=
  two_pow_dvd_choose_mul_two_pow hM (by omega)

/-- For `2 ^ k ∣ M` and `1 ≤ m`, `2 ^ (k + 1) ∣ (M + 1).choose (2 * m) * 2 ^ (2 * m)`. -/
theorem two_pow_dvd_choose_succ_two_mul_mul_pow {k M m : ℕ} (hM : 2 ^ k ∣ M) (hm : 1 ≤ m) :
    2 ^ (k + 1) ∣ (M + 1).choose (2 * m) * 2 ^ (2 * m) := by
  have hpasc : (M + 1).choose (2 * m) = M.choose (2 * m) + M.choose (2 * m - 1) := by
    cases hm2 : 2 * m with
    | zero => omega
    | succ t =>
      rw [Nat.choose_succ_succ, Nat.succ_sub_one, add_comm]
  rw [hpasc, add_mul]
  refine dvd_add (two_pow_dvd_choose_two_mul_mul_pow hM hm) ?_
  have hodd : 2 ^ k ∣ M.choose (2 * m - 1) := by
    have hcop : Nat.Coprime (2 ^ k) (2 * m - 1) :=
      Nat.Coprime.pow_left k (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega))
    rcases eq_or_ne M 0 with rfl | hM0
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact dvd_zero _
    · have hmul : (2 * m - 1) * M.choose (2 * m - 1) = M * (M - 1).choose (2 * m - 2) := by
        have h := Nat.add_one_mul_choose_eq (M - 1) (2 * m - 2)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hM0),
          show 2 * m - 2 + 1 = 2 * m - 1 by omega] at h
        simpa [mul_comm] using h.symm
      exact hcop.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_of_dvd_left hM _)
  have h2m : 2 ^ 1 ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 (by omega)
  rw [pow_add]
  exact mul_dvd_mul hodd h2m

/-- For `2 ^ k ∣ M` and `1 ≤ m`, `2 ^ (k + 1) ∣ M.choose (2 * m + 1) * 2 ^ (2 * m)`. -/
theorem two_pow_dvd_choose_two_mul_succ_mul_pow {k M m : ℕ} (hM : 2 ^ k ∣ M) (hm : 1 ≤ m) :
    2 ^ (k + 1) ∣ M.choose (2 * m + 1) * 2 ^ (2 * m) := by
  have hodd : 2 ^ k ∣ M.choose (2 * m + 1) := by
    have hcop : Nat.Coprime (2 ^ k) (2 * m + 1) :=
      Nat.Coprime.pow_left k (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega))
    rcases eq_or_ne M 0 with rfl | hM0
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact dvd_zero _
    · have hmul : (2 * m + 1) * M.choose (2 * m + 1) = M * (M - 1).choose (2 * m) := by
        have h := Nat.add_one_mul_choose_eq (M - 1) (2 * m)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hM0)] at h
        simpa [mul_comm] using h.symm
      exact hcop.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_of_dvd_left hM _)
  have h2m : 2 ^ 1 ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 (by omega)
  rw [pow_add]
  exact mul_dvd_mul hodd h2m

/-- For `2 ^ k ∣ M` and `1 ≤ m`, `2 ^ (k + 1) ∣ (M + 1).choose (2 * m + 1) * 2 ^ (2 * m)`. -/
theorem two_pow_dvd_choose_succ_two_mul_succ_mul_pow {k M m : ℕ} (hM : 2 ^ k ∣ M) (hm : 1 ≤ m) :
    2 ^ (k + 1) ∣ (M + 1).choose (2 * m + 1) * 2 ^ (2 * m) := by
  rw [Nat.choose_succ_succ, add_mul]
  exact dvd_add (two_pow_dvd_choose_two_mul_mul_pow hM hm)
    (two_pow_dvd_choose_two_mul_succ_mul_pow hM hm)

/-- Lifting `(1 + 2 * a) ^ 2 ≡ 1 (mod 2^(k+2))` from `a ≡ 0 (mod 2^k)` in any commutative ring.
-/
theorem one_add_two_mul_pow_two_pow_dvd (R : Type*) [CommRing R] (a : R) (k : ℕ) :
    ((2 ^ (k + 1) : ℕ) : R) ∣ (1 + 2 * a) ^ (2 ^ k) - 1 := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, add_sub_cancel_left]
    exact dvd_mul_right _ _
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hpow : (1 + 2 * a) ^ (2 ^ k) = 1 + ((2 ^ (k + 1) : ℕ) : R) * c := by
      linear_combination hc
    conv_rhs => rw [pow_succ, pow_mul, hpow]
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hexp : (1 + ((2 ^ (k + 1) : ℕ) : R) * c) ^ 2 - 1 =
        ((2 ^ (k + 1) : ℕ) : R) * 2 * (c + ((2 ^ k : ℕ) : R) * c ^ 2) := by
      push_cast
      ring
    rw [hexp]
    exact dvd_mul_right _ _

/-- Next-level 2-adic expansion: for `1 ≤ k`,
$2^{k+2} \mid (1 + 2a)^{2^k} - (1 + 2^{k+1}(a + a^2))$. -/
theorem one_add_two_mul_pow_two_pow_sub_dvd (R : Type*) [CommRing R] (a : R) {k : ℕ}
    (hk : 1 ≤ k) :
    ((2 ^ (k + 2) : ℕ) : R) ∣
      (1 + 2 * a) ^ (2 ^ k) - (1 + ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 : (1 + 2 * a) ^ (2 ^ 1) - (1 + ((2 ^ (1 + 1) : ℕ) : R) * (a + a ^ 2)) = 0 := by
      push_cast
      ring
    rw [h0]
    exact dvd_zero _
  | succ k hk ih =>
    obtain ⟨c, hc⟩ := ih
    have hpow : (1 + 2 * a) ^ (2 ^ k) =
        1 + ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2) + ((2 ^ (k + 2) : ℕ) : R) * c := by
      linear_combination hc
    have hpow_le : k + 3 ≤ 2 * (k + 1) := by omega
    have hexp2 : ∃ d : R,
        ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2) ^ 2 * ((2 ^ (k + 1) : ℕ) : R) =
          ((2 ^ (k + 3) : ℕ) : R) * d := by
      have hd : 2 ^ (k + 3) ∣ 2 ^ (2 * (k + 1)) := Nat.pow_dvd_pow 2 hpow_le
      obtain ⟨q, hq⟩ := hd
      refine ⟨(q : R) * (a + a ^ 2) ^ 2, ?_⟩
      have hqN : 2 ^ (k + 1) * 2 ^ (k + 1) = 2 ^ (k + 3) * q := by
        rw [← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by omega, hq]
      have hqR : ((2 ^ (k + 1) : ℕ) : R) * ((2 ^ (k + 1) : ℕ) : R) =
          ((2 ^ (k + 3) : ℕ) : R) * (q : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hqN]
      calc ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2) ^ 2 * ((2 ^ (k + 1) : ℕ) : R)
          = (((2 ^ (k + 1) : ℕ) : R) * ((2 ^ (k + 1) : ℕ) : R)) * (a + a ^ 2) ^ 2 := by ring
        _ = ((2 ^ (k + 3) : ℕ) : R) * ((q : R) * (a + a ^ 2) ^ 2) := by rw [hqR]; ring
    obtain ⟨d, hd⟩ := hexp2
    conv_rhs => rw [pow_succ, pow_mul, hpow]
    have hdiff : (1 + ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2) +
          ((2 ^ (k + 2) : ℕ) : R) * c) ^ 2 -
          (1 + ((2 ^ ((k + 1) + 1) : ℕ) : R) * (a + a ^ 2)) =
        ((2 ^ ((k + 1) + 2) : ℕ) : R) *
          (c + ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2) * c +
            ((2 ^ (k + 1) : ℕ) : R) * c ^ 2) +
        ((2 ^ (k + 1) : ℕ) : R) * (a + a ^ 2) ^ 2 * ((2 ^ (k + 1) : ℕ) : R) := by
      push_cast
      ring
    rw [hdiff, show ((k + 1) + 2) = k + 3 by rfl, hd, ← mul_add]
    exact dvd_mul_right _ _

/-- In `(ZMod (2 ^ (k + 1)))⟦X⟧`, `ramanujanPhi (ZMod (2 ^ (k + 1))) ^ (2 ^ k) = 1`. -/
theorem ramanujanPhi_pow_two_pow_zmod (k : ℕ) :
    ramanujanPhi (ZMod (2 ^ (k + 1))) ^ (2 ^ k) = 1 := by
  have hdvd := one_add_two_mul_pow_two_pow_dvd ℤ⟦X⟧ (phiTail ℤ) k
  have hc2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := by simp
  rw [hc2, ← ramanujanPhi_eq_one_add_two_mul_phiTail] at hdvd
  have hmap := map_dvd (PowerSeries.map (Int.castRingHom (ZMod (2 ^ (k + 1))))).toMonoidHom hdvd
  change PowerSeries.map (Int.castRingHom (ZMod (2 ^ (k + 1)))) (C ((2 ^ (k + 1) : ℕ) : ℤ)) ∣
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ (k + 1))))
        (ramanujanPhi ℤ ^ (2 ^ k) - 1) at hmap
  have hzero : PowerSeries.map (Int.castRingHom (ZMod (2 ^ (k + 1))))
      (C ((2 ^ (k + 1) : ℕ) : ℤ)) = 0 := by
    rw [map_C, eq_intCast, Int.cast_natCast, ZMod.natCast_self, map_zero]
  rw [hzero, zero_dvd_iff, map_sub, map_pow, map_one, map_ramanujanPhi, sub_eq_zero] at hmap
  exact hmap

/-- Integer-power version in `(ZMod (2 ^ (k + 1)))⟦X⟧`:
`ramanujanPhiPow (ZMod (2 ^ (k + 1))) (z * (2 ^ k : ℕ)) = 1`. -/
theorem ramanujanPhiPow_mul_two_pow_zmod (k : ℕ) (z : ℤ) :
    ramanujanPhiPow (ZMod (2 ^ (k + 1))) (z * (2 ^ k : ℕ)) = 1 := by
  have hu : ramanujanPhiUnit (ZMod (2 ^ (k + 1))) ^ ((2 ^ k : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]
    ext1
    rw [Units.val_pow_eq_pow_val, val_ramanujanPhiUnit, Units.val_one,
      ramanujanPhi_pow_two_pow_zmod]
  rw [ramanujanPhiPow_def, mul_comm z ((2 ^ k : ℕ) : ℤ), zpow_mul, hu, one_zpow, Units.val_one]

/-- Dilated version in `(ZMod (2 ^ (k + 1)))⟦X⟧`:
`expand m hm (ramanujanPhi (ZMod (2 ^ (k + 1)))) ^ (2 ^ k) = 1`. -/
private lemma expand_ramanujanPhi_pow_two_pow_zmod (k m : ℕ) (hm : m ≠ 0) :
    expand m hm (ramanujanPhi (ZMod (2 ^ (k + 1)))) ^ (2 ^ k) = 1 := by
  rw [← map_pow, ramanujanPhi_pow_two_pow_zmod, map_one]

/-- Dilated integer-power version in `(ZMod (2 ^ (k + 1)))⟦X⟧`:
`expand m hm (ramanujanPhiPow (ZMod (2 ^ (k + 1))) (z * (2 ^ k : ℕ))) = 1`. -/
theorem expand_ramanujanPhiPow_mul_two_pow_zmod (k m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    expand m hm (ramanujanPhiPow (ZMod (2 ^ (k + 1))) (z * (2 ^ k : ℕ))) = 1 := by
  rw [ramanujanPhiPow_mul_two_pow_zmod, map_one]

/-- Next-level 2-adic integer-power formula in `(ZMod (2 ^ (k + 2)))⟦X⟧` for `1 ≤ k`:
$\phi(q)^{z \cdot 2^k} = 1 + (z \cdot 2^{k+1}) \cdot (A(q) + A(q^2))$ where
$A(q) = \sum_{n=1}^\infty q^{n^2}$. -/
theorem ramanujanPhiPow_mul_two_pow_zmod_succ {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    ramanujanPhiPow (ZMod (2 ^ (k + 2))) (z * (2 ^ k : ℕ)) =
      1 + C ((z * (2 ^ (k + 1) : ℕ) : ℤ) : ZMod (2 ^ (k + 2))) *
        (phiTail (ZMod (2 ^ (k + 2))) +
          expand 2 (NeZero.ne 2) (phiTail (ZMod (2 ^ (k + 2))))) := by
  set R := ZMod (2 ^ (k + 2))
  set B : R⟦X⟧ := phiTail R + expand 2 (NeZero.ne 2) (phiTail R)
  set y : R⟦X⟧ := C ((2 ^ (k + 1) : ℕ) : R) * B
  have hdvd1 := one_add_two_mul_pow_two_pow_sub_dvd ℤ⟦X⟧ (phiTail ℤ) hk
  have hc2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := by simp
  rw [hc2, ← ramanujanPhi_eq_one_add_two_mul_phiTail] at hdvd1
  have hdvd2 : C (2 : ℤ) ∣ phiTail ℤ ^ 2 - expand 2 (NeZero.ne 2) (phiTail ℤ) := by
    simpa only [pow_one, Nat.sub_self, pow_zero, Nat.cast_ofNat] using
      C_prime_pow_dvd_pow_sub_expand_pow Nat.prime_two le_rfl (phiTail ℤ)
  have hdvd3 : C ((2 ^ (k + 2) : ℕ) : ℤ) ∣
      C ((2 ^ (k + 1) : ℕ) : ℤ) * (phiTail ℤ ^ 2 - expand 2 (NeZero.ne 2) (phiTail ℤ)) := by
    have hmul := mul_dvd_mul_left (C ((2 ^ (k + 1) : ℕ) : ℤ)) hdvd2
    rwa [← map_mul, show ((2 ^ (k + 1) : ℕ) : ℤ) * 2 = ((2 ^ (k + 2) : ℕ) : ℤ) by
      push_cast; ring] at hmul
  have hdvd : C ((2 ^ (k + 2) : ℕ) : ℤ) ∣
      ramanujanPhi ℤ ^ (2 ^ k) -
        (1 + C ((2 ^ (k + 1) : ℕ) : ℤ) * (phiTail ℤ + expand 2 (NeZero.ne 2) (phiTail ℤ))) := by
    have hdiff : ramanujanPhi ℤ ^ (2 ^ k) -
          (1 + C ((2 ^ (k + 1) : ℕ) : ℤ) * (phiTail ℤ + expand 2 (NeZero.ne 2) (phiTail ℤ))) =
        (ramanujanPhi ℤ ^ (2 ^ k) -
          (1 + ((2 ^ (k + 1) : ℕ) : ℤ⟦X⟧) * (phiTail ℤ + phiTail ℤ ^ 2))) +
          C ((2 ^ (k + 1) : ℕ) : ℤ) * (phiTail ℤ ^ 2 - expand 2 (NeZero.ne 2) (phiTail ℤ)) := by
      simp only [eq_intCast, Int.cast_natCast]
      ring
    rw [hdiff]
    refine dvd_add ?_ hdvd3
    simpa only [eq_intCast, Int.cast_natCast] using hdvd1
  have hbase : ramanujanPhi R ^ (2 ^ k) = 1 + y := by
    have hmap := map_dvd (PowerSeries.map (Int.castRingHom R)).toMonoidHom hdvd
    change PowerSeries.map (Int.castRingHom R) (C ((2 ^ (k + 2) : ℕ) : ℤ)) ∣
        PowerSeries.map (Int.castRingHom R) (ramanujanPhi ℤ ^ (2 ^ k) -
          (1 + C ((2 ^ (k + 1) : ℕ) : ℤ) *
            (phiTail ℤ + expand 2 (NeZero.ne 2) (phiTail ℤ)))) at hmap
    have hzero : PowerSeries.map (Int.castRingHom R) (C ((2 ^ (k + 2) : ℕ) : ℤ)) = 0 := by
      rw [map_C, eq_intCast, Int.cast_natCast, ZMod.natCast_self, map_zero]
    rw [hzero, zero_dvd_iff, map_sub, map_pow, map_add, map_one, map_mul, map_C, map_add,
      map_ramanujanPhi, map_phiTail, PowerSeries.map_expand, map_phiTail, eq_intCast,
      Int.cast_natCast, sub_eq_zero] at hmap
    exact hmap
  have hy2 : y ^ 2 = 0 := by
    have hc : ((2 ^ (k + 1) : ℕ) : R) * ((2 ^ (k + 1) : ℕ) : R) = 0 := by
      have hd2 : 2 ^ (k + 2) ∣ 2 ^ (k + 1) * 2 ^ (k + 1) := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd2
    calc y ^ 2 = C (((2 ^ (k + 1) : ℕ) : R) * ((2 ^ (k + 1) : ℕ) : R)) * B ^ 2 := by
          dsimp only [y]; rw [map_mul]; ring
      _ = 0 := by rw [hc, map_zero, zero_mul]
  have hpow_nat : ∀ n : ℕ, (1 + y) ^ n = 1 + C ((n : ℕ) : R) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      calc (1 + C ((n : ℕ) : R) * y) * (1 + y)
          = 1 + (C ((n : ℕ) : R) + 1) * y + C (n : R) * y ^ 2 := by ring
        _ = 1 + C (((n + 1 : ℕ) : R)) * y := by
          rw [hy2, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, map_add, map_one]
  have hinv_nat : ∀ n : ℕ, (1 - y) ^ n = 1 - C ((n : ℕ) : R) * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      calc (1 - C ((n : ℕ) : R) * y) * (1 - y)
          = 1 - (C ((n : ℕ) : R) + 1) * y + C (n : R) * y ^ 2 := by ring
        _ = 1 - C (((n + 1 : ℕ) : R)) * y := by
          rw [hy2, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, map_add, map_one]
  set u := ramanujanPhiUnit R ^ ((2 ^ k : ℕ) : ℤ)
  have huval : (u : R⟦X⟧) = 1 + y := by
    dsimp only [u]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_ramanujanPhiUnit, hbase]
  have huinv : ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 - y := by
    apply u.isUnit.mul_left_cancel
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, huval]
    calc (1 : R⟦X⟧) = 1 - y ^ 2 := by rw [hy2, sub_zero]
      _ = (1 + y) * (1 - y) := by ring
  rw [ramanujanPhiPow_def, mul_comm z ((2 ^ k : ℕ) : ℤ), zpow_mul]
  change ((u ^ z : R⟦X⟧ˣ) : R⟦X⟧) = _
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, huval, hpow_nat]
    dsimp only [y]
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast
    ring
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, huinv, hinv_nat]
    dsimp only [y]
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg, ← mul_assoc, ← map_mul]
    congr 2
    rw [Int.negSucc_eq]
    push_cast
    ring

end TwoPowerHelpers

end Papers.arxiv_2603_01669
