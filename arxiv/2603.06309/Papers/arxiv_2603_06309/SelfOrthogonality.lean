module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06309.Structure
public import Papers.arxiv_2603_06309.HermitianInner

/-!
# Self-Orthogonality and Dual Containment of Index-2 Quasi-Twisted Codes

Formalization of Section 7 of Abdukhalikov and Verma, *Quasi-twisted codes and their connection
with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`), in Lean under
standard Lean axioms.

## Main declarations

* `qt2InterleavedEquiv`, `qt2InterleavedEquiv_cast`: interleaved identification of index-`2`
  quasi-twisted codes with linear codes of length `m * 2`.
* `codeOfGenPair_le_cast_euclideanDualQT2_iff`, `map_qt2Interleaved_cast_euclideanDualQT2`,
  `isSelfOrthogonal_interleaved_iff`, `isSelfOrthogonal_interleaved_codeOfGenPair_iff`:
  Euclidean self-orthogonality criteria for canonical index-`2` quasi-twisted codes and
  equivalence with `Submodule.IsSelfOrthogonal`.
* `X_pow_sub_C_dvd_mul_reverse_comm`, `codeOfGenPair_le_cast_symplecticDualQT2_iff`,
  `map_qt2Phase_cast_symplecticDualQT2`, `le_symplecticDual_phase_iff`,
  `le_symplecticDual_phase_codeOfGenPair_iff`:
  symplectic self-orthogonality criteria for canonical index-`2` quasi-twisted codes and
  equivalence with `TauCeti.symplecticDual` under `qt2PhaseEquiv`.
* `codeOfGenPair_le_cast_hermitianDualQT2_iff`, `map_qt2Interleaved_cast_hermitianDualQT2`,
  `le_galoisDual_interleaved_iff`, `le_galoisDual_interleaved_codeOfGenPair_iff`:
  Hermitian self-orthogonality criteria and equivalence with `RingEquiv.galoisDual`.
* `le_cast_euclideanDualQT2_iff_le_euclideanDualQT2`,
  `codeOfGenPair_le_cast_euclideanDualQT2_lower_iff`,
  `codeOfLowerGenPair_le_euclideanDualQT2_iff`:
  CSS Euclidean dual containment criteria for `C₁ ≤ C₂^{⊥_e}`.

Concrete verifications for Examples 7.1–7.4 live in
`Papers/arxiv_2603_06309/SelfOrthogonalityExamples.lean`.

## Source correspondence

* Section 7:
  * Theorem 7.1: `codeOfGenPair_le_cast_euclideanDualQT2_iff`,
    `isSelfOrthogonal_interleaved_codeOfGenPair_iff`.
  * Theorem 7.2: `codeOfGenPair_le_cast_symplecticDualQT2_iff`,
    `le_symplecticDual_phase_codeOfGenPair_iff`.
  * Theorem 7.3: `codeOfGenPair_le_cast_hermitianDualQT2_iff`,
    `le_galoisDual_interleaved_codeOfGenPair_iff`.
  * Theorem 7.4: `codeOfGenPair_le_cast_euclideanDualQT2_lower_iff`,
    `codeOfLowerGenPair_le_euclideanDualQT2_iff`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTMod" => QuasiTwistedModule
local notation "QTCode" => QuasiTwistedCode
local notation "QTCode2" => QuasiTwistedCode2

/-! #### Algebraic divisibility and pairing helpers -/

private lemma ne_zero_of_eq_one_or_neg_one {F : Type*} [Field F] {lam : F}
    (hlam : lam = 1 ∨ lam = -1) : lam ≠ 0 := by
  rcases hlam with rfl | rfl
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

private lemma dvd_iff_dvd_C_mul_X_pow_mul {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {mu c : F} (hmu : mu ≠ 0) (hc : c ≠ 0) (k : ℕ) (p : F[X]) :
    (X ^ m - C mu) ∣ C c * X ^ k * p ↔ (X ^ m - C mu) ∣ p := by
  have hu : IsUnit (C c : F[X]) := isUnit_C.mpr hc.isUnit
  have hcop : IsCoprime (X ^ k) (X ^ m - C mu) := isCoprime_X_pow_X_pow_sub_C hmu k
  constructor
  · intro hd
    have hd1 : (X ^ m - C mu) ∣ X ^ k * p := by
      rw [mul_assoc] at hd
      exact hu.dvd_mul_left.mp hd
    exact hcop.symm.dvd_of_dvd_mul_left hd1
  · intro hd
    exact dvd_mul_of_dvd_right hd _

private lemma dvd_mul_polyCirc_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0) {a s : F[X]} (hs : s.natDegree ≤ m) :
    (X ^ m - C mu) ∣ a * polyCirc m lam s ↔ (X ^ m - C mu) ∣ a * s.reverse := by
  rw [polyCirc_eq_C_mul_X_pow_mul_reverse lam hs]
  have heq : a * (C lam * X ^ (m - s.natDegree) * s.reverse) =
      C lam * X ^ (m - s.natDegree) * (a * s.reverse) := by ring
  rw [heq]
  exact dvd_iff_dvd_C_mul_X_pow_mul hmu hlam (m - s.natDegree) (a * s.reverse)

private lemma dvd_linear_polyCirc_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0) {a b s t : F[X]}
    (hs : s.natDegree ≤ m) (ht : t.natDegree ≤ m) :
    (X ^ m - C mu) ∣ a * polyCirc m lam s + b * polyCirc m lam t ↔
      (X ^ m - C mu) ∣ X ^ t.natDegree * a * s.reverse + X ^ s.natDegree * b * t.reverse := by
  have hcomb : X ^ (s.natDegree + t.natDegree) * (a * polyCirc m lam s + b * polyCirc m lam t) =
      C lam * X ^ m * (X ^ t.natDegree * a * s.reverse + X ^ s.natDegree * b * t.reverse) := by
    rw [polyCirc_eq_C_mul_X_pow_mul_reverse lam hs, polyCirc_eq_C_mul_X_pow_mul_reverse lam ht]
    have hexp1 : (X : F[X]) ^ (s.natDegree + t.natDegree) * X ^ (m - s.natDegree) =
        X ^ m * X ^ t.natDegree := by
      rw [← pow_add, ← pow_add,
        show s.natDegree + t.natDegree + (m - s.natDegree) = m + t.natDegree by omega]
    have hexp2 : (X : F[X]) ^ (s.natDegree + t.natDegree) * X ^ (m - t.natDegree) =
        X ^ m * X ^ s.natDegree := by
      rw [← pow_add, ← pow_add,
        show s.natDegree + t.natDegree + (m - t.natDegree) = m + s.natDegree by omega]
    calc
      X ^ (s.natDegree + t.natDegree) *
          (a * (C lam * X ^ (m - s.natDegree) * s.reverse) +
            b * (C lam * X ^ (m - t.natDegree) * t.reverse)) =
          C lam * a * s.reverse *
              (X ^ (s.natDegree + t.natDegree) * X ^ (m - s.natDegree)) +
            C lam * b * t.reverse *
              (X ^ (s.natDegree + t.natDegree) * X ^ (m - t.natDegree)) := by
            ring
      _ = C lam * a * s.reverse * (X ^ m * X ^ t.natDegree) +
            C lam * b * t.reverse * (X ^ m * X ^ s.natDegree) := by
            rw [hexp1, hexp2]
      _ = C lam * X ^ m *
            (X ^ t.natDegree * a * s.reverse + X ^ s.natDegree * b * t.reverse) := by
            ring
  have hcop : IsCoprime (X ^ (s.natDegree + t.natDegree)) (X ^ m - C mu) :=
    isCoprime_X_pow_X_pow_sub_C hmu (s.natDegree + t.natDegree)
  constructor
  · intro hd
    have hmul := dvd_mul_of_dvd_right hd (X ^ (s.natDegree + t.natDegree))
    rw [hcomb] at hmul
    exact (dvd_iff_dvd_C_mul_X_pow_mul hmu hlam m _).mp hmul
  · intro hd
    have hmul := (dvd_iff_dvd_C_mul_X_pow_mul hmu hlam m _).mpr hd
    rw [← hcomb] at hmul
    exact hcop.symm.dvd_of_dvd_mul_left hmul

private lemma codeOfGenPair_le_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (D : QTCode2 F m lam) :
    codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ≤ D ↔
      (toCQuot m lam g₁₁, toCQuot m lam g₁₂) ∈ D ∧ (0, toCQuot m lam g₂₂) ∈ D := by
  constructor
  · intro hCD
    refine ⟨hCD (mem_codeOfGenPair_iff.mpr ⟨1, 0, one_mul _, by simp⟩),
      hCD (mem_codeOfGenPair_iff.mpr ⟨0, 1, zero_mul _, by simp⟩)⟩
  · rintro ⟨hg₁, hg₂⟩ c hc
    obtain ⟨u, v, hu, hv⟩ := mem_codeOfGenPair_iff.mp hc
    have heq : c = u • (toCQuot m lam g₁₁, toCQuot m lam g₁₂) + v • (0, toCQuot m lam g₂₂) := by
      ext
      · simp [hu]
      · simp [hv]
    rw [heq]
    exact D.add_mem (D.smul_mem u hg₁) (D.smul_mem v hg₂)

private lemma codeOfLowerGenPair_le_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F}
    {f₁₁ f₂₁ f₂₂ : F[X]} (D : QTCode2 F m lam) :
    codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂ ≤ D ↔
      (toCQuot m lam f₁₁, 0) ∈ D ∧ (toCQuot m lam f₂₁, toCQuot m lam f₂₂) ∈ D := by
  constructor
  · intro hCD
    refine ⟨hCD (mem_codeOfLowerGenPair_iff.mpr ⟨1, 0, by simp, zero_mul _⟩),
      hCD (mem_codeOfLowerGenPair_iff.mpr ⟨0, 1, by simp, one_mul _⟩)⟩
  · rintro ⟨hf₁, hf₂⟩ c hc
    obtain ⟨u, v, hu, hv⟩ := mem_codeOfLowerGenPair_iff.mp hc
    have heq : c = u • (toCQuot m lam f₁₁, 0) + v • (toCQuot m lam f₂₁, toCQuot m lam f₂₂) := by
      ext
      · simp [hu]
      · simp [hv]
    rw [heq]
    exact D.add_mem (D.smul_mem u hf₁) (D.smul_mem v hf₂)

private lemma forall_mem_codeOfGenPair_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (P : CQuot F m lam × CQuot F m lam → Prop)
    (hadd : ∀ x y, P x → P y → P (x + y)) :
    (∀ c ∈ codeOfGenPair m lam g₁₁ g₁₂ g₂₂, P c) ↔
      (∀ a : CQuot F m lam, P (a • (toCQuot m lam g₁₁, toCQuot m lam g₁₂))) ∧
        (∀ b : CQuot F m lam, P (b • (0, toCQuot m lam g₂₂))) := by
  constructor
  · intro hP
    exact ⟨fun a ↦ hP _ (mem_codeOfGenPair_iff.mpr ⟨a, 0, rfl, by simp [smul_eq_mul]⟩),
      fun b ↦ hP _ (mem_codeOfGenPair_iff.mpr ⟨0, b, by simp, by simp [smul_eq_mul]⟩)⟩
  · rintro ⟨ha, hb⟩ c hc
    obtain ⟨u, v, hu, hv⟩ := mem_codeOfGenPair_iff.mp hc
    have heq : c = u • (toCQuot m lam g₁₁, toCQuot m lam g₁₂) + v • (0, toCQuot m lam g₂₂) := by
      ext
      · simp [hu]
      · simp [hv]
    rw [heq]
    exact hadd _ _ (ha u) (hb v)

private lemma mem_euclideanDualQT2_codeOfGenPair_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (g₁₁ g₁₂ g₂₂ : F[X])
    (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    y ∈ euclideanDualQT2 m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) ↔
      (∀ a : CQuot F m lam,
        euclideanInnerQT2 m lam (a • (toCQuot m lam g₁₁, toCQuot m lam g₁₂)) y = 0) ∧
        (∀ b : CQuot F m lam,
          euclideanInnerQT2 m lam (b • (0, toCQuot m lam g₂₂)) y = 0) := by
  rw [mem_euclideanDualQT2_iff hlam]
  refine forall_mem_codeOfGenPair_iff (fun c ↦ euclideanInnerQT2 m lam c y = 0) ?_
  intro x z hx hz
  rw [euclideanInnerQT2_apply, Prod.fst_add, Prod.snd_add, euclideanInnerQuot_add_left,
    euclideanInnerQuot_add_left, add_add_add_comm, ← euclideanInnerQT2_apply,
    ← euclideanInnerQT2_apply, hx, hz, add_zero]

private lemma forall_euclideanInnerQuot_mul_eq_zero_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) {s : F[X]} (hs : s.natDegree ≤ m) (t : F[X]) :
    (∀ a : CQuot F m lam,
      euclideanInnerQuot m lam (a * toCQuot m lam s) (toCQuot m lam⁻¹ t) = 0) ↔
      (X ^ m - C lam⁻¹) ∣ t * s.reverse := by
  have heq : ∀ a : CQuot F m lam,
      euclideanInnerQuot m lam (a * toCQuot m lam s) (toCQuot m lam⁻¹ t) =
        euclideanInnerQuot m lam a (toCQuot m lam⁻¹ (t * polyCirc m lam s)) := fun a ↦ by
    rw [euclideanInnerQuot_mul_polyCirc hlam hs, map_mul]
  simp_rw [heq, forall_euclideanInnerQuot_eq_zero_iff_right, toConstacyclicQuot_eq_zero_iff]
  exact dvd_mul_polyCirc_iff hlam (inv_ne_zero hlam) hs

private lemma forall_euclideanInnerQuot_linear_eq_zero_iff {F : Type*} [Field F] {m : ℕ}
    [NeZero m] {lam : F} (hlam : lam ≠ 0) {s t : F[X]} (hs : s.natDegree ≤ m)
    (ht : t.natDegree ≤ m) (u v : F[X]) :
    (∀ a : CQuot F m lam,
      euclideanInnerQuot m lam (a * toCQuot m lam s) (toCQuot m lam⁻¹ u) +
        euclideanInnerQuot m lam (a * toCQuot m lam t) (toCQuot m lam⁻¹ v) = 0) ↔
      (X ^ m - C lam⁻¹) ∣
        X ^ t.natDegree * u * s.reverse + X ^ s.natDegree * v * t.reverse := by
  have heq : ∀ a : CQuot F m lam,
      euclideanInnerQuot m lam (a * toCQuot m lam s) (toCQuot m lam⁻¹ u) +
          euclideanInnerQuot m lam (a * toCQuot m lam t) (toCQuot m lam⁻¹ v) =
        euclideanInnerQuot m lam a
          (toCQuot m lam⁻¹ (u * polyCirc m lam s + v * polyCirc m lam t)) := fun a ↦ by
    rw [euclideanInnerQuot_mul_polyCirc hlam hs, euclideanInnerQuot_mul_polyCirc hlam ht,
      ← euclideanInnerQuot_add_right, map_add, map_mul, map_mul]
  simp_rw [heq, forall_euclideanInnerQuot_eq_zero_iff_right, toConstacyclicQuot_eq_zero_iff]
  exact dvd_linear_polyCirc_iff hlam (inv_ne_zero hlam) hs ht

private lemma euclideanInnerQuot_cast_symm {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hinv : lam⁻¹ = lam) (x y : CQuot F m lam) :
    euclideanInnerQuot m lam x (castCQuot m hinv.symm y) =
      euclideanInnerQuot m lam y (castCQuot m hinv.symm x) := by
  rw [euclideanInnerQuot_apply, euclideanInnerQuot_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reprPoly_castCQuot, reprPoly_castCQuot, mul_comm]

private lemma hermitianInnerQuot_zero_left {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (b : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam 0 b = 0 := by
  rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, euclideanInnerQuot_zero_left]

private lemma hermitianInnerQuot_zero_right {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a : CQuot E m lam) :
    hermitianInnerQuot σ m lam a 0 = 0 := by
  rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, map_zero,
    euclideanInnerQuot_zero_right]

private lemma hermitianInnerQuot_add_right {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a : CQuot E m lam)
    (b₁ b₂ : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam a (b₁ + b₂) =
      hermitianInnerQuot σ m lam a b₁ + hermitianInnerQuot σ m lam a b₂ := by
  simp_rw [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, map_add,
    euclideanInnerQuot_add_right]

private lemma hermitianInnerQuot_cast_conj_symm {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hinv : (σ lam)⁻¹ = lam)
    (x y : CQuot E m lam) :
    σ (hermitianInnerQuot σ m lam x (castCQuot m hinv.symm y)) =
      hermitianInnerQuot σ m lam y (castCQuot m hinv.symm x) := by
  rw [hermitianInnerQuot_apply, hermitianInnerQuot_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, reprPoly_castCQuot, reprPoly_castCQuot, hσ _, mul_comm]

private lemma forall_hermitianInnerQuot_mul_eq_zero_iff {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    (hinv : (σ.toRingHom lam)⁻¹ = lam) {s : E[X]} (hs : s.natDegree ≤ m) (t : E[X]) :
    (∀ a : CQuot E m lam,
      hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam s)
        (toCQuot m (σ.toRingHom lam)⁻¹ t) = 0) ↔
      (X ^ m - C lam) ∣ t * conjReciprocal σ.toRingHom s := by
  have heq : ∀ a : CQuot E m lam,
      hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam s)
          (toCQuot m (σ.toRingHom lam)⁻¹ t) =
        hermitianInnerQuot σ.toRingHom m lam a
          (toCQuot m (σ.toRingHom lam)⁻¹
            (t * polyCirc m (σ.toRingHom lam) (s.map σ.toRingHom))) :=
    fun a ↦ by
      rw [hermitianInnerQuot_mul_map_polyCirc σ.toRingHom hσ hlam hs, map_mul,
        map_polyCirc σ.toRingHom m lam s]
  simp_rw [heq, forall_hermitianInnerQuot_eq_zero_iff_right σ.toRingHom hσ,
    toConstacyclicQuot_eq_zero_iff, hinv]
  have hs_map : (s.map σ.toRingHom).natDegree ≤ m := by
    rw [s.natDegree_map_eq_of_injective σ.toRingHom.injective]; exact hs
  have hσlam : σ.toRingHom lam ≠ 0 := (map_ne_zero σ.toRingHom).mpr hlam
  simpa only [conjReciprocal_def] using dvd_mul_polyCirc_iff hσlam hlam hs_map

private lemma forall_hermitianInnerQuot_linear_eq_zero_iff {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    (hinv : (σ.toRingHom lam)⁻¹ = lam) {s t : E[X]} (hs : s.natDegree ≤ m)
    (ht : t.natDegree ≤ m) (u v : E[X]) :
    (∀ a : CQuot E m lam,
      hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam s)
          (toCQuot m (σ.toRingHom lam)⁻¹ u) +
        hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam t)
          (toCQuot m (σ.toRingHom lam)⁻¹ v) = 0) ↔
      (X ^ m - C lam) ∣
        X ^ t.natDegree * u * conjReciprocal σ.toRingHom s +
          X ^ s.natDegree * v * conjReciprocal σ.toRingHom t := by
  have heq : ∀ a : CQuot E m lam,
      hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam s)
            (toCQuot m (σ.toRingHom lam)⁻¹ u) +
          hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam t)
            (toCQuot m (σ.toRingHom lam)⁻¹ v) =
        hermitianInnerQuot σ.toRingHom m lam a
          (toCQuot m (σ.toRingHom lam)⁻¹
            (u * polyCirc m (σ.toRingHom lam) (s.map σ.toRingHom) +
              v * polyCirc m (σ.toRingHom lam) (t.map σ.toRingHom))) := fun a ↦ by
    rw [hermitianInnerQuot_mul_map_polyCirc σ.toRingHom hσ hlam hs,
      hermitianInnerQuot_mul_map_polyCirc σ.toRingHom hσ hlam ht,
      ← hermitianInnerQuot_add_right σ.toRingHom hσ, map_add, map_mul, map_mul,
      map_polyCirc σ.toRingHom m lam s, map_polyCirc σ.toRingHom m lam t]
  simp_rw [heq, forall_hermitianInnerQuot_eq_zero_iff_right σ.toRingHom hσ,
    toConstacyclicQuot_eq_zero_iff, hinv]
  have hs_map : (s.map σ.toRingHom).natDegree ≤ m := by
    rw [s.natDegree_map_eq_of_injective σ.toRingHom.injective]; exact hs
  have ht_map : (t.map σ.toRingHom).natDegree ≤ m := by
    rw [t.natDegree_map_eq_of_injective σ.toRingHom.injective]; exact ht
  have hσlam : σ.toRingHom lam ≠ 0 := (map_ne_zero σ.toRingHom).mpr hlam
  simpa only [conjReciprocal_def, Polynomial.natDegree_map_eq_of_injective σ.toRingHom.injective]
    using dvd_linear_polyCirc_iff hσlam hlam hs_map ht_map

/-! #### Interleaved coordinate identification for index-`2` codes -/

/-- `F`-linear isomorphism identifying `(CQuot F m lam × CQuot F m lam)` with `(Fin (m * 2) → F)`
via `prodEquivFinTwo` and `quasiTwistedInterleavedEquiv`. -/
noncomputable def qt2InterleavedEquiv (F : Type*) [CommRing F] (m : ℕ) [NeZero m] (lam : F) :
    (CQuot F m lam × CQuot F m lam) ≃ₗ[F] (Fin (m * 2) → F) :=
  ((prodEquivFinTwo (CQuot F m lam)).restrictScalars F).trans
    (quasiTwistedInterleavedEquiv F m 2 lam)

/-- Evaluation of `qt2InterleavedEquiv`. -/
@[simp, grind =]
theorem qt2InterleavedEquiv_apply {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (x : CQuot F m lam × CQuot F m lam) :
    qt2InterleavedEquiv F m lam x =
      quasiTwistedInterleavedEquiv F m 2 lam (prodEquivFinTwo (CQuot F m lam) x) := by
  rfl

/-- Evaluation of `(qt2InterleavedEquiv F m lam).symm`. -/
@[simp, grind =]
theorem qt2InterleavedEquiv_symm_apply {F : Type*} [CommRing F] (m : ℕ) [NeZero m] (lam : F)
    (w : Fin (m * 2) → F) :
    (qt2InterleavedEquiv F m lam).symm w =
      (prodEquivFinTwo (CQuot F m lam)).symm
        ((quasiTwistedInterleavedEquiv F m 2 lam).symm w) := by
  rfl

/-- `qt2InterleavedEquiv` commutes with quotient transport `castCQuot` along `lam₁ = lam₂`. -/
theorem qt2InterleavedEquiv_cast {F : Type*} [CommRing F] {m : ℕ} [NeZero m] {lam₁ lam₂ : F}
    (h : lam₁ = lam₂) (x : CQuot F m lam₁ × CQuot F m lam₁) :
    qt2InterleavedEquiv F m lam₂ (castCQuot m h x.1, castCQuot m h x.2) =
      qt2InterleavedEquiv F m lam₁ x := by
  subst h
  have hid : ∀ z : CQuot F m lam₁, castCQuot m rfl z = z := fun z ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact castCQuot_toConstacyclicQuot m rfl f
  rw [hid x.1, hid x.2]

private lemma map_qt2Interleaved_eq_map_interleaved {F : Type*} [CommRing F] {m : ℕ} [NeZero m]
    {lam : F} (code : QTCode2 F m lam) :
    (code.restrictScalars F).map (qt2InterleavedEquiv F m lam).toLinearMap =
      ((code.map (prodEquivFinTwo (CQuot F m lam)).toLinearMap).restrictScalars F).map
        (quasiTwistedInterleavedEquiv F m 2 lam).toLinearMap := by
  ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe, qt2InterleavedEquiv_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨prodEquivFinTwo (CQuot F m lam) x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma map_qt2Interleaved_cast_eq {F : Type*} [CommRing F] {m : ℕ} [NeZero m]
    {lam₁ lam₂ : F} (h : lam₁ = lam₂) (code : QTCode2 F m lam₁) :
    ((castQTCode2 m h code).restrictScalars F).map (qt2InterleavedEquiv F m lam₂).toLinearMap =
      (code.restrictScalars F).map (qt2InterleavedEquiv F m lam₁).toLinearMap := by
  ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ castQTCode2 m h code at hx
    rw [mem_castQTCode2_iff] at hx
    refine ⟨(castCQuot m h.symm x.1, castCQuot m h.symm x.2), hx, ?_⟩
    exact qt2InterleavedEquiv_cast h.symm x
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(castCQuot m h y.1, castCQuot m h y.2), ?_, qt2InterleavedEquiv_cast h y⟩
    change (castCQuot m h y.1, castCQuot m h y.2) ∈ castQTCode2 m h code
    rw [mem_castQTCode2_iff]
    subst h
    have hid : ∀ z : CQuot F m lam₁, castCQuot m rfl z = z := fun z ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact castCQuot_toConstacyclicQuot m rfl f
    simpa [hid] using hy

/-! #### Euclidean self-orthogonality and bridge to `Submodule.IsSelfOrthogonal` -/

/-- Necessary and sufficient divisibility criterion for Euclidean self-orthogonality of a
canonical index-`2` `lam`-quasi-twisted code with `lam = 1 ∨ lam = -1`. -/
theorem codeOfGenPair_le_cast_euclideanDualQT2_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam_sq : lam = 1 ∨ lam = -1) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 m (hlam_sq.elim (fun h ↦ by rw [h, inv_one])
          (fun h ↦ by rw [h, inv_neg, inv_one]))
          (euclideanDualQT2 m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂)) ↔
      (X ^ m - C lam) ∣ g₂₂ * g₂₂.reverse ∧
        (X ^ m - C lam) ∣ g₂₂ * g₁₂.reverse ∧
        (X ^ m - C lam) ∣
          X ^ g₁₂.natDegree * g₁₁ * g₁₁.reverse + X ^ g₁₁.natDegree * g₁₂ * g₁₂.reverse := by
  have hlam : lam ≠ 0 := ne_zero_of_eq_one_or_neg_one hlam_sq
  have hinv : lam⁻¹ = lam := hlam_sq.elim (fun h ↦ by rw [h, inv_one])
    (fun h ↦ by rw [h, inv_neg, inv_one])
  set code := codeOfGenPair m lam g₁₁ g₁₂ g₂₂
  let g₁ : CQuot F m lam × CQuot F m lam := (toCQuot m lam g₁₁, toCQuot m lam g₁₂)
  let g₂ : CQuot F m lam × CQuot F m lam := (0, toCQuot m lam g₂₂)
  let g₁' : CQuot F m lam⁻¹ × CQuot F m lam⁻¹ := (toCQuot m lam⁻¹ g₁₁, toCQuot m lam⁻¹ g₁₂)
  let g₂' : CQuot F m lam⁻¹ × CQuot F m lam⁻¹ := (0, toCQuot m lam⁻¹ g₂₂)
  have hcast_g₁ : (castCQuot m hinv.symm g₁.1, castCQuot m hinv.symm g₁.2) = g₁' := by
    ext <;> exact castCQuot_toConstacyclicQuot m hinv.symm _
  have hcast_g₂ : (castCQuot m hinv.symm g₂.1, castCQuot m hinv.symm g₂.2) = g₂' := by
    ext
    · exact map_zero (castCQuot m hinv.symm)
    · exact castCQuot_toConstacyclicQuot m hinv.symm _
  have hle_iff : code ≤ castQTCode2 m hinv (euclideanDualQT2 m lam code) ↔
      g₁' ∈ euclideanDualQT2 m lam code ∧ g₂' ∈ euclideanDualQT2 m lam code := by
    rw [codeOfGenPair_le_iff, mem_castQTCode2_iff, mem_castQTCode2_iff]
    change (castCQuot m hinv.symm g₁.1, castCQuot m hinv.symm g₁.2) ∈ _ ∧
      (castCQuot m hinv.symm g₂.1, castCQuot m hinv.symm g₂.2) ∈ _ ↔ _
    rw [hcast_g₁, hcast_g₂]
  have hmem_iff := mem_euclideanDualQT2_codeOfGenPair_iff (m := m) hlam g₁₁ g₁₂ g₂₂
  have h11 : (∀ a : CQuot F m lam, euclideanInnerQT2 m lam (a • g₁) g₁' = 0) ↔
      (X ^ m - C lam) ∣
        X ^ g₁₂.natDegree * g₁₁ * g₁₁.reverse + X ^ g₁₁.natDegree * g₁₂ * g₁₂.reverse := by
    simpa only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₁, g₁', hinv]
      using forall_euclideanInnerQuot_linear_eq_zero_iff hlam
        h.natDegree_g₁₁_le h.natDegree_g₁₂_le g₁₁ g₁₂
  have h12 : (∀ a : CQuot F m lam, euclideanInnerQT2 m lam (a • g₁) g₂' = 0) ↔
      (X ^ m - C lam) ∣ g₂₂ * g₁₂.reverse := by
    simpa only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₁, g₂',
      euclideanInnerQuot_zero_right, zero_add, hinv]
      using forall_euclideanInnerQuot_mul_eq_zero_iff hlam h.natDegree_g₁₂_le g₂₂
  have h22 : (∀ b : CQuot F m lam, euclideanInnerQT2 m lam (b • g₂) g₂' = 0) ↔
      (X ^ m - C lam) ∣ g₂₂ * g₂₂.reverse := by
    simpa only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      euclideanInnerQuot_zero_left, zero_add, g₂, g₂', hinv]
      using forall_euclideanInnerQuot_mul_eq_zero_iff hlam h.natDegree_g₂₂_le g₂₂
  have h12_to_21 : (∀ a : CQuot F m lam, euclideanInnerQT2 m lam (a • g₁) g₂' = 0) →
      ∀ b : CQuot F m lam, euclideanInnerQT2 m lam (b • g₂) g₁' = 0 := by
    intro ha b
    let S₁ : QTCode2 F m lam := Submodule.span (CQuot F m lam) {g₁}
    have hg₂'_S₁ : g₂' ∈ euclideanDualQT2 m lam S₁ := by
      rw [mem_euclideanDualQT2_iff hlam]
      intro c hc
      rw [Submodule.mem_span_singleton] at hc
      obtain ⟨a, rfl⟩ := hc
      exact ha a
    have hsmul_mem := (euclideanDualQT2 m lam S₁).smul_mem (castCQuot m hinv.symm b) hg₂'_S₁
    have hg₁_g₂' : euclideanInnerQT2 m lam g₁ (castCQuot m hinv.symm b • g₂') = 0 :=
      (mem_euclideanDualQT2_iff hlam).mp hsmul_mem g₁
        (Submodule.subset_span (Set.mem_singleton _))
    have hcast_smul : castCQuot m hinv.symm b • g₂' =
        (castCQuot m hinv.symm (b • g₂).1, castCQuot m hinv.symm (b • g₂).2) := by
      refine Prod.ext ?_ ?_
      · dsimp only [g₂, g₂']; rw [Prod.smul_fst, Prod.smul_fst, smul_zero, smul_zero, map_zero]
      · dsimp only [g₂, g₂']
        rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, map_mul,
          castCQuot_toConstacyclicQuot]
    rw [hcast_smul, euclideanInnerQT2_apply] at hg₁_g₂'
    dsimp only at hg₁_g₂'
    rw [← hcast_g₁, euclideanInnerQT2_apply]
    dsimp only
    rw [euclideanInnerQuot_cast_symm hinv (b • g₂).1 g₁.1,
      euclideanInnerQuot_cast_symm hinv (b • g₂).2 g₁.2]
    exact hg₁_g₂'
  rw [hle_iff, hmem_iff g₁', hmem_iff g₂', h11, h12, h22]
  constructor
  · rintro ⟨⟨hc3, _⟩, ⟨hc2, hc1⟩⟩
    exact ⟨hc1, hc2, hc3⟩
  · rintro ⟨hc1, hc2, hc3⟩
    exact ⟨⟨hc3, h12_to_21 (h12.mpr hc2)⟩, ⟨hc2, hc1⟩⟩

/-- Under `qt2InterleavedEquiv`, `castQTCode2 m hinv (euclideanDualQT2 m lam C)` coincides with
`Submodule.euclideanDual` of the interleaved image of `C`. -/
theorem map_qt2Interleaved_cast_euclideanDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (hinv : lam⁻¹ = lam) (code : QTCode2 F m lam) :
    ((castQTCode2 m hinv (euclideanDualQT2 m lam code)).restrictScalars F).map
        (qt2InterleavedEquiv F m lam).toLinearMap =
      Submodule.euclideanDual
        ((code.restrictScalars F).map (qt2InterleavedEquiv F m lam).toLinearMap) := by
  let e₂ := prodEquivFinTwo (CQuot F m lam)
  let e₂' := prodEquivFinTwo (CQuot F m lam⁻¹)
  have hinner : ∀ x y, euclideanInnerQT m 2 lam (e₂ x) (e₂' y) = euclideanInnerQT2 m lam x y :=
    fun x y ↦ by rw [euclideanInnerQT_apply, Fin.sum_univ_two]; simp [e₂, e₂']
  have hdual : (euclideanDualQT2 m lam code).map e₂'.toLinearMap =
      euclideanDualQT m 2 lam (code.map e₂.toLinearMap) := by
    ext v; rw [Submodule.mem_map, mem_euclideanDualQT_iff hlam]; constructor
    · rintro ⟨d, hd, rfl⟩ u ⟨c, hc, rfl⟩
      rw [mem_euclideanDualQT2_iff hlam] at hd
      change euclideanInnerQT m 2 lam (e₂ c) (e₂' d) = 0
      rw [hinner]; exact hd c hc
    · intro hv; refine ⟨e₂'.symm v, ?_, e₂'.apply_symm_apply v⟩
      rw [mem_euclideanDualQT2_iff hlam]; intro c hc
      rw [← hinner, e₂'.apply_symm_apply]; exact hv (e₂ c) ⟨c, hc, rfl⟩
  rw [map_qt2Interleaved_cast_eq hinv (euclideanDualQT2 m lam code),
    map_qt2Interleaved_eq_map_interleaved (euclideanDualQT2 m lam code),
    map_qt2Interleaved_eq_map_interleaved code, hdual]
  exact map_interleaved_euclideanDualQT hlam (code.map e₂.toLinearMap)

/-- Equivalence between `code ≤ castQTCode2 m hinv (euclideanDualQT2 m lam code)` and
`Submodule.IsSelfOrthogonal` of the interleaved image of `code`. -/
theorem isSelfOrthogonal_interleaved_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (hinv : lam⁻¹ = lam) (code : QTCode2 F m lam) :
    code ≤ castQTCode2 m hinv (euclideanDualQT2 m lam code) ↔
      ((code.restrictScalars F).map
        (qt2InterleavedEquiv F m lam).toLinearMap).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le,
    ← map_qt2Interleaved_cast_euclideanDualQT2 hlam hinv code]
  exact Iff.symm
    (Submodule.map_le_map_iff_of_injective (qt2InterleavedEquiv F m lam).injective _ _)

/-- Bridge equating Euclidean self-orthogonality of the interleaved linear code of
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂` (`lam = 1 ∨ lam = -1`) to the three divisibility criteria. -/
theorem isSelfOrthogonal_interleaved_codeOfGenPair_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam_sq : lam = 1 ∨ lam = -1) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    (((codeOfGenPair m lam g₁₁ g₁₂ g₂₂).restrictScalars F).map
        (qt2InterleavedEquiv F m lam).toLinearMap).IsSelfOrthogonal ↔
      (X ^ m - C lam) ∣ g₂₂ * g₂₂.reverse ∧
        (X ^ m - C lam) ∣ g₂₂ * g₁₂.reverse ∧
        (X ^ m - C lam) ∣
          X ^ g₁₂.natDegree * g₁₁ * g₁₁.reverse + X ^ g₁₁.natDegree * g₁₂ * g₁₂.reverse := by
  have hlam : lam ≠ 0 := ne_zero_of_eq_one_or_neg_one hlam_sq
  have hinv : lam⁻¹ = lam := hlam_sq.elim (fun h ↦ by rw [h, inv_one])
    (fun h ↦ by rw [h, inv_neg, inv_one])
  rw [← isSelfOrthogonal_interleaved_iff hlam hinv]
  exact codeOfGenPair_le_cast_euclideanDualQT2_iff hlam_sq h

/-! #### Symplectic self-orthogonality -/

/-- When `lam ≠ 0`, `lam⁻¹ = lam`, and `a, b ∣ X ^ m - C lam`, divisibility of `a * b.reverse`
and `b * a.reverse` by `X ^ m - C lam` are equivalent. -/
theorem X_pow_sub_C_dvd_mul_reverse_comm {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (hinv : lam⁻¹ = lam) {a b : F[X]} (ha : a ∣ X ^ m - C lam)
    (hb : b ∣ X ^ m - C lam) :
    (X ^ m - C lam) ∣ a * b.reverse ↔ (X ^ m - C lam) ∣ b * a.reverse := by
  have hstep : ∀ {u v : F[X]}, v ∣ X ^ m - C lam →
      (X ^ m - C lam) ∣ u * v.reverse → (X ^ m - C lam) ∣ v * u.reverse := by
    intro u v hv ⟨q, hq⟩
    have hrev := congrArg Polynomial.reverse hq
    rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_X_pow_sub_C hlam, hinv,
      reverse_reverse_of_dvd_X_pow_sub_C hlam hv] at hrev
    refine ⟨C (-lam) * q.reverse, ?_⟩
    calc
      v * u.reverse = u.reverse * v := mul_comm v u.reverse
      _ = C (-lam) * (X ^ m - C lam) * q.reverse := hrev
      _ = (X ^ m - C lam) * (C (-lam) * q.reverse) := by ring
  exact ⟨hstep hb, hstep ha⟩

/-- Necessary and sufficient divisibility criterion for symplectic self-orthogonality of a
canonical index-`2` `lam`-quasi-twisted code with `lam = 1 ∨ lam = -1`. -/
theorem codeOfGenPair_le_cast_symplecticDualQT2_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam_sq : lam = 1 ∨ lam = -1) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 m (hlam_sq.elim (fun h ↦ by rw [h, inv_one])
          (fun h ↦ by rw [h, inv_neg, inv_one]))
          (symplecticDualQT2 m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂)) ↔
      (X ^ m - C lam) ∣ g₁₁ * g₂₂.reverse ∧
        (X ^ m - C lam) ∣
          X ^ g₁₁.natDegree * g₁₁ * g₁₂.reverse - X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse := by
  have hlam : lam ≠ 0 := ne_zero_of_eq_one_or_neg_one hlam_sq
  have hinv : lam⁻¹ = lam := hlam_sq.elim (fun h ↦ by rw [h, inv_one])
    (fun h ↦ by rw [h, inv_neg, inv_one])
  set code := codeOfGenPair m lam g₁₁ g₁₂ g₂₂
  let g₁ : CQuot F m lam × CQuot F m lam := (toCQuot m lam g₁₁, toCQuot m lam g₁₂)
  let g₂ : CQuot F m lam × CQuot F m lam := (0, toCQuot m lam g₂₂)
  let g₁' : CQuot F m lam⁻¹ × CQuot F m lam⁻¹ := (toCQuot m lam⁻¹ g₁₁, toCQuot m lam⁻¹ g₁₂)
  let g₂' : CQuot F m lam⁻¹ × CQuot F m lam⁻¹ := (0, toCQuot m lam⁻¹ g₂₂)
  have hcast_g₁ : (castCQuot m hinv.symm g₁.1, castCQuot m hinv.symm g₁.2) = g₁' := by
    ext <;> exact castCQuot_toConstacyclicQuot m hinv.symm _
  have hcast_g₂ : (castCQuot m hinv.symm g₂.1, castCQuot m hinv.symm g₂.2) = g₂' := by
    ext
    · exact map_zero (castCQuot m hinv.symm)
    · exact castCQuot_toConstacyclicQuot m hinv.symm _
  have hle_iff : code ≤ castQTCode2 m hinv (symplecticDualQT2 m lam code) ↔
      g₁' ∈ symplecticDualQT2 m lam code ∧ g₂' ∈ symplecticDualQT2 m lam code := by
    rw [codeOfGenPair_le_iff, mem_castQTCode2_iff, mem_castQTCode2_iff]
    change (castCQuot m hinv.symm g₁.1, castCQuot m hinv.symm g₁.2) ∈ _ ∧
      (castCQuot m hinv.symm g₂.1, castCQuot m hinv.symm g₂.2) ∈ _ ↔ _
    rw [hcast_g₁, hcast_g₂]
  have hmem_iff : ∀ y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹,
      y ∈ symplecticDualQT2 m lam code ↔
        (∀ a : CQuot F m lam, symplecticInnerQT2 m lam (a • g₁) y = 0) ∧
          (∀ b : CQuot F m lam, symplecticInnerQT2 m lam (b • g₂) y = 0) := fun y ↦ by
    rw [mem_symplecticDualQT2_iff hlam]
    refine forall_mem_codeOfGenPair_iff (fun c ↦ symplecticInnerQT2 m lam c y = 0) ?_
    intro x z hx hz
    rw [symplecticInnerQT2_eq_euclideanInnerQT2, euclideanInnerQT2_apply, Prod.fst_add,
      Prod.snd_add, euclideanInnerQuot_add_left, euclideanInnerQuot_add_left, add_add_add_comm,
      ← euclideanInnerQT2_apply, ← symplecticInnerQT2_eq_euclideanInnerQT2,
      ← euclideanInnerQT2_apply, ← symplecticInnerQT2_eq_euclideanInnerQT2, hx, hz, add_zero]
  have h11 : (∀ a : CQuot F m lam, symplecticInnerQT2 m lam (a • g₁) g₁' = 0) ↔
      (X ^ m - C lam) ∣
        X ^ g₁₁.natDegree * g₁₁ * g₁₂.reverse - X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse := by
    have hlin := forall_euclideanInnerQuot_linear_eq_zero_iff hlam h.natDegree_g₁₁_le
      h.natDegree_g₁₂_le g₁₂ (-g₁₁)
    have heq_lhs : (∀ a : CQuot F m lam, symplecticInnerQT2 m lam (a • g₁) g₁' = 0) ↔
        ∀ a : CQuot F m lam,
          euclideanInnerQuot m lam (a * toCQuot m lam g₁₁) (toCQuot m lam⁻¹ g₁₂) +
            euclideanInnerQuot m lam (a * toCQuot m lam g₁₂) (toCQuot m lam⁻¹ (-g₁₁)) = 0 := by
      refine forall_congr' fun a ↦ ?_
      simp only [symplecticInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₁, g₁',
        map_neg, euclideanInnerQuot_neg_right, sub_eq_add_neg]
    have heq_rhs : (X ^ m - C lam⁻¹) ∣
          X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse + X ^ g₁₁.natDegree * (-g₁₁) * g₁₂.reverse ↔
        (X ^ m - C lam) ∣
          X ^ g₁₁.natDegree * g₁₁ * g₁₂.reverse - X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse := by
      rw [hinv, show X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse + X ^ g₁₁.natDegree * (-g₁₁) *
        g₁₂.reverse = -(X ^ g₁₁.natDegree * g₁₁ * g₁₂.reverse - X ^ g₁₂.natDegree * g₁₂ *
        g₁₁.reverse) by ring, dvd_neg]
    rw [heq_lhs, hlin, heq_rhs]
  have h21 : (∀ b : CQuot F m lam, symplecticInnerQT2 m lam (b • g₂) g₁' = 0) ↔
      (X ^ m - C lam) ∣ g₁₁ * g₂₂.reverse := by
    have heq : (∀ b : CQuot F m lam, symplecticInnerQT2 m lam (b • g₂) g₁' = 0) ↔
        ∀ b : CQuot F m lam,
          euclideanInnerQuot m lam (b * toCQuot m lam g₂₂) (toCQuot m lam⁻¹ g₁₁) = 0 := by
      refine forall_congr' fun b ↦ ?_
      simp [symplecticInnerQT2_apply, g₂, g₁']
    rw [heq, forall_euclideanInnerQuot_mul_eq_zero_iff hlam h.natDegree_g₂₂_le g₁₁, hinv]
  have h12 : (∀ a : CQuot F m lam, symplecticInnerQT2 m lam (a • g₁) g₂' = 0) ↔
      (X ^ m - C lam) ∣ g₂₂ * g₁₁.reverse := by
    have heq : (∀ a : CQuot F m lam, symplecticInnerQT2 m lam (a • g₁) g₂' = 0) ↔
        ∀ a : CQuot F m lam,
          euclideanInnerQuot m lam (a * toCQuot m lam g₁₁) (toCQuot m lam⁻¹ g₂₂) = 0 := by
      refine forall_congr' fun a ↦ ?_
      simp [symplecticInnerQT2_apply, g₁, g₂']
    rw [heq, forall_euclideanInnerQuot_mul_eq_zero_iff hlam h.natDegree_g₁₁_le g₂₂, hinv]
  have h22 : ∀ b : CQuot F m lam, symplecticInnerQT2 m lam (b • g₂) g₂' = 0 := fun b ↦ by
    simp [symplecticInnerQT2_apply, g₂, g₂']
  have hcan := isCanonicalGenPair_iff.mp h
  have hcross := X_pow_sub_C_dvd_mul_reverse_comm hlam hinv hcan.1 hcan.2.1
  rw [hle_iff, hmem_iff g₁', hmem_iff g₂', h11, h21, h12]
  simp only [h22, hcross]
  tauto

/-- `qt2PhaseEquiv` commutes with quotient transport `castCQuot` along `lam₁ = lam₂`. -/
theorem qt2PhaseEquiv_cast {F : Type*} [CommRing F] {m : ℕ} [NeZero m] {lam₁ lam₂ : F}
    (h : lam₁ = lam₂) (x : CQuot F m lam₁ × CQuot F m lam₁) :
    qt2PhaseEquiv F m lam₂ (castCQuot m h x.1, castCQuot m h x.2) =
      qt2PhaseEquiv F m lam₁ x := by
  subst h
  have hid : ∀ z : CQuot F m lam₁, castCQuot m rfl z = z := fun z ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact castCQuot_toConstacyclicQuot m rfl f
  rw [hid x.1, hid x.2]

private lemma map_qt2Phase_cast_eq {F : Type*} [CommRing F] {m : ℕ} [NeZero m]
    {lam₁ lam₂ : F} (h : lam₁ = lam₂) (code : QTCode2 F m lam₁) :
    ((castQTCode2 m h code).restrictScalars F).map (qt2PhaseEquiv F m lam₂).toLinearMap =
      (code.restrictScalars F).map (qt2PhaseEquiv F m lam₁).toLinearMap := by
  ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ castQTCode2 m h code at hx
    rw [mem_castQTCode2_iff] at hx
    refine ⟨(castCQuot m h.symm x.1, castCQuot m h.symm x.2), hx, ?_⟩
    exact qt2PhaseEquiv_cast h.symm x
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(castCQuot m h y.1, castCQuot m h y.2), ?_, qt2PhaseEquiv_cast h y⟩
    change (castCQuot m h y.1, castCQuot m h y.2) ∈ castQTCode2 m h code
    rw [mem_castQTCode2_iff]
    subst h
    have hid : ∀ z : CQuot F m lam₁, castCQuot m rfl z = z := fun z ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact castCQuot_toConstacyclicQuot m rfl f
    simpa [hid] using hy

/-- Under `qt2PhaseEquiv`, `castQTCode2 m hinv (symplecticDualQT2 m lam code)` coincides with
`TauCeti.symplecticDual` of the phase-space image of `code`. -/
theorem map_qt2Phase_cast_symplecticDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (hinv : lam⁻¹ = lam) (code : QTCode2 F m lam) :
    ((castQTCode2 m hinv (symplecticDualQT2 m lam code)).restrictScalars F).map
        (qt2PhaseEquiv F m lam).toLinearMap =
      TauCeti.symplecticDual
        ((code.restrictScalars F).map (qt2PhaseEquiv F m lam).toLinearMap) := by
  rw [map_qt2Phase_cast_eq hinv (symplecticDualQT2 m lam code),
    map_symplecticDualQT2_eq_symplecticDual hlam code]

/-- Equivalence between `code ≤ castQTCode2 m hinv (symplecticDualQT2 m lam code)` and
`W ≤ TauCeti.symplecticDual W` on the phase-space image `W`. -/
theorem le_symplecticDual_phase_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (hinv : lam⁻¹ = lam) (code : QTCode2 F m lam) :
    code ≤ castQTCode2 m hinv (symplecticDualQT2 m lam code) ↔
      ((code.restrictScalars F).map (qt2PhaseEquiv F m lam).toLinearMap) ≤
        TauCeti.symplecticDual
          ((code.restrictScalars F).map (qt2PhaseEquiv F m lam).toLinearMap) := by
  rw [← map_qt2Phase_cast_symplecticDualQT2 hlam hinv code]
  exact Iff.symm
    (Submodule.map_le_map_iff_of_injective (qt2PhaseEquiv F m lam).injective _ _)

/-- Bridge equating symplectic self-orthogonality of the phase-space code of
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂` (`lam = 1 ∨ lam = -1`) to the two divisibility criteria. -/
theorem le_symplecticDual_phase_codeOfGenPair_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam_sq : lam = 1 ∨ lam = -1) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    let W := ((codeOfGenPair m lam g₁₁ g₁₂ g₂₂).restrictScalars F).map
      (qt2PhaseEquiv F m lam).toLinearMap
    W ≤ TauCeti.symplecticDual W ↔
      (X ^ m - C lam) ∣ g₁₁ * g₂₂.reverse ∧
        (X ^ m - C lam) ∣
          X ^ g₁₁.natDegree * g₁₁ * g₁₂.reverse - X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse := by
  have hlam : lam ≠ 0 := ne_zero_of_eq_one_or_neg_one hlam_sq
  have hinv : lam⁻¹ = lam := hlam_sq.elim (fun h ↦ by rw [h, inv_one])
    (fun h ↦ by rw [h, inv_neg, inv_one])
  dsimp only
  rw [← le_symplecticDual_phase_iff hlam hinv]
  exact codeOfGenPair_le_cast_symplecticDualQT2_iff hlam_sq h

/-! #### Hermitian self-orthogonality and bridge to `RingEquiv.galoisDual` -/

/-- Necessary and sufficient conjugate-reciprocal divisibility criterion for Hermitian
self-orthogonality of a canonical index-`2` `lam`-quasi-twisted code with `lam * σ lam = 1`. -/
theorem codeOfGenPair_le_cast_hermitianDualQT2_iff {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam_herm : lam * σ lam = 1)
    {g₁₁ g₁₂ g₂₂ : E[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 m (inv_eq_of_mul_eq_one_right (mul_comm lam (σ lam) ▸ hlam_herm))
          (hermitianDualQT2 σ.toRingHom m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂)) ↔
      (X ^ m - C lam) ∣ g₂₂ * conjReciprocal σ.toRingHom g₂₂ ∧
        (X ^ m - C lam) ∣ g₂₂ * conjReciprocal σ.toRingHom g₁₂ ∧
        (X ^ m - C lam) ∣
          X ^ g₁₂.natDegree * g₁₁ * conjReciprocal σ.toRingHom g₁₁ +
            X ^ g₁₁.natDegree * g₁₂ * conjReciprocal σ.toRingHom g₁₂ := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul_eq_one hlam_herm
  have hinv : (σ.toRingHom lam)⁻¹ = lam :=
    inv_eq_of_mul_eq_one_right (mul_comm lam (σ lam) ▸ hlam_herm)
  set code := codeOfGenPair m lam g₁₁ g₁₂ g₂₂
  let g₁ : CQuot E m lam × CQuot E m lam := (toCQuot m lam g₁₁, toCQuot m lam g₁₂)
  let g₂ : CQuot E m lam × CQuot E m lam := (0, toCQuot m lam g₂₂)
  let g₁' : CQuot E m (σ.toRingHom lam)⁻¹ × CQuot E m (σ.toRingHom lam)⁻¹ :=
    (toCQuot m (σ.toRingHom lam)⁻¹ g₁₁, toCQuot m (σ.toRingHom lam)⁻¹ g₁₂)
  let g₂' : CQuot E m (σ.toRingHom lam)⁻¹ × CQuot E m (σ.toRingHom lam)⁻¹ :=
    (0, toCQuot m (σ.toRingHom lam)⁻¹ g₂₂)
  have hcast_g₁ : (castCQuot m hinv.symm g₁.1, castCQuot m hinv.symm g₁.2) = g₁' := by
    ext <;> exact castCQuot_toConstacyclicQuot m hinv.symm _
  have hcast_g₂ : (castCQuot m hinv.symm g₂.1, castCQuot m hinv.symm g₂.2) = g₂' := by
    ext
    · exact map_zero (castCQuot m hinv.symm)
    · exact castCQuot_toConstacyclicQuot m hinv.symm _
  have hle_iff : code ≤ castQTCode2 m hinv (hermitianDualQT2 σ.toRingHom m lam code) ↔
      g₁' ∈ hermitianDualQT2 σ.toRingHom m lam code ∧
        g₂' ∈ hermitianDualQT2 σ.toRingHom m lam code := by
    rw [codeOfGenPair_le_iff, mem_castQTCode2_iff, mem_castQTCode2_iff]
    change (castCQuot m hinv.symm g₁.1, castCQuot m hinv.symm g₁.2) ∈ _ ∧
      (castCQuot m hinv.symm g₂.1, castCQuot m hinv.symm g₂.2) ∈ _ ↔ _
    rw [hcast_g₁, hcast_g₂]
  have hmem_iff : ∀ y : CQuot E m (σ.toRingHom lam)⁻¹ × CQuot E m (σ.toRingHom lam)⁻¹,
      y ∈ hermitianDualQT2 σ.toRingHom m lam code ↔
        (∀ a : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (a • g₁) y = 0) ∧
          (∀ b : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (b • g₂) y = 0) := fun y ↦ by
    rw [mem_hermitianDualQT2_iff hσ hlam]
    refine forall_mem_codeOfGenPair_iff (fun c ↦ hermitianInnerQT2 σ.toRingHom m lam c y = 0) ?_
    intro x z hx hz
    rw [hermitianInnerQT2_eq_euclideanInnerQT2_conj σ.toRingHom hσ] at hx hz ⊢
    rw [euclideanInnerQT2_apply, Prod.fst_add, Prod.snd_add, euclideanInnerQuot_add_left,
      euclideanInnerQuot_add_left, add_add_add_comm, ← euclideanInnerQT2_apply,
      ← euclideanInnerQT2_apply, hx, hz, add_zero]
  have h11 : (∀ a : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (a • g₁) g₁' = 0) ↔
      (X ^ m - C lam) ∣
        X ^ g₁₂.natDegree * g₁₁ * conjReciprocal σ.toRingHom g₁₁ +
          X ^ g₁₁.natDegree * g₁₂ * conjReciprocal σ.toRingHom g₁₂ := by
    simpa only [hermitianInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₁, g₁']
      using forall_hermitianInnerQuot_linear_eq_zero_iff hσ hlam hinv h.natDegree_g₁₁_le
        h.natDegree_g₁₂_le g₁₁ g₁₂
  have h12 : (∀ a : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (a • g₁) g₂' = 0) ↔
      (X ^ m - C lam) ∣ g₂₂ * conjReciprocal σ.toRingHom g₁₂ := by
    have hsimp : ∀ a : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (a • g₁) g₂' =
        hermitianInnerQuot σ.toRingHom m lam (a * toCQuot m lam g₁₂)
          (toCQuot m (σ.toRingHom lam)⁻¹ g₂₂) := fun a ↦ by
      rw [hermitianInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      dsimp only [g₁, g₂']
      rw [hermitianInnerQuot_zero_right hσ, zero_add]
    simp_rw [hsimp]
    exact forall_hermitianInnerQuot_mul_eq_zero_iff hσ hlam hinv h.natDegree_g₁₂_le g₂₂
  have h22 : (∀ b : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (b • g₂) g₂' = 0) ↔
      (X ^ m - C lam) ∣ g₂₂ * conjReciprocal σ.toRingHom g₂₂ := by
    have hsimp : ∀ b : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (b • g₂) g₂' =
        hermitianInnerQuot σ.toRingHom m lam (b * toCQuot m lam g₂₂)
          (toCQuot m (σ.toRingHom lam)⁻¹ g₂₂) := fun b ↦ by
      rw [hermitianInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      dsimp only [g₂, g₂']
      rw [mul_zero, hermitianInnerQuot_zero_left hσ, zero_add]
    simp_rw [hsimp]
    exact forall_hermitianInnerQuot_mul_eq_zero_iff hσ hlam hinv h.natDegree_g₂₂_le g₂₂
  have h12_to_21 : (∀ a : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (a • g₁) g₂' = 0) →
      ∀ b : CQuot E m lam, hermitianInnerQT2 σ.toRingHom m lam (b • g₂) g₁' = 0 := by
    intro ha b
    let S₁ : QTCode2 E m lam := Submodule.span (CQuot E m lam) {g₁}
    have hg₂'_S₁ : g₂' ∈ hermitianDualQT2 σ.toRingHom m lam S₁ := by
      rw [mem_hermitianDualQT2_iff hσ hlam]
      intro c hc
      rw [Submodule.mem_span_singleton] at hc
      obtain ⟨a, rfl⟩ := hc
      exact ha a
    have hsmul_mem := (hermitianDualQT2 σ.toRingHom m lam S₁).smul_mem
      (castCQuot m hinv.symm b) hg₂'_S₁
    have hg₁_g₂' :
        hermitianInnerQT2 σ.toRingHom m lam g₁ (castCQuot m hinv.symm b • g₂') = 0 :=
      (mem_hermitianDualQT2_iff hσ hlam).mp hsmul_mem g₁
        (Submodule.subset_span (Set.mem_singleton _))
    have hcast_smul : castCQuot m hinv.symm b • g₂' =
        (castCQuot m hinv.symm (b • g₂).1, castCQuot m hinv.symm (b • g₂).2) := by
      refine Prod.ext ?_ ?_
      · dsimp only [g₂, g₂']; rw [Prod.smul_fst, Prod.smul_fst, smul_zero, smul_zero, map_zero]
      · dsimp only [g₂, g₂']
        rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, map_mul,
          castCQuot_toConstacyclicQuot]
    rw [hcast_smul, hermitianInnerQT2_apply] at hg₁_g₂'
    dsimp only at hg₁_g₂'
    rw [← σ.map_eq_zero_iff]
    change σ.toRingHom (hermitianInnerQT2 σ.toRingHom m lam (b • g₂) g₁') = 0
    rw [← hcast_g₁, hermitianInnerQT2_apply]
    dsimp only
    rw [map_add, hermitianInnerQuot_cast_conj_symm hσ hinv,
      hermitianInnerQuot_cast_conj_symm hσ hinv]
    exact hg₁_g₂'
  rw [hle_iff, hmem_iff g₁', hmem_iff g₂', h11, h12, h22]
  constructor
  · rintro ⟨⟨hc3, _⟩, ⟨hc2, hc1⟩⟩
    exact ⟨hc1, hc2, hc3⟩
  · rintro ⟨hc1, hc2, hc3⟩
    exact ⟨⟨hc3, h12_to_21 (h12.mpr hc2)⟩, ⟨hc2, hc1⟩⟩

/-- Under `qt2InterleavedEquiv`, `castQTCode2 m hinv (hermitianDualQT2 σ.toRingHom m lam code)`
coincides with `RingEquiv.galoisDual σ` of the interleaved image of `code`. -/
theorem map_qt2Interleaved_cast_hermitianDualQT2 {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    (hinv : (σ.toRingHom lam)⁻¹ = lam) (code : QTCode2 E m lam) :
    ((castQTCode2 m hinv (hermitianDualQT2 σ.toRingHom m lam code)).restrictScalars E).map
        (qt2InterleavedEquiv E m lam).toLinearMap =
      RingEquiv.galoisDual σ
        ((code.restrictScalars E).map (qt2InterleavedEquiv E m lam).toLinearMap) := by
  let e₂ := prodEquivFinTwo (CQuot E m lam)
  let e₂' := prodEquivFinTwo (CQuot E m (σ.toRingHom lam)⁻¹)
  have hinner : ∀ x y,
      hermitianInnerQT σ.toRingHom m 2 lam (e₂ x) (e₂' y) =
        hermitianInnerQT2 σ.toRingHom m lam x y := fun x y ↦ by
    rw [hermitianInnerQT_apply, Fin.sum_univ_two]
    dsimp only [e₂, e₂']
    rw [prodEquivFinTwo_apply, prodEquivFinTwo_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hermitianInnerQT2_apply σ.toRingHom m lam x y).symm
  have hdual : (hermitianDualQT2 σ.toRingHom m lam code).map e₂'.toLinearMap =
      hermitianDualQT σ.toRingHom m 2 lam (code.map e₂.toLinearMap) := by
    ext v; rw [Submodule.mem_map, mem_hermitianDualQT_iff hσ hlam]; constructor
    · rintro ⟨d, hd, rfl⟩ u ⟨c, hc, rfl⟩
      rw [mem_hermitianDualQT2_iff hσ hlam] at hd
      change hermitianInnerQT σ.toRingHom m 2 lam (e₂ c) (e₂' d) = 0
      rw [hinner]; exact hd c hc
    · intro hv; refine ⟨e₂'.symm v, ?_, e₂'.apply_symm_apply v⟩
      rw [mem_hermitianDualQT2_iff hσ hlam]; intro c hc
      rw [← hinner, e₂'.apply_symm_apply]; exact hv (e₂ c) ⟨c, hc, rfl⟩
  rw [map_qt2Interleaved_cast_eq hinv (hermitianDualQT2 σ.toRingHom m lam code),
    map_qt2Interleaved_eq_map_interleaved (hermitianDualQT2 σ.toRingHom m lam code),
    map_qt2Interleaved_eq_map_interleaved code, hdual]
  exact map_interleaved_hermitianDualQT hσ hlam (code.map e₂.toLinearMap)

/-- Equivalence between `code ≤ castQTCode2 m hinv (hermitianDualQT2 σ.toRingHom m lam code)` and
`W ≤ RingEquiv.galoisDual σ W` on the interleaved image `W`. -/
theorem le_galoisDual_interleaved_iff {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    (hinv : (σ.toRingHom lam)⁻¹ = lam) (code : QTCode2 E m lam) :
    code ≤ castQTCode2 m hinv (hermitianDualQT2 σ.toRingHom m lam code) ↔
      ((code.restrictScalars E).map (qt2InterleavedEquiv E m lam).toLinearMap) ≤
        RingEquiv.galoisDual σ
          ((code.restrictScalars E).map (qt2InterleavedEquiv E m lam).toLinearMap) := by
  rw [← map_qt2Interleaved_cast_hermitianDualQT2 hσ hlam hinv code]
  exact Iff.symm
    (Submodule.map_le_map_iff_of_injective (qt2InterleavedEquiv E m lam).injective _ _)

/-- Bridge equating Hermitian self-orthogonality of the interleaved linear code of
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂` (`lam * σ lam = 1`) to the three conjugate-reciprocal
divisibility criteria. -/
theorem le_galoisDual_interleaved_codeOfGenPair_iff {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam_herm : lam * σ lam = 1)
    {g₁₁ g₁₂ g₂₂ : E[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    let W := ((codeOfGenPair m lam g₁₁ g₁₂ g₂₂).restrictScalars E).map
      (qt2InterleavedEquiv E m lam).toLinearMap
    W ≤ RingEquiv.galoisDual σ W ↔
      (X ^ m - C lam) ∣ g₂₂ * conjReciprocal σ.toRingHom g₂₂ ∧
        (X ^ m - C lam) ∣ g₂₂ * conjReciprocal σ.toRingHom g₁₂ ∧
        (X ^ m - C lam) ∣
          X ^ g₁₂.natDegree * g₁₁ * conjReciprocal σ.toRingHom g₁₁ +
            X ^ g₁₁.natDegree * g₁₂ * conjReciprocal σ.toRingHom g₁₂ := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul_eq_one hlam_herm
  have hinv : (σ.toRingHom lam)⁻¹ = lam :=
    inv_eq_of_mul_eq_one_right (mul_comm lam (σ lam) ▸ hlam_herm)
  dsimp only
  rw [← le_galoisDual_interleaved_iff hσ hlam hinv]
  exact codeOfGenPair_le_cast_hermitianDualQT2_iff hσ hlam_herm h

/-! #### CSS Euclidean dual containment -/

/-- Symmetry of Euclidean dual containment between index-`2` `lam`- and `lam⁻¹`-quasi-twisted
codes (`lam ≠ 0`). -/
theorem le_cast_euclideanDualQT2_iff_le_euclideanDualQT2 {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) (C₁ : QTCode2 F m lam) (C₂ : QTCode2 F m lam⁻¹) :
    C₁ ≤ castQTCode2 m (inv_inv lam) (euclideanDualQT2 m lam⁻¹ C₂) ↔
      C₂ ≤ euclideanDualQT2 m lam C₁ := by
  have hinner : ∀ (c₁ : CQuot F m lam × CQuot F m lam) (c₂ : CQuot F m lam⁻¹ × CQuot F m lam⁻¹),
      euclideanInnerQT2 m lam⁻¹ c₂
          (castCQuot m (inv_inv lam).symm c₁.1, castCQuot m (inv_inv lam).symm c₁.2) =
        euclideanInnerQT2 m lam c₁ c₂ := fun c₁ c₂ ↦ by
    simp only [euclideanInnerQT2_apply, euclideanInnerQuot_apply, reprPoly_castCQuot]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  constructor
  · intro h12 c₂ hc₂
    rw [mem_euclideanDualQT2_iff hlam]
    intro c₁ hc₁
    have hc₁_cast := h12 hc₁
    rw [mem_castQTCode2_iff, mem_euclideanDualQT2_iff (inv_ne_zero hlam)] at hc₁_cast
    rw [← hinner]
    exact hc₁_cast c₂ hc₂
  · intro h21 c₁ hc₁
    rw [mem_castQTCode2_iff, mem_euclideanDualQT2_iff (inv_ne_zero hlam)]
    intro c₂ hc₂
    rw [hinner]
    exact (mem_euclideanDualQT2_iff hlam).mp (h21 hc₂) c₁ hc₁

/-- Necessary and sufficient divisibility criterion for `C₂ ≤ euclideanDualQT2 m lam C₁`, where
`C₁` has canonical upper-triangular generators and `C₂` has lower-triangular generators (without
requiring `f₁₁` or `f₂₂` to divide `X ^ m - C lam⁻¹`). -/
theorem codeOfLowerGenPair_le_euclideanDualQT2_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) (f₁₁ f₂₁ f₂₂ : F[X]) :
    codeOfLowerGenPair m lam⁻¹ f₁₁ f₂₁ f₂₂ ≤
        euclideanDualQT2 m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) ↔
      (X ^ m - C lam⁻¹) ∣ g₁₁.reverse * f₁₁ ∧
        (X ^ m - C lam⁻¹) ∣ g₂₂.reverse * f₂₂ ∧
        (X ^ m - C lam⁻¹) ∣
          X ^ g₁₂.natDegree * f₂₁ * g₁₁.reverse + X ^ g₁₁.natDegree * f₂₂ * g₁₂.reverse := by
  set C₁ := codeOfGenPair m lam g₁₁ g₁₂ g₂₂
  set C₂ := codeOfLowerGenPair m lam⁻¹ f₁₁ f₂₁ f₂₂
  let g₁ : CQuot F m lam × CQuot F m lam := (toCQuot m lam g₁₁, toCQuot m lam g₁₂)
  let g₂ : CQuot F m lam × CQuot F m lam := (0, toCQuot m lam g₂₂)
  let f₁ : CQuot F m lam⁻¹ × CQuot F m lam⁻¹ := (toCQuot m lam⁻¹ f₁₁, 0)
  let f₂ : CQuot F m lam⁻¹ × CQuot F m lam⁻¹ := (toCQuot m lam⁻¹ f₂₁, toCQuot m lam⁻¹ f₂₂)
  have hle_iff : C₂ ≤ euclideanDualQT2 m lam C₁ ↔
      f₁ ∈ euclideanDualQT2 m lam C₁ ∧ f₂ ∈ euclideanDualQT2 m lam C₁ :=
    codeOfLowerGenPair_le_iff (euclideanDualQT2 m lam C₁)
  have hmem_iff := mem_euclideanDualQT2_codeOfGenPair_iff (m := m) hlam g₁₁ g₁₂ g₂₂
  have h11 : (∀ a : CQuot F m lam, euclideanInnerQT2 m lam (a • g₁) f₁ = 0) ↔
      (X ^ m - C lam⁻¹) ∣ g₁₁.reverse * f₁₁ := by
    have heq := forall_euclideanInnerQuot_mul_eq_zero_iff hlam h.natDegree_g₁₁_le f₁₁
    rw [mul_comm f₁₁ g₁₁.reverse] at heq
    simpa only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₁, f₁,
      euclideanInnerQuot_zero_right, add_zero] using heq
  have h21 : ∀ b : CQuot F m lam,
      euclideanInnerQT2 m lam (b • (0, toCQuot m lam g₂₂)) f₁ = 0 := fun b ↦ by
    simp [euclideanInnerQT2_apply, f₁]
  have h22 : (∀ b : CQuot F m lam, euclideanInnerQT2 m lam (b • g₂) f₂ = 0) ↔
      (X ^ m - C lam⁻¹) ∣ g₂₂.reverse * f₂₂ := by
    have heq := forall_euclideanInnerQuot_mul_eq_zero_iff hlam h.natDegree_g₂₂_le f₂₂
    rw [mul_comm f₂₂ g₂₂.reverse] at heq
    simpa only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₂, f₂,
      mul_zero, euclideanInnerQuot_zero_left, zero_add] using heq
  have h12 : (∀ a : CQuot F m lam, euclideanInnerQT2 m lam (a • g₁) f₂ = 0) ↔
      (X ^ m - C lam⁻¹) ∣
        X ^ g₁₂.natDegree * f₂₁ * g₁₁.reverse + X ^ g₁₁.natDegree * f₂₂ * g₁₂.reverse := by
    simpa only [euclideanInnerQT2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, g₁, f₂]
      using forall_euclideanInnerQuot_linear_eq_zero_iff hlam h.natDegree_g₁₁_le
        h.natDegree_g₁₂_le f₂₁ f₂₂
  rw [hle_iff, hmem_iff f₁, hmem_iff f₂, h11, h22, h12]
  simp only [h21]
  tauto

/-- Necessary and sufficient divisibility criterion for CSS dual containment
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ≤ castQTCode2 m (inv_inv lam) (euclideanDualQT2 m lam⁻¹ C₂)`
(without requiring `f₁₁` or `f₂₂` to divide `X ^ m - C lam⁻¹`). -/
theorem codeOfGenPair_le_cast_euclideanDualQT2_lower_iff {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) (f₁₁ f₂₁ f₂₂ : F[X]) :
    codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 m (inv_inv lam)
          (euclideanDualQT2 m lam⁻¹ (codeOfLowerGenPair m lam⁻¹ f₁₁ f₂₁ f₂₂)) ↔
      (X ^ m - C lam⁻¹) ∣ g₁₁.reverse * f₁₁ ∧
        (X ^ m - C lam⁻¹) ∣ g₂₂.reverse * f₂₂ ∧
        (X ^ m - C lam⁻¹) ∣
          X ^ g₁₂.natDegree * f₂₁ * g₁₁.reverse + X ^ g₁₁.natDegree * f₂₂ * g₁₂.reverse := by
  rw [le_cast_euclideanDualQT2_iff_le_euclideanDualQT2 hlam]
  exact codeOfLowerGenPair_le_euclideanDualQT2_iff hlam h f₁₁ f₂₁ f₂₂

end Papers.arxiv_2603_06309
