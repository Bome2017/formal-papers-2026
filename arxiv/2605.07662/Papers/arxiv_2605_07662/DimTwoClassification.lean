module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CircleCovering
public import Papers.arxiv_2605_07662.Defs

/-!
# Direction-Preserving Number Representations: Two-Dimensional Classification

Formalization of the product code covering objective `F_n(A)`, the fixed-cardinality optimal
product code covering value `w_{n,q}`, the pointwise comparison with optimal spherical codes, and
the complete classification of directional coverage in dimension `2`.

In dimension `2`, any finite scalar alphabet `A` with `|A| ≥ 2` either has a directional collision
(via `0 ∈ A`, two distinct positive elements, or two distinct negative elements), forcing
`|P_2(A)| ≤ |A|^2 - 1` and `F_2(A) ≥ π / (|A|^2 - 1) > π / |A|^2`, or has the binary opposite-sign
form `A = {-u, v}` with `u, v > 0`. In the binary no-collision case, `P_2(A)` has `4` directions
and achieves covering radius `π / 4` if and only if `P_2(A)` is equally spaced on `S^1`, which
occurs if and only if `u = v` (the antipodal alphabet `{-a, a}`). Consequently, for `q ≥ 3`
(and in particular for bit-width `b ≥ 2`, as well as the concrete 4-bit `E2M1` format), every
`q`-element product code is strictly suboptimal relative to `q^2`-point spherical codes, with
uniform gap `optSphericalCovRad 2 (q^2) < bestProdCovObj 2 q`.

## Main declarations

* `Papers.arxiv_2605_07662.prodCovObj` (`prodCovObj_def`, `prodCovObj_nonneg`,
  `prodCovObj_le_pi`, `prodCovObj_mono`, `prodCovObj_smul`): product code covering objective
  `F_n(A)` and its basic bounds, antitonicity, and positive-scaling invariance.
* `Papers.arxiv_2605_07662.bestProdCovObj` (`bestProdCovObj_def`, `bestProdCovObj_le`,
  `le_bestProdCovObj`, `bestProdCovObj_nonneg`, `bestProdCovObj_le_pi`): optimal product code
  covering objective `w_{n,q}` over `q`-element scalar alphabets.
* `Papers.arxiv_2605_07662.pointwise_comparison_spherical`: pointwise inequality
  `optSphericalCovRad n (prodDirCode n A).card ≤ prodCovObj n A` for `2 ≤ n`.
* `Papers.arxiv_2605_07662.prodDirCode_two_card_le_of_collision` and
  `Papers.arxiv_2605_07662.dim2_collision`: collision cardinality bound and strict covering
  separation when `0 ∈ A` or `A` has two distinct elements of the same sign.
* `Papers.arxiv_2605_07662.no_collision_case`,
  `Papers.arxiv_2605_07662.binary_no_collision_card`,
  `Papers.arxiv_2605_07662.binary_no_collision_tfae`,
  `Papers.arxiv_2605_07662.binary_no_collision_eq_of_eq`, and
  `Papers.arxiv_2605_07662.binary_no_collision_gt_of_ne`: reduction of collision-free alphabets to
  `{-u, v}` (`u, v > 0`) and characterization of optimal `π / 4` coverage by `u = v`.
* `Papers.arxiv_2605_07662.dim2_classification`,
  `Papers.arxiv_2605_07662.dim2_classification_iff`,
  `Papers.arxiv_2605_07662.dim2_exact_bits_ge_two`,
  `Papers.arxiv_2605_07662.dim2_exact_bits_one`,
  `Papers.arxiv_2605_07662.dim2_qge3`,
  `Papers.arxiv_2605_07662.dim2_q_eq_two_eq_iff`, and
  `Papers.arxiv_2605_07662.e2m1_dim2_suboptimal`: complete dimension-`2` classification,
  exact-bit consequences, uniform `q ≥ 3` strict separation, and `E2M1` suboptimality witness.

## Source correspondence

* `arXiv:2605.07662v1`:
  - Section III:
    `prodCovObj`, `bestProdCovObj`, `prodCovObj_smul`.
  - Section IV:
    `dim2_classification`, `dim2_classification_iff`, `dim2_exact_bits_ge_two`,
    `dim2_exact_bits_one`.
  - Appendix A:
    `pointwise_comparison_spherical`, `prodDirCode_two_card_le_of_collision`, `dim2_collision`,
    `no_collision_case`, `binary_no_collision_card`, `binary_no_collision_tfae`,
    `binary_no_collision_eq_of_eq`, `binary_no_collision_gt_of_ne`, `dim2_qge3`,
    `dim2_q_eq_two_eq_iff`.
  - Section I / Section VIII (`e2m1Alphabet` in dimension `2`): `e2m1_dim2_suboptimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace InnerProductGeometry
export PaperLib.InnerProductGeometry (IsEquallySpacedOnCircle)
end InnerProductGeometry

open scoped InnerProductSpace

namespace Papers.arxiv_2605_07662

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
  simp at h0

/-! ### 1. Product Code Covering Objective and Optimal Value -/

section CoveringObjective

/-- The product code covering objective `F_n(A)` of a finite real alphabet `A` in dimension `n`,
defined as the spherical covering radius of `prodDirSet n A`. -/
noncomputable def prodCovObj (n : ℕ) (A : Finset ℝ) : ℝ :=
  InnerProductGeometry.sphericalCovRad (prodDirSet n A)

/-- Definitional unfolding of `prodCovObj`. -/
theorem prodCovObj_def (n : ℕ) (A : Finset ℝ) :
    prodCovObj n A = InnerProductGeometry.sphericalCovRad (prodDirSet n A) :=
  rfl

/-- For `1 ≤ n`, the product code covering objective `prodCovObj n A` is nonnegative. -/
theorem prodCovObj_nonneg {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ) :
    0 ≤ prodCovObj n A := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact InnerProductGeometry.sphericalCovRad_nonneg (prodDirSet n A)

/-- For `1 ≤ n`, the product code covering objective `prodCovObj n A` is at most `π`. -/
theorem prodCovObj_le_pi {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ) :
    prodCovObj n A ≤ Real.pi := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact InnerProductGeometry.sphericalCovRad_le_pi (prodDirSet n A)

/-- Enlarging the scalar alphabet does not increase `prodCovObj`. -/
theorem prodCovObj_mono {n : ℕ} {A B : Finset ℝ} (hAB : A ⊆ B) :
    prodCovObj n B ≤ prodCovObj n A :=
  InnerProductGeometry.sphericalCovRad_antitone (prodDirSet_mono hAB)

/-- Positive scaling of a scalar alphabet leaves `prodCovObj` unchanged. -/
@[simp]
theorem prodCovObj_smul (n : ℕ) (A : Finset ℝ) {r : ℝ} (hr : 0 < r) :
    prodCovObj n (A.image (r * ·)) = prodCovObj n A := by
  rw [prodCovObj_def, prodDirSet_smul n A hr, prodCovObj_def]

/-- The optimal product code covering value `w_{n,q}` over all `q`-element finite real
alphabets `A`. -/
noncomputable def bestProdCovObj (n q : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset ℝ, IsScalarAlphabet q A ∧ prodCovObj n A = r}

/-- Definitional unfolding of `bestProdCovObj`. -/
theorem bestProdCovObj_def (n q : ℕ) :
    bestProdCovObj n q =
      sInf {r : ℝ | ∃ A : Finset ℝ, IsScalarAlphabet q A ∧ prodCovObj n A = r} :=
  rfl

private lemma bddBelow_bestProdCovObjSet (n q : ℕ) :
    BddBelow {r : ℝ | ∃ A : Finset ℝ, IsScalarAlphabet q A ∧ prodCovObj n A = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨A, _, rfl⟩
  rcases n with _ | n
  · have hemp : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun x ↦ by
        have hn := mem_sphere_zero_iff_norm.1 x.2
        rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hn
        exact zero_ne_one hn⟩
    simp [prodCovObj_def, InnerProductGeometry.sphericalCovRad_def]
  · exact prodCovObj_nonneg (Nat.succ_pos n) A

/-- Every `q`-element scalar alphabet `A` satisfies `bestProdCovObj n q ≤ prodCovObj n A`. -/
theorem bestProdCovObj_le {n q : ℕ} {A : Finset ℝ} (hA : IsScalarAlphabet q A) :
    bestProdCovObj n q ≤ prodCovObj n A :=
  csInf_le (bddBelow_bestProdCovObjSet n q) ⟨A, hA, rfl⟩

/-- If `1 ≤ q` and every `q`-element scalar alphabet `A` satisfies `r ≤ prodCovObj n A`, then
`r ≤ bestProdCovObj n q`. -/
theorem le_bestProdCovObj {n q : ℕ} (hq : 1 ≤ q) {r : ℝ}
    (hr : ∀ A : Finset ℝ, IsScalarAlphabet q A → r ≤ prodCovObj n A) :
    r ≤ bestProdCovObj n q := by
  let posPart : Finset ℝ := (Finset.range (q - 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ))
  let A₀ : Finset ℝ := insert 0 posPart
  have h0 : (0 : ℝ) ∉ posPart := by
    rw [Finset.mem_image]
    rintro ⟨k, _, hk⟩
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    linarith
  have hinj : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) := by
    intro j k hjk
    exact Nat.succ_injective (Nat.cast_injective hjk)
  have hA₀ : IsScalarAlphabet q A₀ := by
    rw [isScalarAlphabet_iff, Finset.card_insert_of_notMem h0,
      Finset.card_image_of_injective _ hinj, Finset.card_range, Nat.sub_add_cancel hq]
  rw [bestProdCovObj_def]
  refine le_csInf ⟨prodCovObj n A₀, ⟨A₀, hA₀, rfl⟩⟩ ?_
  rintro x ⟨A, hA, rfl⟩
  exact hr A hA

/-- For `1 ≤ n`, `bestProdCovObj n q` is nonnegative. -/
theorem bestProdCovObj_nonneg {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    0 ≤ bestProdCovObj n q := by
  rw [bestProdCovObj_def]
  exact Real.sInf_nonneg fun r ⟨A, _, hr⟩ ↦ hr ▸ prodCovObj_nonneg hn A

/-- For `1 ≤ n`, `bestProdCovObj n q` is at most `π`. -/
theorem bestProdCovObj_le_pi {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    bestProdCovObj n q ≤ Real.pi := by
  let A₀ : Finset ℝ := (Finset.range q).image Nat.cast
  have hA₀ : IsScalarAlphabet q A₀ := by
    rw [isScalarAlphabet_iff, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range]
  exact (bestProdCovObj_le hA₀).trans (prodCovObj_le_pi hn A₀)

end CoveringObjective

/-! ### 2. Pointwise Comparison with Spherical Codes -/

section PointwiseComparison

/-- Pointwise comparison with spherical codes: for `2 ≤ n` and every finite scalar alphabet `A`,
`optSphericalCovRad n (prodDirCode n A).card ≤ prodCovObj n A`. -/
theorem pointwise_comparison_spherical {n : ℕ} (hn : 2 ≤ n) (A : Finset ℝ) :
    InnerProductGeometry.optSphericalCovRad n (prodDirCode n A).card ≤ prodCovObj n A := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le (by omega)
  rw [prodCovObj_def, prodDirSet_def]
  exact InnerProductGeometry.optSphericalCovRad_le_of_card_eq rfl

end PointwiseComparison

/-! ### 3. Collisions in Dimension Two -/

section DimTwoCollisions

private lemma prodDirCode_two_card_le_of_same_sign {A : Finset ℝ} {a b : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hdiv : 0 < b / a) :
    (prodDirCode 2 A).card ≤ A.card ^ 2 - 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [div_zero] at hdiv
    exact lt_irrefl 0 hdiv
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_div] at hdiv
    exact lt_irrefl 0 hdiv
  let raw : Finset (EuclideanSpace ℝ (Fin 2)) :=
    ((Fintype.piFinset fun _ : Fin 2 ↦ A).map
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm.toEmbedding).erase 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ a
  let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ b
  have hx₁0 : x₁ ≠ 0 := fun h ↦ ha0 (congrArg (· (0 : Fin 2)) h)
  have hx₂0 : x₂ ≠ 0 := fun h ↦ hb0 (congrArg (· (0 : Fin 2)) h)
  have hx₁_mem : x₁ ∈ raw :=
    Finset.mem_erase.mpr ⟨hx₁0, Finset.mem_map.mpr
      ⟨fun _ ↦ a, Fintype.mem_piFinset.mpr fun _ ↦ ha, rfl⟩⟩
  have hx₂_mem : x₂ ∈ raw :=
    Finset.mem_erase.mpr ⟨hx₂0, Finset.mem_map.mpr
      ⟨fun _ ↦ b, Fintype.mem_piFinset.mpr fun _ ↦ hb, rfl⟩⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hab (congrArg (· (0 : Fin 2)) h)
  let y₁ : raw := ⟨x₁, hx₁_mem⟩
  let y₂ : raw := ⟨x₂, hx₂_mem⟩
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hx₁₂ (congrArg Subtype.val h)
  have hsmul : ‖x₁‖⁻¹ • x₁ = ‖x₂‖⁻¹ • x₂ := by
    have hx₂_eq : x₂ = (b / a) • x₁ := by
      ext i
      change b = (b / a) * a
      rw [div_mul_cancel₀ b ha0]
    rw [hx₂_eq, norm_smul, Real.norm_of_nonneg hdiv.le, mul_inv_rev, smul_smul,
      inv_mul_cancel_right₀ hdiv.ne']
  rw [prodDirCode_def 2 A]
  set f : raw → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x ↦
    ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x.1)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Finset.mem_erase.mp x.2).1)])⟩
  have hfy : f y₁ = f y₂ := Subtype.ext hsmul
  have himg_eq : raw.attach.image f = (raw.attach.erase y₂).image f := by
    ext z
    simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hy2 : y = y₂
      · exact ⟨y₁, ⟨hy₁₂, Finset.mem_attach raw y₁⟩, hy2 ▸ hfy⟩
      · exact ⟨y, ⟨hy2, hy⟩, rfl⟩
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hraw_card : raw.card ≤ A.card ^ 2 := by
    calc
      raw.card
        ≤ ((Fintype.piFinset fun _ : Fin 2 ↦ A).map
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm.toEmbedding).card := Finset.card_erase_le
      _ = (Fintype.piFinset fun _ : Fin 2 ↦ A).card := Finset.card_map _
      _ = A.card ^ 2 := by simp
  calc
    (raw.attach.image f).card
      = ((raw.attach.erase y₂).image f).card := by rw [himg_eq]
    _ ≤ (raw.attach.erase y₂).card := Finset.card_image_le
    _ = raw.attach.card - 1 := Finset.card_erase_of_mem (Finset.mem_attach raw y₂)
    _ = raw.card - 1 := by rw [Finset.card_attach]
    _ ≤ A.card ^ 2 - 1 := Nat.sub_le_sub_right hraw_card 1

/-- If either `0 ∈ A`, `A` contains two distinct positive elements, or `A` contains two distinct
negative elements, then `(prodDirCode 2 A).card ≤ A.card ^ 2 - 1`. -/
theorem prodDirCode_two_card_le_of_collision {A : Finset ℝ}
    (hcol : (0 : ℝ) ∈ A ∨ (∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ 0 < b ∧ a ≠ b) ∨
      (∃ a ∈ A, ∃ b ∈ A, a < 0 ∧ b < 0 ∧ a ≠ b)) :
    (prodDirCode 2 A).card ≤ A.card ^ 2 - 1 := by
  rcases hcol with h0 | ⟨a, ha, b, hb, ha0, hb0, hab⟩ | ⟨a, ha, b, hb, ha0, hb0, hab⟩
  · exact prodDirCode_card_le_sub_one_of_zero_mem h0 (by omega)
  · exact prodDirCode_two_card_le_of_same_sign ha hb hab (div_pos hb0 ha0)
  · exact prodDirCode_two_card_le_of_same_sign ha hb hab (div_pos_of_neg_of_neg hb0 ha0)

/-- Dimension-`2` collision bound: under any collision condition on a finite alphabet `A` with
`2 ≤ A.card`, `(prodDirCode 2 A).card ≤ A.card ^ 2 - 1`,
`π / (A.card ^ 2 - 1) ≤ prodCovObj 2 A`, and
`optSphericalCovRad 2 (A.card ^ 2) < prodCovObj 2 A`. -/
theorem dim2_collision {A : Finset ℝ} (hA : 2 ≤ A.card)
    (hcol : (0 : ℝ) ∈ A ∨ (∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ 0 < b ∧ a ≠ b) ∨
      (∃ a ∈ A, ∃ b ∈ A, a < 0 ∧ b < 0 ∧ a ≠ b)) :
    (prodDirCode 2 A).card ≤ A.card ^ 2 - 1 ∧
      Real.pi / ((A.card : ℝ) ^ 2 - 1) ≤ prodCovObj 2 A ∧
      InnerProductGeometry.optSphericalCovRad 2 (A.card ^ 2) < prodCovObj 2 A := by
  have hcard : (prodDirCode 2 A).card ≤ A.card ^ 2 - 1 :=
    prodDirCode_two_card_le_of_collision hcol
  obtain ⟨c, hcA, hc0⟩ :=
    exists_ne_zero_of_isScalarAlphabet ((isScalarAlphabet_iff A.card A).mpr rfl) hA
  have hne : (prodDirCode 2 A).Nonempty := prodDirCode_nonempty (by omega) ⟨c, hcA, hc0⟩
  have hpos_card : 1 ≤ (prodDirCode 2 A).card := Finset.card_pos.mpr hne
  have hcov_ge : Real.pi / ((prodDirCode 2 A).card : ℝ) ≤ prodCovObj 2 A := by
    rw [prodCovObj_def, prodDirSet_def]
    exact PaperLib.InnerProductGeometry.pi_div_card_le_sphericalCovRad (prodDirCode 2 A) hpos_card
  have hq2_ge4 : 4 ≤ A.card ^ 2 := by
    have : 2 * 2 ≤ A.card * A.card := Nat.mul_le_mul hA hA
    simpa [sq] using this
  have hq2_ge1 : 1 ≤ A.card ^ 2 := by omega
  have hle_real : ((prodDirCode 2 A).card : ℝ) ≤ (A.card : ℝ) ^ 2 - 1 := by
    have h1 : ((prodDirCode 2 A).card : ℝ) ≤ ((A.card ^ 2 - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    rw [Nat.cast_sub hq2_ge1, Nat.cast_pow, Nat.cast_one] at h1
    exact h1
  have hcard_pos_real : (0 : ℝ) < ((prodDirCode 2 A).card : ℝ) := Nat.cast_pos.mpr hpos_card
  have hmid : Real.pi / ((A.card : ℝ) ^ 2 - 1) ≤ prodCovObj 2 A :=
    (div_le_div_of_nonneg_left Real.pi_pos.le hcard_pos_real hle_real).trans hcov_ge
  have hsub_pos : (0 : ℝ) < (A.card : ℝ) ^ 2 - 1 := by linarith
  have hopt : InnerProductGeometry.optSphericalCovRad 2 (A.card ^ 2) =
      Real.pi / (A.card : ℝ) ^ 2 := by
    rw [PaperLib.InnerProductGeometry.optSphericalCovRad_two_eq hq2_ge1, Nat.cast_pow]
  have hlt : InnerProductGeometry.optSphericalCovRad 2 (A.card ^ 2) < prodCovObj 2 A := by
    rw [hopt]
    exact (div_lt_div_of_pos_left Real.pi_pos hsub_pos (by linarith)).trans_le hmid
  exact ⟨hcard, hmid, hlt⟩

end DimTwoCollisions

/-! ### 4. Binary No-Collision Case -/

section BinaryNoCollision

/-- If `2 ≤ A.card`, `0 ∉ A`, `A` has at most one positive element, and `A` has at most one
negative element, then `A = {-u, v}` for some `u, v > 0` and `A.card = 2`. -/
theorem no_collision_case {A : Finset ℝ} (hA : 2 ≤ A.card) (h0 : (0 : ℝ) ∉ A)
    (hpos : ∀ a ∈ A, ∀ b ∈ A, 0 < a → 0 < b → a = b)
    (hneg : ∀ a ∈ A, ∀ b ∈ A, a < 0 → b < 0 → a = b) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ A = {-u, v} ∧ A.card = 2 := by
  have h1 : 1 < A.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  have hex_pos : ∃ v ∈ A, 0 < v := by
    by_contra! hno
    have ha_neg : a < 0 := lt_of_le_of_ne (hno a ha) (fun h ↦ h0 (h ▸ ha))
    have hb_neg : b < 0 := lt_of_le_of_ne (hno b hb) (fun h ↦ h0 (h ▸ hb))
    exact hab (hneg a ha b hb ha_neg hb_neg)
  have hex_neg : ∃ w ∈ A, w < 0 := by
    by_contra! hno
    have ha_pos : 0 < a := lt_of_le_of_ne (hno a ha) (fun h ↦ h0 (h.symm ▸ ha))
    have hb_pos : 0 < b := lt_of_le_of_ne (hno b hb) (fun h ↦ h0 (h.symm ▸ hb))
    exact hab (hpos a ha b hb ha_pos hb_pos)
  obtain ⟨v, hvA, hv_pos⟩ := hex_pos
  obtain ⟨w, hwA, hw_neg⟩ := hex_neg
  have hAeq : A = {-(-w), v} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_neg]
    constructor
    · intro hxA
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxA)
      rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · exact Or.inl (hneg x hxA w hwA hx_neg hw_neg)
      · exact Or.inr (hpos x hxA v hvA hx_pos hv_pos)
    · rintro (rfl | rfl)
      · exact hwA
      · exact hvA
  refine ⟨-w, v, neg_pos.mpr hw_neg, hv_pos, hAeq, ?_⟩
  rw [hAeq, Finset.card_pair (by linarith)]

private noncomputable def unitPair (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨‖WithLp.toLp 2 ![a, b]‖⁻¹ • WithLp.toLp 2 ![a, b], mem_sphere_zero_iff_norm.mpr (by
    have hx0 : WithLp.toLp 2 ![a, b] ≠ 0 := by
      intro h
      apply hab
      have h0 : (WithLp.toLp 2 ![a, b]) 0 = 0 := congrArg (· 0) h
      have h1 : (WithLp.toLp 2 ![a, b]) 1 = 0 := congrArg (· 1) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      rw [h0, h1]
      norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])⟩

private lemma norm_toLp_pair (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma unitPair_apply_zero (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (unitPair a b hab : EuclideanSpace ℝ (Fin 2)) 0 = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  change ‖WithLp.toLp 2 ![a, b]‖⁻¹ * (WithLp.toLp 2 ![a, b]) 0 = _
  rw [norm_toLp_pair, inv_mul_eq_div]
  rfl

private lemma unitPair_apply_one (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (unitPair a b hab : EuclideanSpace ℝ (Fin 2)) 1 = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  change ‖WithLp.toLp 2 ![a, b]‖⁻¹ * (WithLp.toLp 2 ![a, b]) 1 = _
  rw [norm_toLp_pair, inv_mul_eq_div]
  rfl

private lemma sqrt_sum_sq_pos {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    0 < Real.sqrt (a ^ 2 + b ^ 2) :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) hab.symm)

private lemma unitPair_zero_pos {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (ha : 0 < a) :
    0 < (unitPair a b hab : EuclideanSpace ℝ (Fin 2)) 0 := by
  rw [unitPair_apply_zero]
  exact div_pos ha (sqrt_sum_sq_pos hab)

private lemma unitPair_zero_neg {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (ha : a < 0) :
    (unitPair a b hab : EuclideanSpace ℝ (Fin 2)) 0 < 0 := by
  rw [unitPair_apply_zero]
  exact div_neg_of_neg_of_pos ha (sqrt_sum_sq_pos hab)

private lemma unitPair_one_pos {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (hb : 0 < b) :
    0 < (unitPair a b hab : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [unitPair_apply_one]
  exact div_pos hb (sqrt_sum_sq_pos hab)

private lemma unitPair_one_neg {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (hb : b < 0) :
    (unitPair a b hab : EuclideanSpace ℝ (Fin 2)) 1 < 0 := by
  rw [unitPair_apply_one]
  exact div_neg_of_neg_of_pos hb (sqrt_sum_sq_pos hab)

private lemma unitPair_ne_of_zero {a₁ b₁ : ℝ} {h₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0}
    {a₂ b₂ : ℝ} {h₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0}
    (h : (unitPair a₁ b₁ h₁ : EuclideanSpace ℝ (Fin 2)) 0 ≠
      (unitPair a₂ b₂ h₂ : EuclideanSpace ℝ (Fin 2)) 0) :
    unitPair a₁ b₁ h₁ ≠ unitPair a₂ b₂ h₂ :=
  fun heq ↦ h (congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    (p : EuclideanSpace ℝ (Fin 2)) 0) heq)

private lemma unitPair_ne_of_one {a₁ b₁ : ℝ} {h₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0}
    {a₂ b₂ : ℝ} {h₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0}
    (h : (unitPair a₁ b₁ h₁ : EuclideanSpace ℝ (Fin 2)) 1 ≠
      (unitPair a₂ b₂ h₂ : EuclideanSpace ℝ (Fin 2)) 1) :
    unitPair a₁ b₁ h₁ ≠ unitPair a₂ b₂ h₂ :=
  fun heq ↦ h (congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    (p : EuclideanSpace ℝ (Fin 2)) 1) heq)

private lemma inner_unitPair (a₁ b₁ : ℝ) (h₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (a₂ b₂ : ℝ) (h₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    ⟪(unitPair a₁ b₁ h₁ : EuclideanSpace ℝ (Fin 2)),
      (unitPair a₂ b₂ h₂ : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      (a₁ * a₂ + b₁ * b₂) / (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, unitPair_apply_zero, unitPair_apply_one]
  ring

private lemma prodDirCode_pair_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    prodDirCode 2 {-u, v} =
      {unitPair v v (ne_of_gt (by nlinarith)),
       unitPair (-u) v (ne_of_gt (by nlinarith)),
       unitPair (-u) (-u) (ne_of_gt (by nlinarith)),
       unitPair v (-u) (ne_of_gt (by nlinarith))} := by
  ext w
  rw [mem_prodDirCode]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hxA, _, hxw⟩
    have hx0 : x 0 = -u ∨ x 0 = v := by simpa using hxA 0
    have hx1 : x 1 = -u ∨ x 1 = v := by simpa using hxA 1
    have hx_eq : x = WithLp.toLp 2 ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · right; right; left
      exact Subtype.ext (by rw [← hxw, hx_eq, h0, h1]; rfl)
    · right; left
      exact Subtype.ext (by rw [← hxw, hx_eq, h0, h1]; rfl)
    · right; right; right
      exact Subtype.ext (by rw [← hxw, hx_eq, h0, h1]; rfl)
    · left
      exact Subtype.ext (by rw [← hxw, hx_eq, h0, h1]; rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨WithLp.toLp 2 ![v, v], fun i ↦ ?_, fun h ↦ ?_, rfl⟩
      · fin_cases i <;> simp
      · have h0 : (WithLp.toLp 2 ![v, v]) 0 = 0 := congrArg (· 0) h
        simp only [Matrix.cons_val_zero] at h0
        linarith
    · refine ⟨WithLp.toLp 2 ![-u, v], fun i ↦ ?_, fun h ↦ ?_, rfl⟩
      · fin_cases i <;> simp
      · have h1 : (WithLp.toLp 2 ![-u, v]) 1 = 0 := congrArg (· 1) h
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        linarith
    · refine ⟨WithLp.toLp 2 ![-u, -u], fun i ↦ ?_, fun h ↦ ?_, rfl⟩
      · fin_cases i <;> simp
      · have h0 : (WithLp.toLp 2 ![-u, -u]) 0 = 0 := congrArg (· 0) h
        simp only [Matrix.cons_val_zero] at h0
        linarith
    · refine ⟨WithLp.toLp 2 ![v, -u], fun i ↦ ?_, fun h ↦ ?_, rfl⟩
      · fin_cases i <;> simp
      · have h0 : (WithLp.toLp 2 ![v, -u]) 0 = 0 := congrArg (· 0) h
        simp only [Matrix.cons_val_zero] at h0
        linarith

/-- For `u, v > 0`, the binary product code `prodDirCode 2 {-u, v}` has cardinality `4`, with one
direction in each of the four open coordinate quadrants. -/
theorem binary_no_collision_card {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (prodDirCode 2 {-u, v}).card = 4 := by
  rw [prodDirCode_pair_eq hu hv]
  have h12 : unitPair v v (ne_of_gt (by nlinarith)) ≠
      unitPair (-u) v (ne_of_gt (by nlinarith)) :=
    unitPair_ne_of_zero (ne_of_gt (lt_trans (unitPair_zero_neg _ (by linarith))
      (unitPair_zero_pos _ hv)))
  have h13 : unitPair v v (ne_of_gt (by nlinarith)) ≠
      unitPair (-u) (-u) (ne_of_gt (by nlinarith)) :=
    unitPair_ne_of_zero (ne_of_gt (lt_trans (unitPair_zero_neg _ (by linarith))
      (unitPair_zero_pos _ hv)))
  have h14 : unitPair v v (ne_of_gt (by nlinarith)) ≠
      unitPair v (-u) (ne_of_gt (by nlinarith)) :=
    unitPair_ne_of_one (ne_of_gt (lt_trans (unitPair_one_neg _ (by linarith))
      (unitPair_one_pos _ hv)))
  have h23 : unitPair (-u) v (ne_of_gt (by nlinarith)) ≠
      unitPair (-u) (-u) (ne_of_gt (by nlinarith)) :=
    unitPair_ne_of_one (ne_of_gt (lt_trans (unitPair_one_neg _ (by linarith))
      (unitPair_one_pos _ hv)))
  have h24 : unitPair (-u) v (ne_of_gt (by nlinarith)) ≠
      unitPair v (-u) (ne_of_gt (by nlinarith)) :=
    unitPair_ne_of_zero (ne_of_lt (lt_trans (unitPair_zero_neg _ (by linarith))
      (unitPair_zero_pos _ hv)))
  have h34 : unitPair (-u) (-u) (ne_of_gt (by nlinarith)) ≠
      unitPair v (-u) (ne_of_gt (by nlinarith)) :=
    unitPair_ne_of_zero (ne_of_lt (lt_trans (unitPair_zero_neg _ (by linarith))
      (unitPair_zero_pos _ hv)))
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr h34
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h23, h24⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13, h14⟩

private lemma circlePoint_apply_zero (θ : ℝ) :
    (PaperLib.InnerProductGeometry.circlePoint θ : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos θ := by
  rw [PaperLib.InnerProductGeometry.coe_circlePoint]
  simp

private lemma circlePoint_apply_one (θ : ℝ) :
    (PaperLib.InnerProductGeometry.circlePoint θ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin θ := by
  rw [PaperLib.InnerProductGeometry.coe_circlePoint]
  simp

private lemma unitPair_eq_circlePoint_iff {a b : ℝ} {hab : a ^ 2 + b ^ 2 ≠ 0} {θ : ℝ} :
    unitPair a b hab = PaperLib.InnerProductGeometry.circlePoint θ ↔
      a / Real.sqrt (a ^ 2 + b ^ 2) = Real.cos θ ∧
      b / Real.sqrt (a ^ 2 + b ^ 2) = Real.sin θ := by
  rw [Subtype.ext_iff, PiLp.ext_iff, Fin.forall_fin_two,
    unitPair_apply_zero, unitPair_apply_one, circlePoint_apply_zero, circlePoint_apply_one]

private lemma div_sqrt_two_mul_sq_self {a : ℝ} (ha : 0 < a) :
    a / Real.sqrt (a ^ 2 + a ^ 2) = Real.sqrt 2 / 2 := by
  have hsq : Real.sqrt (a ^ 2 + a ^ 2) = Real.sqrt 2 * a := by
    rw [show a ^ 2 + a ^ 2 = 2 * a ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq ha.le]
  rw [hsq]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [ha.ne', h2]
  norm_num

private lemma unitPair_symm_eq_circlePoint {a : ℝ} (ha : 0 < a) :
    unitPair a a (ne_of_gt (by nlinarith)) =
      PaperLib.InnerProductGeometry.circlePoint (Real.pi / 4) ∧
    unitPair (-a) a (ne_of_gt (by nlinarith)) =
      PaperLib.InnerProductGeometry.circlePoint (Real.pi / 4 + 2 * Real.pi * 1 / 4) ∧
    unitPair (-a) (-a) (ne_of_gt (by nlinarith)) =
      PaperLib.InnerProductGeometry.circlePoint (Real.pi / 4 + 2 * Real.pi * 2 / 4) ∧
    unitPair a (-a) (ne_of_gt (by nlinarith)) =
      PaperLib.InnerProductGeometry.circlePoint (Real.pi / 4 + 2 * Real.pi * 3 / 4) := by
  have hpos := div_sqrt_two_mul_sq_self ha
  have hneg : (-a) / Real.sqrt (a ^ 2 + a ^ 2) = -(Real.sqrt 2 / 2) := by
    rw [neg_div, hpos]
  have hneg2 : (-a) / Real.sqrt ((-a) ^ 2 + a ^ 2) = -(Real.sqrt 2 / 2) := by
    rw [neg_sq]
    exact hneg
  have hpos2 : a / Real.sqrt ((-a) ^ 2 + a ^ 2) = Real.sqrt 2 / 2 := by
    rw [neg_sq]
    exact hpos
  have hneg3 : (-a) / Real.sqrt ((-a) ^ 2 + (-a) ^ 2) = -(Real.sqrt 2 / 2) := by
    rw [neg_sq]
    exact hneg
  have hpos4 : a / Real.sqrt (a ^ 2 + (-a) ^ 2) = Real.sqrt 2 / 2 := by
    rw [neg_sq]
    exact hpos
  have hneg4 : (-a) / Real.sqrt (a ^ 2 + (-a) ^ 2) = -(Real.sqrt 2 / 2) := by
    rw [neg_sq]
    exact hneg
  refine ⟨unitPair_eq_circlePoint_iff.mpr ?_, unitPair_eq_circlePoint_iff.mpr ?_,
    unitPair_eq_circlePoint_iff.mpr ?_, unitPair_eq_circlePoint_iff.mpr ?_⟩
  · exact ⟨by rw [Real.cos_pi_div_four, hpos], by rw [Real.sin_pi_div_four, hpos]⟩
  · have hang : Real.pi / 4 + 2 * Real.pi * 1 / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hang, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨hneg2, hpos2⟩
  · have hang : Real.pi / 4 + 2 * Real.pi * 2 / 4 = Real.pi / 4 + Real.pi := by ring
    rw [hang, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨hneg3, hneg3⟩
  · have hang : Real.pi / 4 + 2 * Real.pi * 3 / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [hang, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨hpos4, hneg4⟩

private lemma inner_equallySpaced_four_nonpos (θ₀ : ℝ) {j k : Fin 4} (hjk : j ≠ k) :
    ⟪(PaperLib.InnerProductGeometry.circlePoint (θ₀ + 2 * Real.pi * (j : ℝ) / 4) :
        EuclideanSpace ℝ (Fin 2)),
      (PaperLib.InnerProductGeometry.circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / 4) :
        EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0 := by
  rw [PaperLib.InnerProductGeometry.inner_circlePoint]
  have hdiff : (θ₀ + 2 * Real.pi * (j : ℝ) / 4) - (θ₀ + 2 * Real.pi * (k : ℝ) / 4) =
      2 * Real.pi * ((j : ℝ) - (k : ℝ)) / 4 := by
    ring
  rw [hdiff]
  fin_cases j <;> fin_cases k <;> dsimp only
  all_goals
    try exact absurd rfl hjk
  · have h : (2 * Real.pi * ((0 : ℕ) - (1 : ℕ)) / 4 : ℝ) = -(Real.pi / 2) := by norm_num; ring
    rw [h, Real.cos_neg, Real.cos_pi_div_two]
  · have h : (2 * Real.pi * ((0 : ℕ) - (2 : ℕ)) / 4 : ℝ) = -Real.pi := by norm_num; ring
    rw [h, Real.cos_neg, Real.cos_pi]
    norm_num
  · have h : (2 * Real.pi * ((0 : ℕ) - (3 : ℕ)) / 4 : ℝ) = -(Real.pi / 2 + Real.pi) := by
      norm_num; ring
    rw [h, Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · have h : (2 * Real.pi * ((1 : ℕ) - (0 : ℕ)) / 4 : ℝ) = Real.pi / 2 := by norm_num; ring
    rw [h, Real.cos_pi_div_two]
  · have h : (2 * Real.pi * ((1 : ℕ) - (2 : ℕ)) / 4 : ℝ) = -(Real.pi / 2) := by norm_num; ring
    rw [h, Real.cos_neg, Real.cos_pi_div_two]
  · have h : (2 * Real.pi * ((1 : ℕ) - (3 : ℕ)) / 4 : ℝ) = -Real.pi := by norm_num; ring
    rw [h, Real.cos_neg, Real.cos_pi]
    norm_num
  · have h : (2 * Real.pi * ((2 : ℕ) - (0 : ℕ)) / 4 : ℝ) = Real.pi := by norm_num; ring
    rw [h, Real.cos_pi]
    norm_num
  · have h : (2 * Real.pi * ((2 : ℕ) - (1 : ℕ)) / 4 : ℝ) = Real.pi / 2 := by norm_num; ring
    rw [h, Real.cos_pi_div_two]
  · have h : (2 * Real.pi * ((2 : ℕ) - (3 : ℕ)) / 4 : ℝ) = -(Real.pi / 2) := by norm_num; ring
    rw [h, Real.cos_neg, Real.cos_pi_div_two]
  · have h : (2 * Real.pi * ((3 : ℕ) - (0 : ℕ)) / 4 : ℝ) = Real.pi / 2 + Real.pi := by
      norm_num; ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · have h : (2 * Real.pi * ((3 : ℕ) - (1 : ℕ)) / 4 : ℝ) = Real.pi := by norm_num; ring
    rw [h, Real.cos_pi]
    norm_num
  · have h : (2 * Real.pi * ((3 : ℕ) - (2 : ℕ)) / 4 : ℝ) = Real.pi / 2 := by norm_num; ring
    rw [h, Real.cos_pi_div_two]

/-- For `u, v > 0`, the following are equivalent for the binary product alphabet `{-u, v}`:
1. `prodCovObj 2 {-u, v} = π / 4`;
2. `(prodDirCode 2 {-u, v}).card = 4` and `prodDirCode 2 {-u, v}` is equally spaced on `S^1`;
3. `u = v`. -/
theorem binary_no_collision_tfae {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    List.TFAE
      [prodCovObj 2 {-u, v} = Real.pi / 4,
       (prodDirCode 2 {-u, v}).card = 4 ∧
         InnerProductGeometry.IsEquallySpacedOnCircle (prodDirCode 2 {-u, v}),
       u = v] := by
  have hcard : (prodDirCode 2 {-u, v}).card = 4 := binary_no_collision_card hu hv
  tfae_have 1 ↔ 2 := by
    have hiff := PaperLib.InnerProductGeometry.sphericalCovRad_eq_pi_div_card_iff
      (prodDirCode 2 {-u, v}) (by rw [hcard]; norm_num)
    rw [hcard, Nat.cast_ofNat, ← prodDirSet_def, ← prodCovObj_def] at hiff
    rw [hiff]
    exact ⟨fun h ↦ ⟨hcard, h⟩, fun h ↦ h.2⟩
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨_, hEq⟩
      rw [PaperLib.InnerProductGeometry.isEquallySpacedOnCircle_def, hcard] at hEq
      obtain ⟨θ₀, hC_eq⟩ := hEq
      have hnonpos : ∀ x ∈ prodDirCode 2 {-u, v}, ∀ y ∈ prodDirCode 2 {-u, v}, x ≠ y →
          ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0 := by
        intro x hx y hy hxy
        rw [hC_eq, Finset.mem_image] at hx hy
        obtain ⟨j, _, rfl⟩ := hx
        obtain ⟨k, _, rfl⟩ := hy
        have hjk : j ≠ k := fun h ↦ hxy (by rw [h])
        exact inner_equallySpaced_four_nonpos θ₀ hjk
      let p₁ := unitPair v v (ne_of_gt (by nlinarith))
      let p₂ := unitPair (-u) v (ne_of_gt (by nlinarith))
      let p₃ := unitPair (-u) (-u) (ne_of_gt (by nlinarith))
      have hp₁ : p₁ ∈ prodDirCode 2 {-u, v} := by
        rw [prodDirCode_pair_eq hu hv]
        simp [p₁]
      have hp₂ : p₂ ∈ prodDirCode 2 {-u, v} := by
        rw [prodDirCode_pair_eq hu hv]
        simp [p₂]
      have hp₃ : p₃ ∈ prodDirCode 2 {-u, v} := by
        rw [prodDirCode_pair_eq hu hv]
        simp [p₃]
      have hp₁₂ : p₁ ≠ p₂ :=
        unitPair_ne_of_zero (ne_of_gt (lt_trans (unitPair_zero_neg _ (by linarith))
          (unitPair_zero_pos _ hv)))
      have hp₂₃ : p₂ ≠ p₃ :=
        unitPair_ne_of_one (ne_of_gt (lt_trans (unitPair_one_neg _ (by linarith))
          (unitPair_one_pos _ hv)))
      have hin12 : ⟪(p₁ : EuclideanSpace ℝ (Fin 2)), (p₂ : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0 :=
        hnonpos p₁ hp₁ p₂ hp₂ hp₁₂
      have hin23 : ⟪(p₂ : EuclideanSpace ℝ (Fin 2)), (p₃ : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0 :=
        hnonpos p₂ hp₂ p₃ hp₃ hp₂₃
      rw [inner_unitPair] at hin12 hin23
      have hden12 : 0 < Real.sqrt (v ^ 2 + v ^ 2) * Real.sqrt ((-u) ^ 2 + v ^ 2) :=
        mul_pos (sqrt_sum_sq_pos (ne_of_gt (by nlinarith)))
          (sqrt_sum_sq_pos (ne_of_gt (by nlinarith)))
      have hden23 : 0 < Real.sqrt ((-u) ^ 2 + v ^ 2) * Real.sqrt ((-u) ^ 2 + (-u) ^ 2) :=
        mul_pos (sqrt_sum_sq_pos (ne_of_gt (by nlinarith)))
          (sqrt_sum_sq_pos (ne_of_gt (by nlinarith)))
      have hnum12 : v * (-u) + v * v ≤ 0 := by
        by_contra! hpos
        exact absurd (div_pos hpos hden12) (not_lt.mpr hin12)
      have hnum23 : (-u) * (-u) + v * (-u) ≤ 0 := by
        by_contra! hpos
        exact absurd (div_pos hpos hden23) (not_lt.mpr hin23)
      have hvu : v ≤ u := by nlinarith
      have huv : u ≤ v := by nlinarith
      linarith
    · rintro rfl
      refine ⟨hcard, ?_⟩
      rw [PaperLib.InnerProductGeometry.isEquallySpacedOnCircle_def, hcard]
      refine ⟨Real.pi / 4, ?_⟩
      rw [prodDirCode_pair_eq hu hu]
      obtain ⟨h0, h1, h2, h3⟩ := unitPair_symm_eq_circlePoint hu
      rw [h0, h1, h2, h3]
      have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton]
      have hk0 : (0 : Fin 4).val = (0 : ℕ) := rfl
      have hk1 : (1 : Fin 4).val = (1 : ℕ) := rfl
      have hk2 : (2 : Fin 4).val = (2 : ℕ) := rfl
      have hk3 : (3 : Fin 4).val = (3 : ℕ) := rfl
      simp only [hk0, hk1, hk2, hk3, CharP.cast_eq_zero, mul_zero, zero_div, add_zero,
        Nat.cast_one, Nat.cast_ofNat]
  tfae_finish

/-- For `u > 0`, the antipodal binary alphabet `{-u, u}` achieves covering radius `π / 4`. -/
theorem binary_no_collision_eq_of_eq {u : ℝ} (hu : 0 < u) :
    prodCovObj 2 {-u, u} = Real.pi / 4 :=
  ((binary_no_collision_tfae hu hu).out 3 1).mp rfl

/-- For `u, v > 0` with `u ≠ v`, the asymmetric binary alphabet `{-u, v}` has covering radius
strictly greater than `π / 4`. -/
theorem binary_no_collision_gt_of_ne {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    Real.pi / 4 < prodCovObj 2 {-u, v} := by
  have hcard : (prodDirCode 2 {-u, v}).card = 4 := binary_no_collision_card hu hv
  have hlt := (PaperLib.InnerProductGeometry.pi_div_card_lt_sphericalCovRad_iff
    (prodDirCode 2 {-u, v}) (by rw [hcard]; norm_num)).mpr
  rw [hcard, Nat.cast_ofNat, ← prodDirSet_def, ← prodCovObj_def] at hlt
  have h23 : ((prodDirCode 2 {-u, v}).card = 4 ∧
      PaperLib.InnerProductGeometry.IsEquallySpacedOnCircle (prodDirCode 2 {-u, v})) ↔ u = v :=
    (binary_no_collision_tfae hu hv).out 2 3
  exact hlt fun hEq ↦ huv (h23.mp ⟨hcard, hEq⟩)

end BinaryNoCollision

/-! ### 5. Complete Dimension-Two Classification and Corollaries -/

section ClassificationAndCorollaries

/-- Complete dimension-`2` classification: for every finite real alphabet `A` with `2 ≤ A.card`,
either `A = {-a, a}` for some `a > 0` (in which case `prodCovObj 2 A = π / 4 =
optSphericalCovRad 2 (A.card ^ 2) = optSphericalCovRad 2 4`), or `A ≠ {-a, a}` for every `a > 0`
and `optSphericalCovRad 2 (A.card ^ 2) < prodCovObj 2 A`. -/
theorem dim2_classification {A : Finset ℝ} (hA : 2 ≤ A.card) :
    (∃ a : ℝ, 0 < a ∧ A = {-a, a} ∧ prodCovObj 2 A = Real.pi / 4 ∧
      InnerProductGeometry.optSphericalCovRad 2 (A.card ^ 2) = Real.pi / 4 ∧
      InnerProductGeometry.optSphericalCovRad 2 4 = Real.pi / 4) ∨
    ((∀ a : ℝ, 0 < a → A ≠ {-a, a}) ∧
      InnerProductGeometry.optSphericalCovRad 2 (A.card ^ 2) < prodCovObj 2 A) := by
  by_cases hsym : ∃ a : ℝ, 0 < a ∧ A = {-a, a}
  · obtain ⟨a, ha, rfl⟩ := hsym
    have hcard : ({-a, a} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
    refine Or.inl ⟨a, ha, rfl, binary_no_collision_eq_of_eq ha, ?_,
      PaperLib.InnerProductGeometry.optSphericalCovRad_two_four_eq⟩
    rw [hcard]
    exact PaperLib.InnerProductGeometry.optSphericalCovRad_two_four_eq
  · push Not at hsym
    refine Or.inr ⟨hsym, ?_⟩
    by_cases hcol : (0 : ℝ) ∈ A ∨ (∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ 0 < b ∧ a ≠ b) ∨
        (∃ a ∈ A, ∃ b ∈ A, a < 0 ∧ b < 0 ∧ a ≠ b)
    · exact (dim2_collision hA hcol).2.2
    · push Not at hcol
      obtain ⟨u, v, hu, hv, rfl, hcard⟩ :=
        no_collision_case hA hcol.1 hcol.2.1 hcol.2.2
      have huv : u ≠ v := fun h ↦ hsym u hu (by rw [h])
      have hgt : Real.pi / 4 < prodCovObj 2 {-u, v} :=
        binary_no_collision_gt_of_ne hu hv huv
      have hopt : InnerProductGeometry.optSphericalCovRad 2 (({-u, v} : Finset ℝ).card ^ 2) =
          Real.pi / 4 := by
        rw [hcard]
        exact PaperLib.InnerProductGeometry.optSphericalCovRad_two_four_eq
      linarith

/-- Characterization of equality in the dimension-`2` spherical comparison: for `2 ≤ A.card`,
`prodCovObj 2 A = optSphericalCovRad 2 (A.card ^ 2)` if and only if `A = {-a, a}` for some
`a > 0`. -/
theorem dim2_classification_iff {A : Finset ℝ} (hA : 2 ≤ A.card) :
    prodCovObj 2 A = InnerProductGeometry.optSphericalCovRad 2 (A.card ^ 2) ↔
      ∃ a : ℝ, 0 < a ∧ A = {-a, a} := by
  constructor
  · intro heq
    rcases dim2_classification hA with ⟨a, ha, hA_eq, _⟩ | ⟨_, hlt⟩
    · exact ⟨a, ha, hA_eq⟩
    · linarith
  · rintro ⟨a, ha, rfl⟩
    rcases dim2_classification hA with ⟨b, _, _, hobj, hopt, _⟩ | ⟨hne, _⟩
    · linarith
    · exact False.elim (hne a ha rfl)

/-- Exact-bit consequence in dimension `2` for `b ≥ 2`: every alphabet `A` of cardinality `2 ^ b`
satisfies `optSphericalCovRad 2 (2 ^ (2 * b)) < prodCovObj 2 A`. -/
theorem dim2_exact_bits_ge_two {b : ℕ} (hb : 2 ≤ b) {A : Finset ℝ} (hA : A.card = 2 ^ b) :
    InnerProductGeometry.optSphericalCovRad 2 (2 ^ (2 * b)) < prodCovObj 2 A := by
  have h4 : 4 ≤ 2 ^ b := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos hb)
  have hA2 : 2 ≤ A.card := by omega
  have hpow : A.card ^ 2 = 2 ^ (2 * b) := by
    rw [hA, ← pow_mul, mul_comm]
  rw [← hpow]
  rcases dim2_classification hA2 with ⟨a, ha, rfl, _⟩ | ⟨_, hlt⟩
  · have hcard2 : ({-a, a} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
    omega
  · exact hlt

/-- Exact-bit consequence in dimension `2` for `b = 1`: for an alphabet `A` of cardinality `2 ^ 1`,
`prodCovObj 2 A = optSphericalCovRad 2 (2 ^ (2 * 1))` if and only if `A = {-a, a}` for some
`a > 0`. -/
theorem dim2_exact_bits_one {A : Finset ℝ} (hA : A.card = 2 ^ 1) :
    prodCovObj 2 A = InnerProductGeometry.optSphericalCovRad 2 (2 ^ (2 * 1)) ↔
      ∃ a : ℝ, 0 < a ∧ A = {-a, a} := by
  have hA2 : 2 ≤ A.card := by omega
  have hpow : A.card ^ 2 = 2 ^ (2 * 1) := by
    rw [hA]
    norm_num
  rw [← hpow]
  exact dim2_classification_iff hA2

/-- Uniform dimension-`2` strict separation for `q ≥ 3`: every `q`-element scalar alphabet `A`
satisfies `optSphericalCovRad 2 (q ^ 2) < prodCovObj 2 A`, and moreover
`optSphericalCovRad 2 (q ^ 2) < bestProdCovObj 2 q`. -/
theorem dim2_qge3 {q : ℕ} (hq : 3 ≤ q) :
    (∀ A : Finset ℝ, IsScalarAlphabet q A →
      InnerProductGeometry.optSphericalCovRad 2 (q ^ 2) < prodCovObj 2 A) ∧
      InnerProductGeometry.optSphericalCovRad 2 (q ^ 2) < bestProdCovObj 2 q := by
  have hq2_ge9 : 9 ≤ q ^ 2 := by
    have : 3 * 3 ≤ q * q := Nat.mul_le_mul hq hq
    simpa [sq] using this
  have hq2_ge1 : 1 ≤ q ^ 2 := by omega
  have hunif : ∀ A : Finset ℝ, IsScalarAlphabet q A →
      Real.pi / ((q : ℝ) ^ 2 - 1) ≤ prodCovObj 2 A := by
    intro A hA
    rw [isScalarAlphabet_iff] at hA
    have hA2 : 2 ≤ A.card := by omega
    have hcol : (0 : ℝ) ∈ A ∨ (∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ 0 < b ∧ a ≠ b) ∨
        (∃ a ∈ A, ∃ b ∈ A, a < 0 ∧ b < 0 ∧ a ≠ b) := by
      by_contra! hno
      obtain ⟨_, _, _, _, _, hcard2⟩ := no_collision_case hA2 hno.1 hno.2.1 hno.2.2
      omega
    have hmid := (dim2_collision hA2 hcol).2.1
    rwa [hA] at hmid
  have hsub_pos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by
    have hreal : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hq2_ge9
    linarith
  have hopt : InnerProductGeometry.optSphericalCovRad 2 (q ^ 2) = Real.pi / (q : ℝ) ^ 2 := by
    rw [PaperLib.InnerProductGeometry.optSphericalCovRad_two_eq hq2_ge1, Nat.cast_pow]
  have hstrict_gap : InnerProductGeometry.optSphericalCovRad 2 (q ^ 2) <
      Real.pi / ((q : ℝ) ^ 2 - 1) := by
    rw [hopt]
    exact div_lt_div_of_pos_left Real.pi_pos hsub_pos (by linarith)
  refine ⟨fun A hA ↦ lt_of_lt_of_le hstrict_gap (hunif A hA), ?_⟩
  exact lt_of_lt_of_le hstrict_gap (le_bestProdCovObj (by omega : 1 ≤ q) hunif)

/-- For `q = 2`, a `2`-element scalar alphabet `A` achieves `optSphericalCovRad 2 4` if and only if
`A = {-a, a}` for some `a > 0`. -/
theorem dim2_q_eq_two_eq_iff {A : Finset ℝ} (hA : IsScalarAlphabet 2 A) :
    prodCovObj 2 A = InnerProductGeometry.optSphericalCovRad 2 4 ↔
      ∃ a : ℝ, 0 < a ∧ A = {-a, a} := by
  rw [isScalarAlphabet_iff] at hA
  have hA2 : 2 ≤ A.card := by omega
  have hpow : A.card ^ 2 = 4 := by
    rw [hA]
    norm_num
  rw [← hpow]
  exact dim2_classification_iff hA2

/-- Concrete dimension-`2` suboptimality witness: the `15`-element `E2M1` floating-point alphabet
satisfies `optSphericalCovRad 2 (e2m1Alphabet.card ^ 2) < prodCovObj 2 e2m1Alphabet`. -/
theorem e2m1_dim2_suboptimal :
    InnerProductGeometry.optSphericalCovRad 2 (e2m1Alphabet.card ^ 2) <
      prodCovObj 2 e2m1Alphabet := by
  have hA : IsScalarAlphabet 15 e2m1Alphabet := by
    rw [isScalarAlphabet_iff, e2m1Alphabet_card]
  have hlt := (dim2_qge3 (q := 15) (by omega)).1 e2m1Alphabet hA
  rwa [e2m1Alphabet_card]

end ClassificationAndCorollaries

end Papers.arxiv_2605_07662
