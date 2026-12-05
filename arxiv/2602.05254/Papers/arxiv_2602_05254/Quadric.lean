module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassie Grace and José Felipe Voloch,
   "Algebraic capsets", arXiv:2602.05254 (2026-03-09), https://arxiv.org/abs/2602.05254.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2602_05254.Defs

/-!
# Elliptic Paraboloid Complete Capsets in Three-Space

This module formalizes the elliptic-paraboloid complete capset construction in three-dimensional
affine space over finite fields of characteristic `3`.

1. **Paraboloids and cardinality (`Set.ellipticParaboloid`)**: For `c : K` in a ring `K`,
   `Set.ellipticParaboloid c` is the graph `{(x, y, x ^ 2 - c * y ^ 2) | x, y ∈ K}` in
   `K × K × K`. When `K` is finite, `(Set.ellipticParaboloid c).ncard = Nat.card K ^ 2`, which
   evaluates to `3 ^ (2 * m)` for `GaloisField 3 m` (`m ≠ 0`).
2. **Affine-cap and capset properties (`Set.isAffineCap_ellipticParaboloid`,
   `Set.isCapset_ellipticParaboloid`)**: Over any field `K`, if `¬ IsSquare c`, then no affine line
   meets `Set.ellipticParaboloid c` in three distinct points; over a `ZMod 3`-algebra field `K`,
   scalar restriction yields `(Set.ellipticParaboloid c).IsCapset`.
3. **Completeness over finite fields of characteristic `3`
   (`Set.isCompleteCapset_ellipticParaboloid`, `GaloisField.isCompleteCapset_ellipticParaboloid`)**:
   Over any finite field `K` of characteristic `3` with `¬ IsSquare c`, for every `p : K × K × K`
   the translated quadric `{q | -p - q ∈ Set.ellipticParaboloid c}` meets
   `Set.ellipticParaboloid c` by reducing in characteristic `3` to a sum of two quadratic
   polynomials and applying `FiniteField.exists_root_sum_quadratic`. Hence
   `Set.ellipticParaboloid c` is both a complete capset over `ZMod 3` and a complete affine cap
   over `K`, contrasting with planar parabolas for `m ≥ 2`.
4. **Hypothesis sharpness, exact characterizations, and non-vacuity**: When `ringChar K ≠ 2` and
   `IsSquare c`, `Set.ellipticParaboloid c` contains an entire `K`-line in the plane `z = 0` and
   fails to be an affine cap (or a capset in characteristic `3`), whereas over `ZMod 2` the
   characteristic condition `ringChar K ≠ 2` cannot be omitted. Combining both directions yields
   necessary and sufficient `@[simp, grind =]` characterizations `¬ IsSquare c` and explicit
   complete-capset witnesses in `GaloisField 3 m` and `Fin (3 * m) → ZMod 3`.

## Main declarations

* `Set.ellipticParaboloid`, `Set.ellipticParaboloid_def`, `Set.mem_ellipticParaboloid`,
  `Set.ellipticParaboloid_nonempty`, `Set.ncard_ellipticParaboloid`,
  `GaloisField.ncard_ellipticParaboloid`,
  `GaloisField.card_prodThreeToFinset_ellipticParaboloid`: definition, membership, and size.
* `Set.IsAffineCap.isCompleteAffineCap_of_restrictScalars`,
  `Set.IsAffineCap.isCompleteAffineCap_of_isCompleteCapset`,
  `Set.isAffineCap_ellipticParaboloid`, `Set.isCapset_ellipticParaboloid`: affine-cap, capset, and
  scalar-extension completeness properties.
* `Set.exists_mem_ellipticParaboloid_neg_sub_mem`, `Set.isCompleteCapset_ellipticParaboloid`,
  `Set.isCompleteAffineCap_ellipticParaboloid`,
  `GaloisField.isCompleteCapset_ellipticParaboloid`,
  `GaloisField.isCompleteAffineCap_ellipticParaboloid`,
  `GaloisField.isCompleteCapSet_prodThreeToFinset_ellipticParaboloid`: completeness of elliptic
  paraboloids as capsets and affine caps.
* `Set.not_isAffineCap_ellipticParaboloid_of_isSquare`, `Set.isAffineCap_ellipticParaboloid_iff`,
  `Set.isAffineCap_ellipticParaboloid_zmod_two`,
  `Set.not_isCapset_ellipticParaboloid_of_isSquare`, `Set.isCapset_ellipticParaboloid_iff`,
  `Set.isCompleteCapset_ellipticParaboloid_iff`,
  `Set.isCompleteAffineCap_ellipticParaboloid_iff`,
  `GaloisField.isCapset_ellipticParaboloid_iff`,
  `GaloisField.isCompleteCapset_ellipticParaboloid_iff`,
  `GaloisField.isCapSet_prodThreeToFinset_ellipticParaboloid_iff`,
  `GaloisField.isCompleteCapSet_prodThreeToFinset_ellipticParaboloid_iff`,
  `GaloisField.exists_ellipticParaboloid_isCompleteCapset`,
  `GaloisField.exists_prodThreeToFinset_ellipticParaboloid_isCompleteCapSet`: sharpness, exact
  `¬ IsSquare c` equivalences, and intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to the three-space paraboloid construction at the end of Section 2 of Grace and Voloch,
*Algebraic capsets*, `arXiv:2602.05254` (`merged.tex`,
lines 713–743):

*  (lines 722–742): `Set.isCompleteCapset_ellipticParaboloid`,
  `Set.isCompleteAffineCap_ellipticParaboloid`,
  `GaloisField.isCompleteCapset_ellipticParaboloid`,
  `GaloisField.isCompleteCapSet_prodThreeToFinset_ellipticParaboloid`, and the `Q ∩ Q'`
  intersection step `Set.exists_mem_ellipticParaboloid_neg_sub_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_05254

/-! ### 1. Paraboloid Definition, Membership, and Cardinality -/

namespace Set
open _root_.Set

section Ring

variable {K : Type*} [Ring K]

/-- For an element `c` of a ring `K`, `Set.ellipticParaboloid c` is the affine paraboloid
`{(x, y, x ^ 2 - c * y ^ 2) | x, y ∈ K}` in `K × K × K` (an elliptic paraboloid when `K` is a
field and `c` is not a square in `K`). -/
def ellipticParaboloid (c : K) : Set (K × K × K) :=
  {(x, y, x ^ 2 - c * y ^ 2) | (x : K) (y : K)}

theorem ellipticParaboloid_def (c : K) :
    ellipticParaboloid c = {(x, y, x ^ 2 - c * y ^ 2) | (x : K) (y : K)} :=
  rfl

@[simp, grind =]
theorem mem_ellipticParaboloid {c : K} {p : K × K × K} :
    p ∈ ellipticParaboloid c ↔ p.2.2 = p.1 ^ 2 - c * p.2.1 ^ 2 := by
  constructor
  · rintro ⟨x, y, rfl⟩
    rfl
  · rcases p with ⟨x, y, z⟩
    intro hz
    exact ⟨x, y, Prod.ext rfl (Prod.ext rfl hz.symm)⟩

/-- Every paraboloid `Set.ellipticParaboloid c` contains the origin and is therefore nonempty. -/
theorem ellipticParaboloid_nonempty (c : K) : (ellipticParaboloid c).Nonempty :=
  ⟨0, by simp⟩

/-- Over any finite ring `K`, `Set.ellipticParaboloid c` has cardinality `Nat.card K ^ 2`. -/
@[simp]
theorem ncard_ellipticParaboloid [Finite K] (c : K) :
    (ellipticParaboloid c).ncard = Nat.card K ^ 2 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let f : K × K → K × K × K := fun q ↦ (q.1, q.2, q.1 ^ 2 - c * q.2 ^ 2)
  have hinj : Function.Injective f := fun _ _ h ↦
    Prod.ext (congrArg (fun p : K × K × K ↦ p.1) h)
      (congrArg (fun p : K × K × K ↦ p.2.1) h)
  have hcoe : ((Finset.univ.image f : Finset (K × K × K)) : Set (K × K × K)) =
      ellipticParaboloid c := by
    ext ⟨x, y, z⟩
    simp [f, eq_comm]
  rw [← hcoe, ncard_coe_finset, Finset.card_image_of_injective Finset.univ hinj,
    Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card, sq]

end Ring

end Set

namespace GaloisField
open _root_.GaloisField

/-- For `m ≠ 0` and any `c : GaloisField 3 m`, `Set.ellipticParaboloid c` has cardinality
`3 ^ (2 * m)`. -/
theorem ncard_ellipticParaboloid {m : ℕ} (hm : m ≠ 0) (c : GaloisField 3 m) :
    (Set.ellipticParaboloid c).ncard = 3 ^ (2 * m) := by
  rw [Set.ncard_ellipticParaboloid, GaloisField.card 3 m hm, ← pow_mul, mul_comm m 2]

/-- For `m ≠ 0` and any `c : GaloisField 3 m`, the coordinate transport of
`Set.ellipticParaboloid c` to `Fin (3 * m) → ZMod 3` has cardinality `3 ^ (2 * m)`. -/
theorem card_prodThreeToFinset_ellipticParaboloid {m : ℕ} (hm : m ≠ 0) (c : GaloisField 3 m) :
    (prodThreeToFinset hm (Set.ellipticParaboloid c)).card = 3 ^ (2 * m) :=
  (card_prodThreeToFinset hm _).trans (ncard_ellipticParaboloid hm c)

end GaloisField

/-! ### 2. Affine Cap, Capset, and Scalar-Extension Completeness -/

namespace Set
open _root_.Set

/-- If `C` is an affine cap over an extension field `K` of `F` and is already complete as an
affine cap over the base field `F`, then `C` is a complete affine cap over `K`. -/
theorem IsAffineCap.isCompleteAffineCap_of_restrictScalars (F : Type*) {K V : Type*}
    [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V] [Module K V]
    [IsScalarTower F K V] {C : Set V} (hK : IsAffineCap K C) (hF : IsCompleteAffineCap F C) :
    IsCompleteAffineCap K C :=
  ⟨hK, fun C' hC' hsub ↦ hF.2 C' (hC'.restrictScalars F) hsub⟩

/-- Every `K`-affine cap over a field extension `K` of `ZMod 3` that is a complete capset over
`ZMod 3` is also a complete affine cap over `K`. -/
theorem IsAffineCap.isCompleteAffineCap_of_isCompleteCapset {K V : Type*}
    [Field K] [Algebra (ZMod 3) K] [AddCommGroup V] [Module (ZMod 3) V] [Module K V]
    [IsScalarTower (ZMod 3) K V] {C : Set V} (hK : Set.IsAffineCap K C)
    (hC : Set.IsCompleteCapset C) : Set.IsCompleteAffineCap K C :=
  hK.isCompleteAffineCap_of_restrictScalars (ZMod 3) hC

/-- Over any field `K` and any non-square `c : K`, the elliptic paraboloid
`{(x, y, x ^ 2 - c * y ^ 2) | x, y ∈ K}` is an affine cap over `K`. -/
theorem isAffineCap_ellipticParaboloid {K : Type*} [Field K] {c : K} (hc : ¬ IsSquare c) :
    Set.IsAffineCap K (ellipticParaboloid c) := by
  rintro _ ⟨x₁, y₁, rfl⟩ _ ⟨x₂, y₂, rfl⟩ _ ⟨x₃, y₃, rfl⟩ h12 h23 h13 hcol
  have hmem :
      (x₃, y₃, x₃ ^ 2 - c * y₃ ^ 2) ∈
        line[K, (x₁, y₁, x₁ ^ 2 - c * y₁ ^ 2), (x₂, y₂, x₂ ^ 2 - c * y₂ ^ 2)] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h12
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  rcases hmem with ⟨r, hr⟩
  rw [AffineMap.lineMap_apply_module'] at hr
  have hr1 : r * (x₂ - x₁) + x₁ = x₃ := congrArg Prod.fst hr
  have hr2 : r * (y₂ - y₁) + y₁ = y₃ := congrArg (Prod.fst ∘ Prod.snd) hr
  have hr3 :
      r * ((x₂ ^ 2 - c * y₂ ^ 2) - (x₁ ^ 2 - c * y₁ ^ 2)) + (x₁ ^ 2 - c * y₁ ^ 2) =
        x₃ ^ 2 - c * y₃ ^ 2 :=
    congrArg (Prod.snd ∘ Prod.snd) hr
  rw [← hr1, ← hr2] at hr3
  have hfac : r * (r - 1) * ((x₂ - x₁) ^ 2 - c * (y₂ - y₁) ^ 2) = 0 := by
    calc r * (r - 1) * ((x₂ - x₁) ^ 2 - c * (y₂ - y₁) ^ 2)
        = ((r * (x₂ - x₁) + x₁) ^ 2 - c * (r * (y₂ - y₁) + y₁) ^ 2) -
            (r * ((x₂ ^ 2 - c * y₂ ^ 2) - (x₁ ^ 2 - c * y₁ ^ 2)) +
              (x₁ ^ 2 - c * y₁ ^ 2)) := by ring
      _ = 0 := sub_eq_zero.mpr hr3.symm
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add] at hr1 hr2
    subst hr1 hr2
    exact h13 rfl
  have hr1_ne : r - 1 ≠ 0 := by
    intro hsub
    have hr_eq : r = 1 := sub_eq_zero.mp hsub
    subst hr_eq
    have hx : x₂ = x₃ := (by ring : x₂ = 1 * (x₂ - x₁) + x₁).trans hr1
    have hy : y₂ = y₃ := (by ring : y₂ = 1 * (y₂ - y₁) + y₁).trans hr2
    subst hx hy
    exact h23 rfl
  have hquad : (x₂ - x₁) ^ 2 - c * (y₂ - y₁) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hr0 hr1_ne)
  by_cases hdy : y₂ - y₁ = 0
  · rw [hdy, zero_pow two_ne_zero, mul_zero, sub_zero] at hquad
    have hx : x₁ = x₂ := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hquad)).symm
    have hy : y₁ = y₂ := (sub_eq_zero.mp hdy).symm
    subst hx hy
    exact h12 rfl
  · refine hc ⟨(x₂ - x₁) / (y₂ - y₁), ?_⟩
    have hc_eq : c * (y₂ - y₁) ^ 2 = (x₂ - x₁) ^ 2 := (sub_eq_zero.mp hquad).symm
    field_simp [hdy]
    rw [hc_eq, sq]

/-- Over any field extension `K` of `ZMod 3` and any non-square `c : K`, the elliptic paraboloid
`Set.ellipticParaboloid c` is a capset over `ZMod 3`. -/
theorem isCapset_ellipticParaboloid {K : Type*} [Field K] [Algebra (ZMod 3) K] {c : K}
    (hc : ¬ IsSquare c) : Set.IsCapset (ellipticParaboloid c) :=
  (isAffineCap_ellipticParaboloid hc).isCapset

/-! ### 3. Completeness of Elliptic Paraboloids over Characteristic-`3` Finite Fields -/

private lemma three_eq_zero_and_ringChar_ne_two (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    (3 : K) = 0 ∧ ringChar K ≠ 2 := by
  have h3 : (3 : K) = 0 := by
    calc (3 : K)
        = algebraMap (ZMod 3) K (3 : ZMod 3) := (map_natCast (algebraMap (ZMod 3) K) 3).symm
      _ = algebraMap (ZMod 3) K 0 := rfl
      _ = 0 := map_zero _
  refine ⟨h3, fun hr ↦ ?_⟩
  have h2 : (2 : K) = 0 := by
    simpa [hr] using CharP.cast_eq_zero K (ringChar K)
  have h1 : (1 : K) = 0 := by
    calc (1 : K) = (3 : K) - 2 := by ring
      _ = 0 := by rw [h3, h2, sub_zero]
  exact one_ne_zero h1

/-- Over any finite field `K` of characteristic `3`, for every non-square `c : K` and every point
`p : K × K × K`, the elliptic paraboloid `Q = Set.ellipticParaboloid c` intersects its reflected
translate `Q' = {q | -p - q ∈ Q}`. -/
theorem exists_mem_ellipticParaboloid_neg_sub_mem {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 3) K] {c : K} (hc : ¬ IsSquare c) (p : K × K × K) :
    ∃ q ∈ ellipticParaboloid c, -p - q ∈ ellipticParaboloid c := by
  have : Fintype K := Fintype.ofFinite K
  rcases p with ⟨a, b, d⟩
  rcases three_eq_zero_and_ringChar_ne_two K with ⟨hchar3, hchar_ne_two⟩
  have hc0 : c ≠ 0 := fun h0 ↦ hc (h0 ▸ IsSquare.zero)
  let f : Polynomial K := Polynomial.X ^ 2
  let g : Polynomial K :=
    Polynomial.C (-c) * Polynomial.X ^ 2 + Polynomial.C (a ^ 2 - c * b ^ 2 - d)
  have hf2 : f.degree = 2 := Polynomial.degree_X_pow 2
  have hg2 : g.degree = 2 := by
    have hlead : (Polynomial.C (-c) * Polynomial.X ^ 2).degree = 2 :=
      Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.mpr hc0)
    have hconst :
        (Polynomial.C (a ^ 2 - c * b ^ 2 - d)).degree <
          (Polynomial.C (-c) * Polynomial.X ^ 2).degree := by
      rw [hlead]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    exact (Polynomial.degree_add_eq_left_of_degree_lt hconst).trans hlead
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar_ne_two
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic hf2 hg2 hodd
  simp only [f, g, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at huv
  let x : K := u + a
  let y : K := v + b
  refine ⟨(x, y, x ^ 2 - c * y ^ 2), by simp, ?_⟩
  simp only [Prod.neg_mk, Prod.mk_sub_mk, mem_ellipticParaboloid, x, y]
  refine sub_eq_zero.mp ?_
  calc (-d - ((u + a) ^ 2 - c * (v + b) ^ 2)) -
        ((-a - (u + a)) ^ 2 - c * (-b - (v + b)) ^ 2)
      = (u ^ 2 + (-c * v ^ 2 + (a ^ 2 - c * b ^ 2 - d))) +
          (3 : K) * (-u ^ 2 - 2 * a * u - 2 * a ^ 2 +
            c * v ^ 2 + 2 * c * b * v + 2 * c * b ^ 2) := by ring
    _ = 0 := by rw [huv, hchar3, zero_mul, add_zero]

/-- Over any finite field `K` of characteristic `3` and any non-square `c : K`, the elliptic
paraboloid `{(x, y, x ^ 2 - c * y ^ 2) | x, y ∈ K}` is a complete capset over `ZMod 3`. -/
theorem isCompleteCapset_ellipticParaboloid {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 3) K] {c : K} (hc : ¬ IsSquare c) :
    Set.IsCompleteCapset (ellipticParaboloid c) := by
  rw [isCompleteCapset_iff_exists_add_eq_zero]
  refine ⟨isCapset_ellipticParaboloid hc, fun p _ ↦ ?_⟩
  rcases exists_mem_ellipticParaboloid_neg_sub_mem hc p with ⟨q, hq, hq'⟩
  exact ⟨q, hq, -p - q, hq', by abel⟩

/-- Over any finite field `K` of characteristic `3` and any non-square `c : K`, the elliptic
paraboloid `{(x, y, x ^ 2 - c * y ^ 2) | x, y ∈ K}` is a complete affine cap over `K`. -/
theorem isCompleteAffineCap_ellipticParaboloid {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 3) K] {c : K} (hc : ¬ IsSquare c) :
    Set.IsCompleteAffineCap K (ellipticParaboloid c) :=
  (isAffineCap_ellipticParaboloid hc).isCompleteAffineCap_of_isCompleteCapset
    (isCompleteCapset_ellipticParaboloid hc)

end Set

namespace GaloisField
open _root_.GaloisField

/-- For any non-square `c` in `GaloisField 3 m`, the elliptic paraboloid
`{(x, y, x ^ 2 - c * y ^ 2) | x, y : GaloisField 3 m}` is a complete capset. -/
theorem isCompleteCapset_ellipticParaboloid {m : ℕ} {c : GaloisField 3 m} (hc : ¬ IsSquare c) :
    Set.IsCompleteCapset (Set.ellipticParaboloid c) :=
  Set.isCompleteCapset_ellipticParaboloid hc

/-- For any non-square `c` in `GaloisField 3 m`, the elliptic paraboloid
`{(x, y, x ^ 2 - c * y ^ 2) | x, y : GaloisField 3 m}` is a complete affine cap over
`GaloisField 3 m`. -/
theorem isCompleteAffineCap_ellipticParaboloid {m : ℕ} {c : GaloisField 3 m}
    (hc : ¬ IsSquare c) :
    Set.IsCompleteAffineCap (GaloisField 3 m) (Set.ellipticParaboloid c) :=
  Set.isCompleteAffineCap_ellipticParaboloid hc

/-- Transporting `Set.ellipticParaboloid c` (`¬ IsSquare c`) along `GaloisField.zmodThreeBasis hm`
yields a complete cap set of cardinality `3 ^ (2 * m)` in `Fin (3 * m) → ZMod 3`. -/
theorem isCompleteCapSet_prodThreeToFinset_ellipticParaboloid {m : ℕ} (hm : m ≠ 0)
    {c : GaloisField 3 m} (hc : ¬ IsSquare c) :
    Finset.IsCompleteCapSet (prodThreeToFinset hm (Set.ellipticParaboloid c)) :=
  (isCompleteCapSet_prodThreeToFinset_iff hm _).mpr (isCompleteCapset_ellipticParaboloid hc)

end GaloisField

/-! ### 4. Hypothesis Sharpness, Exact Characterizations, and Non-Vacuity -/

namespace Set
open _root_.Set

/-- Over any field `K` with `ringChar K ≠ 2`, if `c : K` is a square (`c = s * s`), then
`Set.ellipticParaboloid c` contains the three distinct `K`-collinear points `(0, 0, 0)`,
`(s, 1, 0)`, and `(-s, -1, 0)` on the line `K ∙ (s, 1, 0)` and is therefore not an affine cap
over `K`. -/
theorem not_isAffineCap_ellipticParaboloid_of_isSquare {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {c : K} (hc : IsSquare c) :
    ¬ Set.IsAffineCap K (ellipticParaboloid c) := by
  rcases hc with ⟨s, rfl⟩
  intro hcap
  have hp₀ : ((0 : K), (0 : K), (0 : K)) ∈ ellipticParaboloid (s * s) := by simp
  have hp₁ : (s, (1 : K), (0 : K)) ∈ ellipticParaboloid (s * s) := by
    simp only [mem_ellipticParaboloid]
    ring
  have hp₂ : (-s, (-1 : K), (0 : K)) ∈ ellipticParaboloid (s * s) := by
    simp only [mem_ellipticParaboloid]
    ring
  have h01 : ((0 : K), (0 : K), (0 : K)) ≠ (s, 1, 0) :=
    fun h ↦ zero_ne_one (congrArg (Prod.fst ∘ Prod.snd) h)
  have h12 : (s, (1 : K), (0 : K)) ≠ (-s, -1, 0) :=
    fun h ↦ (Ring.neg_one_ne_one_of_char_ne_two hchar).symm (congrArg (Prod.fst ∘ Prod.snd) h)
  have h02 : ((0 : K), (0 : K), (0 : K)) ≠ (-s, -1, 0) :=
    fun h ↦ neg_ne_zero.mpr one_ne_zero (congrArg (Prod.fst ∘ Prod.snd) h).symm
  have hcol : Collinear K ({((0 : K), (0 : K), (0 : K)), (s, 1, 0), (-s, -1, 0)} :
      Set (K × K × K)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0, 0, 0), (s, 1, 0), ?_⟩
    rintro u (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by ext <;> simp⟩
  exact hcap hp₀ hp₁ hp₂ h01 h12 h02 hcol

/-- Over any field `K` with `ringChar K ≠ 2`, `Set.ellipticParaboloid c` is an affine cap over `K`
if and only if `c` is not a square in `K`. -/
theorem isAffineCap_ellipticParaboloid_iff {K : Type*} [Field K] (hchar : ringChar K ≠ 2)
    (c : K) :
    Set.IsAffineCap K (ellipticParaboloid c) ↔ ¬ IsSquare c :=
  ⟨fun hcap hc ↦ not_isAffineCap_ellipticParaboloid_of_isSquare hchar hc hcap,
    isAffineCap_ellipticParaboloid⟩

/-- Sharpness of `ringChar K ≠ 2` in `Set.not_isAffineCap_ellipticParaboloid_of_isSquare`: over
`ZMod 2`, every element `c` is a square, yet `Set.ellipticParaboloid c` is an affine cap over
`ZMod 2` because every `ZMod 2`-line has only two points. -/
theorem isAffineCap_ellipticParaboloid_zmod_two (c : ZMod 2) :
    IsSquare c ∧ Set.IsAffineCap (ZMod 2) (ellipticParaboloid c) := by
  refine ⟨FiniteField.isSquare_of_char_two (ringChar.eq (ZMod 2) 2) c, ?_⟩
  rw [isAffineCap_iff_notMem_affineSpan]
  intro x _ y _ z _ _ hz
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
  rcases hz with ⟨r, hr⟩
  rw [AffineMap.lineMap_apply_module'] at hr
  fin_cases r
  · change (0 : ZMod 2) • (y - x) + x = z at hr
    rw [zero_smul, zero_add] at hr
    exact Or.inl hr.symm
  · change (1 : ZMod 2) • (y - x) + x = z at hr
    rw [one_smul, sub_add_cancel] at hr
    exact Or.inr hr.symm

/-- Over any field extension `K` of `ZMod 3`, if `c : K` is a square, then
`Set.ellipticParaboloid c` is not a capset over `ZMod 3`. -/
theorem not_isCapset_ellipticParaboloid_of_isSquare {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {c : K} (hc : IsSquare c) :
    ¬ Set.IsCapset (ellipticParaboloid c) := by
  rcases hc with ⟨s, rfl⟩
  rw [isCapset_iff_add_eq_zero]
  intro hcap
  have hp₀ : ((0 : K), (0 : K), (0 : K)) ∈ ellipticParaboloid (s * s) := by simp
  have hp₁ : (s, (1 : K), (0 : K)) ∈ ellipticParaboloid (s * s) := by
    simp only [mem_ellipticParaboloid]
    ring
  have hp₂ : (-s, (-1 : K), (0 : K)) ∈ ellipticParaboloid (s * s) := by
    simp only [mem_ellipticParaboloid]
    ring
  have hsum : ((0 : K), (0 : K), (0 : K)) + (s, 1, 0) + (-s, -1, 0) = 0 := by
    ext <;> simp
  have heq := (hcap hp₀ hp₁ hp₂ hsum).1
  exact zero_ne_one (congrArg (Prod.fst ∘ Prod.snd) heq)

@[simp, grind =]
theorem isCapset_ellipticParaboloid_iff {K : Type*} [Field K] [Algebra (ZMod 3) K] (c : K) :
    Set.IsCapset (ellipticParaboloid c) ↔ ¬ IsSquare c :=
  ⟨fun hcap hc ↦ not_isCapset_ellipticParaboloid_of_isSquare hc hcap,
    isCapset_ellipticParaboloid⟩

@[simp, grind =]
theorem isCompleteCapset_ellipticParaboloid_iff {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 3) K] (c : K) :
    Set.IsCompleteCapset (ellipticParaboloid c) ↔ ¬ IsSquare c :=
  ⟨fun hcomp hc ↦ not_isCapset_ellipticParaboloid_of_isSquare hc hcomp.isCapset,
    isCompleteCapset_ellipticParaboloid⟩

@[simp, grind =]
theorem isCompleteAffineCap_ellipticParaboloid_iff {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 3) K] (c : K) :
    Set.IsCompleteAffineCap K (ellipticParaboloid c) ↔ ¬ IsSquare c :=
  ⟨fun hcomp hc ↦
      not_isAffineCap_ellipticParaboloid_of_isSquare
        (three_eq_zero_and_ringChar_ne_two K).2 hc hcomp.isAffineCap,
    isCompleteAffineCap_ellipticParaboloid⟩

end Set

namespace GaloisField
open _root_.GaloisField

@[grind =]
theorem isCapset_ellipticParaboloid_iff {m : ℕ} (c : GaloisField 3 m) :
    Set.IsCapset (Set.ellipticParaboloid c) ↔ ¬ IsSquare c :=
  Set.isCapset_ellipticParaboloid_iff c

@[grind =]
theorem isCompleteCapset_ellipticParaboloid_iff {m : ℕ} (c : GaloisField 3 m) :
    Set.IsCompleteCapset (Set.ellipticParaboloid c) ↔ ¬ IsSquare c :=
  Set.isCompleteCapset_ellipticParaboloid_iff c

@[grind =]
theorem isCapSet_prodThreeToFinset_ellipticParaboloid_iff {m : ℕ} (hm : m ≠ 0)
    (c : GaloisField 3 m) :
    (prodThreeToFinset hm (Set.ellipticParaboloid c)).IsCapSet ↔ ¬ IsSquare c :=
  (isCapSet_prodThreeToFinset_iff hm _).trans (Set.isCapset_ellipticParaboloid_iff c)

@[grind =]
theorem isCompleteCapSet_prodThreeToFinset_ellipticParaboloid_iff {m : ℕ} (hm : m ≠ 0)
    (c : GaloisField 3 m) :
    Finset.IsCompleteCapSet (prodThreeToFinset hm (Set.ellipticParaboloid c)) ↔ ¬ IsSquare c :=
  (isCompleteCapSet_prodThreeToFinset_iff hm _).trans
    (Set.isCompleteCapset_ellipticParaboloid_iff c)

/-- Intended-domain non-vacuity: for every `m : ℕ`, `GaloisField 3 m` possesses a non-square `c`
whose elliptic paraboloid `Set.ellipticParaboloid c` is a complete capset. -/
theorem exists_ellipticParaboloid_isCompleteCapset (m : ℕ) :
    ∃ c : GaloisField 3 m, ¬ IsSquare c ∧ Set.IsCompleteCapset (Set.ellipticParaboloid c) := by
  have hchar : ringChar (GaloisField 3 m) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 m) 3]
    decide
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := GaloisField 3 m) hchar
  exact ⟨c, hc, isCompleteCapset_ellipticParaboloid hc⟩

/-- Intended-domain `Finset` non-vacuity: for every `m ≠ 0`, there exists a non-square
`c : GaloisField 3 m` whose transported elliptic paraboloid in `Fin (3 * m) → ZMod 3` is a
complete cap set of cardinality `3 ^ (2 * m)`. -/
theorem exists_prodThreeToFinset_ellipticParaboloid_isCompleteCapSet {m : ℕ} (hm : m ≠ 0) :
    ∃ c : GaloisField 3 m,
      ¬ IsSquare c ∧
      Finset.IsCompleteCapSet (prodThreeToFinset hm (Set.ellipticParaboloid c)) ∧
      (prodThreeToFinset hm (Set.ellipticParaboloid c)).card = 3 ^ (2 * m) := by
  obtain ⟨c, hc, hcomp⟩ := exists_ellipticParaboloid_isCompleteCapset m
  exact ⟨c, hc, (isCompleteCapSet_prodThreeToFinset_iff hm _).mpr hcomp,
    card_prodThreeToFinset_ellipticParaboloid hm c⟩

end GaloisField

end Papers.arxiv_2602_05254
