module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Octonion.Automorphism
public import PaperLib.Geometry.SpecialHolonomy.G2Algebra

import PaperLib.Analysis.Octonion.SphericalGeometry

/-!
# Fano Frame, Bryant Contraction, and Cayley-Doubling Symmetries in $\mathrm{Im}\mathbb{O}$

Bridges the canonical Cayley-Dickson octonions `TauCeti.DivisionOctonionReal` and imaginary
octonions `TauCeti.CayleyDickson.imaginary ℝ` with the combinatorial $G_2$ structure constants
`SpecialHolonomy.g2TripleSign` and `SpecialHolonomy.g2QuadSign`.

## Main declarations

- `Papers.arxiv_2606_08299.fanoBasis`: standard orthonormal basis `(b₀, ..., b₆)` of
  `imaginary ℝ` aligned with `g2TripleSign`.
- `Papers.arxiv_2606_08299.coassociativeForm`: totally antisymmetric $G_2$ $4$-form $\psi$
  on `imaginary ℝ`.
- `Papers.arxiv_2606_08299.bryant_contraction_imaginary`: basis-free Bryant contraction
  `∑ k, φ(a, b, f k) * φ(c, d, f k) = ⟪a, c⟫⟪b, d⟫ - ⟪a, d⟫⟪b, c⟫ + ψ(a, b, c, d)`.
- `Papers.arxiv_2606_08299.exists_algAut_fix_neg_of_inner_zero`: existence of `γ ∈ AlgAut`
  fixing unit `u` and negating `w ⟂ u`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open Octonion.SphericalGeometry
open scoped InnerProductSpace Quaternion

/-! ### Standard Fano orthonormal basis of `imaginary ℝ` -/

private def fanoRaw (i : Fin 7) : DivisionOctonionReal :=
  match i with
  | 0 => ⟨⟨0, 1, 0, 0⟩, 0⟩
  | 1 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 2 => ⟨⟨0, 0, 0, 1⟩, 0⟩
  | 3 => ⟨0, ⟨1, 0, 0, 0⟩⟩
  | 4 => ⟨0, ⟨0, 1, 0, 0⟩⟩
  | 5 => ⟨0, ⟨0, 0, 1, 0⟩⟩
  | 6 => ⟨0, ⟨0, 0, 0, -1⟩⟩

private theorem fanoRaw_mem_imaginary (i : Fin 7) : fanoRaw i ∈ imaginary ℝ := by
  rw [mem_imaginary_iff_re]
  fin_cases i <;> rfl

/-- The seven standard Fano unit imaginary octonions `(i, j, k, l, il, jl, -kl)` in `imaginary ℝ`,
ordered so that `associativeForm` matches `SpecialHolonomy.g2TripleSign`. -/
def fanoVec (i : Fin 7) : imaginary ℝ :=
  ⟨fanoRaw i, fanoRaw_mem_imaginary i⟩

private theorem coe_fanoVec (i : Fin 7) : (fanoVec i : DivisionOctonionReal) = fanoRaw i := rfl

private theorem inner_fanoVec (i j : Fin 7) :
    ⟪fanoVec i, fanoVec j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
  rw [Submodule.coe_inner, real_inner_eq_re_mul_star, coe_fanoVec, coe_fanoVec]
  fin_cases i <;> fin_cases j <;> norm_num [fanoRaw]

theorem orthonormal_fanoVec : Orthonormal ℝ fanoVec := by
  rw [orthonormal_iff_ite]
  exact inner_fanoVec

/-- The standard Fano orthonormal basis `(b₀, ..., b₆)` of `imaginary ℝ`. -/
def fanoBasis : OrthonormalBasis (Fin 7) ℝ (imaginary ℝ) :=
  OrthonormalBasis.mk orthonormal_fanoVec
    (le_of_eq (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card orthonormal_fanoVec.linearIndependent).trans
        (by rw [Fintype.card_fin, finrank_imaginary ℝ]))).symm)

@[simp]
theorem fanoBasis_apply (i : Fin 7) : fanoBasis i = fanoVec i := by
  rw [fanoBasis, OrthonormalBasis.coe_mk]

private def fanoRawZ (i : Fin 7) : CayleyDickson ℍ[ℤ] :=
  match i with
  | 0 => ⟨⟨0, 1, 0, 0⟩, 0⟩
  | 1 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 2 => ⟨⟨0, 0, 0, 1⟩, 0⟩
  | 3 => ⟨0, ⟨1, 0, 0, 0⟩⟩
  | 4 => ⟨0, ⟨0, 1, 0, 0⟩⟩
  | 5 => ⟨0, ⟨0, 0, 1, 0⟩⟩
  | 6 => ⟨0, ⟨0, 0, 0, -1⟩⟩

private def octZSum (i j : Fin 7) : CayleyDickson ℍ[ℤ] :=
  -(if i = j then (1 : ℤ) else 0) • (1 : CayleyDickson ℍ[ℤ]) +
    ∑ k : Fin 7, g2TripleSign i j k • fanoRawZ k

private def octZToFin8 (x : CayleyDickson ℍ[ℤ]) : Fin 8 → ℤ :=
  ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK, x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]

private theorem octZToFin8_inj {x y : CayleyDickson ℍ[ℤ]}
    (h : octZToFin8 x = octZToFin8 y) : x = y := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  have h4 := congrFun h 4; have h5 := congrFun h 5
  have h6 := congrFun h 6; have h7 := congrFun h 7
  ext <;> simp_all [octZToFin8]

private theorem octZToFin8_fanoRawZ_mul (i j : Fin 7) :
    octZToFin8 (fanoRawZ i * fanoRawZ j) = octZToFin8 (octZSum i j) := by
  revert i j; decide

private theorem fanoRawZ_mul (i j : Fin 7) : fanoRawZ i * fanoRawZ j = octZSum i j :=
  octZToFin8_inj (octZToFin8_fanoRawZ_mul i j)

private def castOctZ (x : CayleyDickson ℍ[ℤ]) : DivisionOctonionReal :=
  ⟨⟨(x.fst.re : ℝ), (x.fst.imI : ℝ), (x.fst.imJ : ℝ), (x.fst.imK : ℝ)⟩,
   ⟨(x.snd.re : ℝ), (x.snd.imI : ℝ), (x.snd.imJ : ℝ), (x.snd.imK : ℝ)⟩⟩

private theorem castOctZ_fanoRawZ (i : Fin 7) : castOctZ (fanoRawZ i) = fanoRaw i := by
  fin_cases i <;> ext <;> simp [castOctZ, fanoRawZ, fanoRaw]

private theorem castOctZ_mul (x y : CayleyDickson ℍ[ℤ]) :
    castOctZ (x * y) = castOctZ x * castOctZ y := by
  ext <;> simp [castOctZ] <;> ring

private theorem castOctZ_octZSum (i j : Fin 7) :
    castOctZ (octZSum i j) =
      -(if i = j then (1 : ℝ) else 0) • (1 : DivisionOctonionReal) +
        ∑ k : Fin 7, (g2TripleSign i j k : ℝ) • fanoRaw k := by
  have hcoord : ∀ x y : CayleyDickson ℍ[ℤ], castOctZ (x + y) = castOctZ x + castOctZ y := by
    intro x y; ext <;> simp [castOctZ]
  have hsmul : ∀ (z : ℤ) (x : CayleyDickson ℍ[ℤ]),
      castOctZ (z • x) = (z : ℝ) • castOctZ x := by
    intro z x; ext <;> simp [castOctZ, zsmul_eq_mul] <;> ring
  have hsum : ∀ (s : Finset (Fin 7)) (g : Fin 7 → CayleyDickson ℍ[ℤ]),
      castOctZ (∑ k ∈ s, g k) = ∑ k ∈ s, castOctZ (g k) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => ext <;> simp [castOctZ]
    | insert a s ha ih => rw [Finset.sum_insert ha, hcoord, ih, Finset.sum_insert ha]
  unfold octZSum
  rw [hcoord, hsmul, hsum]
  have h1 : castOctZ (1 : CayleyDickson ℍ[ℤ]) = (1 : DivisionOctonionReal) := by
    ext <;> simp [castOctZ]
  rw [h1]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsmul, castOctZ_fanoRawZ]

theorem fanoVec_mul_fanoVec (i j : Fin 7) :
    (fanoVec i : DivisionOctonionReal) * (fanoVec j : DivisionOctonionReal) =
      -(if i = j then (1 : ℝ) else 0) • (1 : DivisionOctonionReal) +
        ∑ k : Fin 7, (g2TripleSign i j k : ℝ) • (fanoVec k : DivisionOctonionReal) := by
  simp only [coe_fanoVec]
  rw [← castOctZ_fanoRawZ i, ← castOctZ_fanoRawZ j, ← castOctZ_mul, fanoRawZ_mul,
    castOctZ_octZSum]

theorem associativeForm_fanoBasis (i j k : Fin 7) :
    associativeForm (fanoBasis i).1 (fanoBasis j).1 (fanoBasis k).1 =
      (g2TripleSign i j k : ℝ) := by
  rw [fanoBasis_apply, fanoBasis_apply, fanoBasis_apply, associativeForm_apply,
    ← inner_eq_imaginaryForm_of_mem (fanoVec k).2]
  have hcross : cross (fanoVec i : DivisionOctonionReal) (fanoVec j : DivisionOctonionReal) =
      ∑ m : Fin 7, (g2TripleSign i j m : ℝ) • (fanoVec m : DivisionOctonionReal) := by
    have hmul := mul_eq_neg_inner_smul_one_add_cross (fanoVec i).2 (fanoVec j).2
    have h1 : ⟪(fanoVec i : DivisionOctonionReal), (fanoVec j : DivisionOctonionReal)⟫_ℝ =
        if i = j then 1 else 0 := by
      simpa [Submodule.coe_inner] using inner_fanoVec i j
    rw [fanoVec_mul_fanoVec, h1] at hmul
    exact (add_left_cancel hmul).symm
  rw [hcross, sum_inner]
  simp only [real_inner_smul_left]
  have hinner : ∀ m : Fin 7,
      ⟪(fanoVec m : DivisionOctonionReal), (fanoVec k : DivisionOctonionReal)⟫_ℝ =
        if m = k then 1 else 0 := fun m ↦ by
    simpa [Submodule.coe_inner] using inner_fanoVec m k
  simp [hinner]

/-- Bilinear `ℝ`-linear map packaging `TauCeti.CayleyDickson.imaginaryCross`. -/
def imaginaryCrossLM : imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ where
  toFun a :=
    { toFun := fun b ↦ imaginaryCross a b
      map_add' := fun b₁ b₂ ↦ imaginaryCross_add_right a b₁ b₂
      map_smul' := fun r b ↦ imaginaryCross_smul_right r a b }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ imaginaryCross_add_left a₁ a₂ b
  map_smul' r a := LinearMap.ext fun b ↦ imaginaryCross_smul_left r a b

@[simp]
theorem imaginaryCrossLM_apply (a b : imaginary ℝ) :
    imaginaryCrossLM a b = imaginaryCross a b := by rfl

theorem imaginaryCross_fanoBasis (i j : Fin 7) :
    imaginaryCross (fanoBasis i) (fanoBasis j) =
      ∑ k : Fin 7, (g2TripleSign i j k : ℝ) • fanoBasis k := by
  refine InnerProductSpace.ext_inner_right_basis fanoBasis.toBasis fun k ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.1 fanoBasis.orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Submodule.coe_inner, coe_imaginaryCross, inner_eq_imaginaryForm_of_mem (fanoBasis k).2,
    ← associativeForm_apply, associativeForm_fanoBasis]

/-! ### Bryant contraction on `g2TripleSign` and `g2QuadSign` -/

private lemma g2TripleSign_swap_left (i j k : Fin 7) :
    g2TripleSign j i k = -g2TripleSign i j k := by
  have h := stdG2Form.map_swap ![stdBasis7 i, stdBasis7 j, stdBasis7 k]
    (by decide : (0 : Fin 3) ≠ 1)
  have hfn : ![stdBasis7 i, stdBasis7 j, stdBasis7 k] ∘ Equiv.swap (0 : Fin 3) 1 =
      ![stdBasis7 j, stdBasis7 i, stdBasis7 k] := by
    funext r; fin_cases r <;> rfl
  change stdG2Form (![stdBasis7 i, stdBasis7 j, stdBasis7 k] ∘ Equiv.swap (0 : Fin 3) 1) =
    -stdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] at h
  rw [hfn, stdG2Form_apply_basis, stdG2Form_apply_basis] at h
  exact_mod_cast h

private lemma g2TripleSign_swap_right (i j k : Fin 7) :
    g2TripleSign i k j = -g2TripleSign i j k := by
  have h := stdG2Form.map_swap ![stdBasis7 i, stdBasis7 j, stdBasis7 k]
    (by decide : (1 : Fin 3) ≠ 2)
  have hfn : ![stdBasis7 i, stdBasis7 j, stdBasis7 k] ∘ Equiv.swap (1 : Fin 3) 2 =
      ![stdBasis7 i, stdBasis7 k, stdBasis7 j] := by
    funext r; fin_cases r <;> rfl
  change stdG2Form (![stdBasis7 i, stdBasis7 j, stdBasis7 k] ∘ Equiv.swap (1 : Fin 3) 2) =
    -stdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] at h
  rw [hfn, stdG2Form_apply_basis, stdG2Form_apply_basis] at h
  exact_mod_cast h

private theorem g2TripleSign_self_left (i k : Fin 7) :
    g2TripleSign i i k = 0 := by
  have h := g2TripleSign_swap_left i i k; omega

private theorem g2TripleSign_rotate (i j k : Fin 7) :
    g2TripleSign j k i = g2TripleSign i j k := by
  have h1 := g2TripleSign_swap_left i j k
  have h2 := g2TripleSign_swap_right j i k
  omega

private lemma g2QuadSign_swap_first (i j p q : Fin 7) :
    g2QuadSign j i p q = -g2QuadSign i j p q := by
  have h := stdG2DualForm.map_swap
    ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] (by decide : (0 : Fin 4) ≠ 1)
  have hfn : ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] ∘
      Equiv.swap (0 : Fin 4) 1 = ![stdBasis7 j, stdBasis7 i, stdBasis7 p, stdBasis7 q] := by
    funext r; fin_cases r <;> rfl
  change stdG2DualForm (![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] ∘
    Equiv.swap (0 : Fin 4) 1) =
    -stdG2DualForm ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] at h
  rw [hfn, stdG2DualForm_apply_basis, stdG2DualForm_apply_basis] at h
  exact_mod_cast h

private lemma g2QuadSign_swap_middle (i j p q : Fin 7) :
    g2QuadSign i p j q = -g2QuadSign i j p q := by
  have h := stdG2DualForm.map_swap
    ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] (by decide : (1 : Fin 4) ≠ 2)
  have hfn : ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] ∘
      Equiv.swap (1 : Fin 4) 2 = ![stdBasis7 i, stdBasis7 p, stdBasis7 j, stdBasis7 q] := by
    funext r; fin_cases r <;> rfl
  change stdG2DualForm (![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] ∘
    Equiv.swap (1 : Fin 4) 2) =
    -stdG2DualForm ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] at h
  rw [hfn, stdG2DualForm_apply_basis, stdG2DualForm_apply_basis] at h
  exact_mod_cast h

private lemma g2QuadSign_swap_last (i j p q : Fin 7) :
    g2QuadSign i j q p = -g2QuadSign i j p q := by
  have h := stdG2DualForm.map_swap
    ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] (by decide : (2 : Fin 4) ≠ 3)
  have hfn : ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] ∘
      Equiv.swap (2 : Fin 4) 3 = ![stdBasis7 i, stdBasis7 j, stdBasis7 q, stdBasis7 p] := by
    funext r; fin_cases r <;> rfl
  change stdG2DualForm (![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] ∘
    Equiv.swap (2 : Fin 4) 3) =
    -stdG2DualForm ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] at h
  rw [hfn, stdG2DualForm_apply_basis, stdG2DualForm_apply_basis] at h
  exact_mod_cast h

private lemma g2QuadSign_self_first (i p q : Fin 7) :
    g2QuadSign i i p q = 0 := by
  have h := g2QuadSign_swap_first i i p q; omega

private lemma g2QuadSign_self_last (i j p : Fin 7) :
    g2QuadSign i j p p = 0 := by
  have h := g2QuadSign_swap_last i j p p; omega

private theorem det2Int_swap_left (i j p q : Fin 7) :
    det2Int j i p q = -det2Int i j p q := by
  simp only [det2Int_def]; ring

private theorem det2Int_swap_right (i j p q : Fin 7) :
    det2Int i j q p = -det2Int i j p q := by
  simp only [det2Int_def]; ring

private theorem det2Int_self_left (i p q : Fin 7) : det2Int i i p q = 0 := by
  simp only [det2Int_def]; ring

private theorem det2Int_self_right (i j p : Fin 7) : det2Int i j p p = 0 := by
  simp only [det2Int_def]; ring

private def pairs21 : Fin 21 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private lemma exists_pairs21_of_lt {i j : Fin 7} (hij : i < j) :
    ∃ a : Fin 21, pairs21 a = (i, j) := by
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.mk_lt_mk] <;> first
    | omega | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩
    | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩
    | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩ | exact ⟨20, rfl⟩

private lemma sum_fin7_eq (f : Fin 7 → ℤ) :
    ∑ m : Fin 7, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  ring

private lemma bryant_contraction_pairs21 (a b : Fin 21) :
    ∑ m : Fin 7, g2TripleSign m (pairs21 a).1 (pairs21 a).2 *
        g2TripleSign m (pairs21 b).1 (pairs21 b).2 =
      det2Int (pairs21 a).1 (pairs21 a).2 (pairs21 b).1 (pairs21 b).2 +
        g2QuadSign (pairs21 a).1 (pairs21 a).2 (pairs21 b).1 (pairs21 b).2 := by
  rw [sum_fin7_eq]
  revert b; fin_cases a <;> decide

private lemma bryant_contraction_lt' {i j p q : Fin 7} (hij : i < j) (hpq : p < q) :
    ∑ m : Fin 7, g2TripleSign i j m * g2TripleSign p q m =
      det2Int i j p q + g2QuadSign i j p q := by
  obtain ⟨a, ha⟩ := exists_pairs21_of_lt hij
  obtain ⟨b, hb⟩ := exists_pairs21_of_lt hpq
  have h := bryant_contraction_pairs21 a b
  rw [ha, hb] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [g2TripleSign_rotate m i j, g2TripleSign_rotate m p q]

theorem bryant_contraction_all (i j p q : Fin 7) :
    ∑ m : Fin 7, g2TripleSign i j m * g2TripleSign p q m =
      det2Int i j p q + g2QuadSign i j p q := by
  have hleft : ∀ i j p q : Fin 7, p < q →
      ∑ m : Fin 7, g2TripleSign i j m * g2TripleSign p q m =
        det2Int i j p q + g2QuadSign i j p q := by
    intro i j p q hpq
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact bryant_contraction_lt' hij hpq
    · simp only [g2TripleSign_self_left, zero_mul, Finset.sum_const_zero,
        det2Int_self_left, g2QuadSign_self_first, add_zero]
    · have h := bryant_contraction_lt' hij hpq
      simp_rw [g2TripleSign_swap_left j i, neg_mul, Finset.sum_neg_distrib,
        det2Int_swap_left j i, g2QuadSign_swap_first j i]
      linarith
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact hleft i j p q hpq
  · simp only [g2TripleSign_self_left, mul_zero, Finset.sum_const_zero,
      det2Int_self_right, g2QuadSign_self_last, add_zero]
  · have h := hleft i j q p hpq
    simp_rw [g2TripleSign_swap_left q p, mul_neg, Finset.sum_neg_distrib,
      det2Int_swap_right i j q p, g2QuadSign_swap_last i j q p]
    linarith

/-! ### Coassociative $4$-form $\psi$ and basis-free contractions on `imaginary ℝ` -/

/-- The canonical $G_2$-invariant coassociative $4$-form
`ψ(a, b, c, d) = (1 / 2) * ⟪associatorImag a b c, d⟫_ℝ` on `imaginary ℝ`. -/
def coassociativeForm :
    imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦
            { toFun := fun d ↦ (1 / 2 : ℝ) * ⟪associatorImag a b c, d⟫_ℝ
              map_add' := fun d₁ d₂ ↦ by rw [inner_add_right, mul_add]
              map_smul' := fun r d ↦ by
                rw [real_inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦ by
            simp only [associatorImag_add_right, inner_add_left, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.add_apply]; ring
          map_smul' := fun r c ↦ LinearMap.ext fun d ↦ by
            simp only [associatorImag_smul_right, inner_smul_left, RCLike.conj_to_real,
              LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
        simp only [associatorImag_add_middle, inner_add_left, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]; ring
      map_smul' := fun r b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
        simp only [associatorImag_smul_middle, inner_smul_left, RCLike.conj_to_real,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
    simp only [associatorImag_add_left, inner_add_left, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]; ring
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
    simp only [associatorImag_smul_left, inner_smul_left, RCLike.conj_to_real, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem coassociativeForm_apply (a b c d : imaginary ℝ) :
    coassociativeForm a b c d = (1 / 2 : ℝ) * ⟪associatorImag a b c, d⟫_ℝ := by rfl

private theorem inner_cross_cross_fanoBasis (i j p q : Fin 7) :
    ⟪imaginaryCross (fanoBasis i) (fanoBasis j),
      imaginaryCross (fanoBasis p) (fanoBasis q)⟫_ℝ =
      (det2Int i j p q : ℝ) + (g2QuadSign i j p q : ℝ) := by
  rw [imaginaryCross_fanoBasis i j, imaginaryCross_fanoBasis p q, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    orthonormal_iff_ite.1 fanoBasis.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [mul_comm (g2TripleSign p q _ : ℝ)]
  exact_mod_cast bryant_contraction_all i j p q

theorem coassociativeForm_fanoBasis (i j p q : Fin 7) :
    coassociativeForm (fanoBasis i) (fanoBasis j) (fanoBasis p) (fanoBasis q) =
      (g2QuadSign i j p q : ℝ) := by
  rw [coassociativeForm_apply]
  have hsub := imaginaryCross_imaginaryCross_sub (fanoBasis i) (fanoBasis j) (fanoBasis p)
  have hinner := congrArg (fun x : imaginary ℝ ↦ ⟪x, fanoBasis q⟫_ℝ) hsub
  simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hinner
  have h1 : ⟪imaginaryCross (imaginaryCross (fanoBasis i) (fanoBasis j)) (fanoBasis p),
      fanoBasis q⟫_ℝ =
      ⟪imaginaryCross (fanoBasis i) (fanoBasis j),
        imaginaryCross (fanoBasis p) (fanoBasis q)⟫_ℝ := by
    rw [← inner_imaginaryCross_rotate (imaginaryCross (fanoBasis i) (fanoBasis j)),
      real_inner_comm]
  have h2 : -⟪imaginaryCross (fanoBasis i) (imaginaryCross (fanoBasis j) (fanoBasis p)),
      fanoBasis q⟫_ℝ =
      ⟪imaginaryCross (fanoBasis j) (fanoBasis p),
        imaginaryCross (fanoBasis i) (fanoBasis q)⟫_ℝ := by
    rw [← inner_neg_left, ← imaginaryCross_swap,
      ← inner_imaginaryCross_rotate (imaginaryCross (fanoBasis j) (fanoBasis p)),
      real_inner_comm]
  rw [sub_eq_add_neg, h1, h2, inner_cross_cross_fanoBasis i j p q,
    inner_cross_cross_fanoBasis j p i q] at hinner
  simp only [orthonormal_iff_ite.1 fanoBasis.orthonormal] at hinner
  have hk_comm : ∀ a b : Fin 7, kDelta a b = kDelta b a := by
    intro a b; rw [kDelta_def, kDelta_def]; split_ifs with hab hba <;> simp_all
  have hcast : ∀ a b : Fin 7, (if a = b then (1 : ℝ) else 0) = (kDelta a b : ℝ) := by
    intro a b; rw [kDelta_def]; split_ifs <;> simp
  have hdet : (det2Int i j p q : ℝ) + (det2Int j p i q : ℝ) -
      (if i = j then (1 : ℝ) else 0) * (if p = q then 1 else 0) +
      (if j = p then (1 : ℝ) else 0) * (if i = q then 1 else 0) = 0 := by
    rw [hcast i j, hcast p q, hcast j p, hcast i q]
    exact_mod_cast show det2Int i j p q + det2Int j p i q -
        kDelta i j * kDelta p q + kDelta j p * kDelta i q = 0 by
      simp only [det2Int_def]
      rw [hk_comm j i, hk_comm p i]
      ring
  have hpsi : g2QuadSign j p i q = g2QuadSign i j p q := by
    rw [g2QuadSign_swap_middle, g2QuadSign_swap_first, neg_neg]
  rw [hpsi] at hinner
  linarith

private theorem quadrilinear_eq_of_fanoBasis
    (F G : imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] ℝ)
    (h : ∀ i j p q : Fin 7,
      F (fanoBasis i) (fanoBasis j) (fanoBasis p) (fanoBasis q) =
        G (fanoBasis i) (fanoBasis j) (fanoBasis p) (fanoBasis q))
    (a b c d : imaginary ℝ) : F a b c d = G a b c d := by
  suffices hF : F = G by rw [hF]
  refine fanoBasis.toBasis.ext fun i ↦ fanoBasis.toBasis.ext fun j ↦
    fanoBasis.toBasis.ext fun p ↦ fanoBasis.toBasis.ext fun q ↦ ?_
  simpa [OrthonormalBasis.coe_toBasis] using h i j p q

private def crossCrossSubMap :
    imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] imaginary ℝ →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦
            { toFun := fun d ↦
                ⟪imaginaryCross a b, imaginaryCross c d⟫_ℝ -
                  (⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ)
              map_add' := fun d₁ d₂ ↦ by
                simp only [imaginaryCross_add_right, inner_add_right]; ring
              map_smul' := fun r d ↦ by
                simp only [imaginaryCross_smul_right, inner_smul_right, RingHom.id_apply]; ring }
          map_add' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦ by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
              imaginaryCross_add_left, inner_add_right]; ring
          map_smul' := fun r c ↦ LinearMap.ext fun d ↦ by
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              imaginaryCross_smul_left, inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          imaginaryCross_add_right, inner_add_left]; ring
      map_smul' := fun r b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          imaginaryCross_smul_right, inner_smul_left, RCLike.conj_to_real,
          RingHom.id_apply]; ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      imaginaryCross_add_left, inner_add_left]; ring
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      imaginaryCross_smul_left, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply]; ring

/-- Basis-free cross-product inner identity on `imaginary ℝ`:
`⟪a × b, c × d⟫ = ⟪a, c⟫⟪b, d⟫ - ⟪a, d⟫⟪b, c⟫ + ψ(a, b, c, d)`. -/
theorem inner_imaginaryCross_imaginaryCross (a b c d : imaginary ℝ) :
    ⟪imaginaryCross a b, imaginaryCross c d⟫_ℝ =
      ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ + coassociativeForm a b c d := by
  have h := quadrilinear_eq_of_fanoBasis crossCrossSubMap coassociativeForm (fun i j p q ↦ by
    change ⟪imaginaryCross (fanoBasis i) (fanoBasis j),
        imaginaryCross (fanoBasis p) (fanoBasis q)⟫_ℝ -
        (⟪fanoBasis i, fanoBasis p⟫_ℝ * ⟪fanoBasis j, fanoBasis q⟫_ℝ -
          ⟪fanoBasis i, fanoBasis q⟫_ℝ * ⟪fanoBasis j, fanoBasis p⟫_ℝ) =
      coassociativeForm (fanoBasis i) (fanoBasis j) (fanoBasis p) (fanoBasis q)
    rw [inner_cross_cross_fanoBasis, coassociativeForm_fanoBasis]
    simp only [orthonormal_iff_ite.1 fanoBasis.orthonormal, det2Int_def, kDelta_def]
    split_ifs <;> norm_num) a b c d
  change ⟪imaginaryCross a b, imaginaryCross c d⟫_ℝ -
      (⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ) = coassociativeForm a b c d at h
  linarith

/-- Basis-free Bryant contraction identity over any orthonormal basis `f` of `imaginary ℝ`. -/
theorem bryant_contraction_imaginary (f : OrthonormalBasis (Fin 7) ℝ (imaginary ℝ))
    (a b c d : imaginary ℝ) :
    ∑ k : Fin 7, associativeForm a.1 b.1 (f k).1 * associativeForm c.1 d.1 (f k).1 =
      ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ + coassociativeForm a b c d := by
  have hterm (k : Fin 7) :
      associativeForm a.1 b.1 (f k).1 * associativeForm c.1 d.1 (f k).1 =
        ⟪imaginaryCross a b, f k⟫_ℝ * ⟪f k, imaginaryCross c d⟫_ℝ := by
    simp only [associativeForm_apply, ← inner_eq_imaginaryForm_of_mem (f k).2,
      ← coe_imaginaryCross, ← Submodule.coe_inner]
    rw [real_inner_comm (imaginaryCross c d) (f k)]
  simp_rw [hterm]
  rw [f.sum_inner_mul_inner, inner_imaginaryCross_imaginaryCross]

/-- Total antisymmetry of `coassociativeForm`. -/
theorem coassociativeForm_swap_first (a b c d : imaginary ℝ) :
    coassociativeForm b a c d = -coassociativeForm a b c d := by
  rw [coassociativeForm_apply, coassociativeForm_apply, associatorImag_swap_left,
    inner_neg_left, mul_neg]

theorem coassociativeForm_swap_middle (a b c d : imaginary ℝ) :
    coassociativeForm a c b d = -coassociativeForm a b c d := by
  rw [coassociativeForm_apply, coassociativeForm_apply, associatorImag_swap_right,
    inner_neg_left, mul_neg]

theorem coassociativeForm_swap_last (a b c d : imaginary ℝ) :
    coassociativeForm a b d c = -coassociativeForm a b c d := by
  rw [coassociativeForm_apply, coassociativeForm_apply, inner_associatorImag_skew a b d c,
    real_inner_comm d, mul_neg]

theorem coassociativeForm_swap_outer_middle (a b c d : imaginary ℝ) :
    coassociativeForm a d c b = -coassociativeForm a b c d := by
  rw [coassociativeForm_swap_last a d b c, coassociativeForm_swap_middle a b d c,
    coassociativeForm_swap_last a b c d]
  ring

@[simp]
theorem coassociativeForm_self_second_fourth (a v b : imaginary ℝ) :
    coassociativeForm a v b v = 0 := by
  have h := coassociativeForm_swap_outer_middle a v b v
  linarith

@[simp]
theorem coassociativeForm_self_first_second (a c d : imaginary ℝ) :
    coassociativeForm a a c d = 0 := by
  rw [coassociativeForm_apply, associatorImag_self_left, inner_zero_left, mul_zero]

@[simp]
theorem coassociativeForm_self_third_fourth (a b c : imaginary ℝ) :
    coassociativeForm a b c c = 0 := by
  rw [coassociativeForm_apply, inner_associatorImag_self_right, mul_zero]

/-- Contraction identity `∑ i j, φ(a, f i, f j) φ(b, f i, f j) = 6 ⟪a, b⟫` for any orthonormal
basis `f` of `imaginary ℝ`. -/
theorem sum_associativeForm_mul_self (f : OrthonormalBasis (Fin 7) ℝ (imaginary ℝ))
    (a b : imaginary ℝ) :
    ∑ i : Fin 7, ∑ j : Fin 7,
        associativeForm a.1 (f i).1 (f j).1 * associativeForm b.1 (f i).1 (f j).1 =
      6 * ⟪a, b⟫_ℝ := by
  have hstep (i : Fin 7) :
      ∑ j : Fin 7, associativeForm a.1 (f i).1 (f j).1 * associativeForm b.1 (f i).1 (f j).1 =
        ⟪a, b⟫_ℝ - ⟪a, f i⟫_ℝ * ⟪f i, b⟫_ℝ := by
    have hff : ⟪f i, f i⟫_ℝ = 1 := by
      rw [orthonormal_iff_ite.1 f.orthonormal]; simp
    rw [bryant_contraction_imaginary f a (f i) b (f i), hff, mul_one,
      coassociativeForm_self_second_fourth, add_zero, real_inner_comm (f i) a]
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, f.sum_inner_mul_inner]
  ring

/-- `AlgAut` preserves `coassociativeForm`. -/
@[simp]
theorem algAut_map_coassociativeForm (g : AlgAut) (a b c d : imaginary ℝ) :
    coassociativeForm (g.restrictImag a) (g.restrictImag b)
        (g.restrictImag c) (g.restrictImag d) =
      coassociativeForm a b c d := by
  rw [coassociativeForm_apply, coassociativeForm_apply, ← map_associatorImag g,
    LinearIsometryEquiv.inner_map_map]

/-! ### Cayley-doubling sign-flip automorphisms in $G_2$ -/

private theorem exists_unit_mem_orthogonal_sub (W : Submodule ℝ (imaginary ℝ))
    (hW : finrank ℝ W < 7) : ∃ w : imaginary ℝ, ‖w‖ = 1 ∧ w ∈ Wᗮ := by
  have hsum : finrank ℝ W + finrank ℝ Wᗮ = finrank ℝ (imaginary ℝ) :=
    W.finrank_add_finrank_orthogonal
  rw [finrank_imaginary ℝ] at hsum
  have hpos : 0 < finrank ℝ Wᗮ := by omega
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨z, hz⟩ := exists_ne (0 : Wᗮ)
  have hz_ne : (z : imaginary ℝ) ≠ 0 := fun h ↦ hz (Subtype.ext h)
  exact ⟨‖(z : imaginary ℝ)‖⁻¹ • (z : imaginary ℝ), norm_smul_inv_norm hz_ne,
    Wᗮ.smul_mem _ z.2⟩

/-- Every pair of orthonormal imaginary octonions extends to a Cayley triple. -/
theorem exists_cayleyTriple_of_orthonormal' {u v : imaginary ℝ}
    (_hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (_huv : ⟪u, v⟫_ℝ = 0) :
    ∃ ℓ : imaginary ℝ, ‖ℓ‖ = 1 ∧ ℓ ∈ (quatSubalgebraImag u v)ᗮ :=
  exists_unit_mem_orthogonal_sub (quatSubalgebraImag u v)
    ((finrank_quatSubalgebraImag_le u v).trans_lt (by norm_num))

/-- Given a unit `u : imaginary ℝ` and `w` orthogonal to `u`, there exists `γ : AlgAut` fixing `u`
and negating `w`. -/
theorem exists_algAut_fix_neg_of_inner_zero {u w : imaginary ℝ} (hu : ‖u‖ = 1)
    (hwu : ⟪u, w⟫_ℝ = 0) :
    ∃ γ : AlgAut, γ.restrictImag u = u ∧ γ.restrictImag w = -w := by
  by_cases hw0 : w = 0
  · subst hw0; exact ⟨1, by simp, by simp⟩
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw0
  have huv : ⟪u, v⟫_ℝ = 0 := by
    dsimp only [v]; rw [real_inner_smul_right, hwu, mul_zero]
  obtain ⟨ℓ, hℓ, hℓ_orth⟩ := exists_cayleyTriple_of_orthonormal' hu hv huv
  have hnegv : ‖-v‖ = 1 := by rw [norm_neg]; exact hv
  have hunegv : ⟪u, -v⟫_ℝ = 0 := by rw [inner_neg_right, huv, neg_zero]
  have hℓ_orth' : ℓ ∈ (quatSubalgebraImag u (-v))ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff] at hℓ_orth ⊢
    rcases hℓ_orth with ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [inner_neg_right, h2, neg_zero],
      by rw [imaginaryCross_neg_right, inner_neg_right, h3, neg_zero]⟩
  obtain ⟨γ, hγu, hγv, _⟩ :=
    AlgAut.exists_map_cayleyTriple hu hv huv hℓ hℓ_orth hu hnegv hunegv hℓ hℓ_orth'
  refine ⟨γ, hγu, ?_⟩
  have hw_eq : w = ‖w‖ • v := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0) w).symm
  rw [hw_eq, map_smul, hγv, smul_neg]

/-- Given any `u : imaginary ℝ`, there exists `γ : AlgAut` negating `u`. -/
theorem exists_algAut_neg (u : imaginary ℝ) : ∃ γ : AlgAut, γ.restrictImag u = -u :=
  AlgAut.exists_map_eq_of_norm_eq (by rw [norm_neg])

/-- Given an orthonormal Cayley triple `(u, v, ℓ)`, there exists `γ : AlgAut` fixing `u, v` (and
`u × v`) and negating `ℓ`. -/
theorem exists_algAut_fix_pair_neg_perp {u v ℓ : imaginary ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    ∃ γ : AlgAut, γ.restrictImag u = u ∧ γ.restrictImag v = v ∧ γ.restrictImag ℓ = -ℓ := by
  have hnegℓ : ‖-ℓ‖ = 1 := by rw [norm_neg]; exact hℓ
  have hnegℓ_orth : -ℓ ∈ (quatSubalgebraImag u v)ᗮ := (quatSubalgebraImag u v)ᗮ.neg_mem hℓ_orth
  exact AlgAut.exists_map_cayleyTriple hu hv huv hℓ hℓ_orth hu hv huv hnegℓ hnegℓ_orth

/-- Given an orthonormal Cayley triple `(u, v, ℓ)`, there exists `γ : AlgAut` negating both
`u` and `v` while fixing `u × v` and `ℓ`. -/
theorem exists_algAut_neg_pair_fix_perp {u v ℓ : imaginary ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hℓ : ‖ℓ‖ = 1) (hℓ_orth : ℓ ∈ (quatSubalgebraImag u v)ᗮ) :
    ∃ γ : AlgAut, γ.restrictImag u = -u ∧ γ.restrictImag v = -v ∧
      γ.restrictImag (imaginaryCross u v) = imaginaryCross u v ∧ γ.restrictImag ℓ = ℓ := by
  have hℓ_orth' : ℓ ∈ (quatSubalgebraImag (-u) (-v))ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff] at hℓ_orth ⊢
    rcases hℓ_orth with ⟨h1, h2, h3⟩
    exact ⟨by rw [inner_neg_right, h1, neg_zero], by rw [inner_neg_right, h2, neg_zero],
      by rw [imaginaryCross_neg_left, imaginaryCross_neg_right, neg_neg]; exact h3⟩
  have hnu : ‖-u‖ = 1 := by rw [norm_neg]; exact hu
  have hnv : ‖-v‖ = 1 := by rw [norm_neg]; exact hv
  have hnuv : ⟪-u, -v⟫_ℝ = 0 := by rw [inner_neg_left, inner_neg_right, neg_neg, huv]
  obtain ⟨γ, hγu, hγv, hγℓ⟩ := AlgAut.exists_map_cayleyTriple hu hv huv hℓ hℓ_orth
    hnu hnv hnuv hℓ hℓ_orth'
  refine ⟨γ, hγu, hγv, ?_, hγℓ⟩
  rw [γ.map_imaginaryCross, hγu, hγv, imaginaryCross_neg_left, imaginaryCross_neg_right, neg_neg]

end Papers.arxiv_2606_08299

end
