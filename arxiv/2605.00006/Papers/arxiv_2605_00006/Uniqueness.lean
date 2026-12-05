module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs
public import Papers.arxiv_2605_00006.ModelI
public import Papers.arxiv_2605_00006.ModelIIAndIII

import Papers.arxiv_2605_00006.BlockEngine
import Papers.arxiv_2605_00006.SmallCircleOptimality

/-!
# Uniqueness up to Dihedral Symmetry in Divisible Spherical Quantization

This file formalizes Section 8.1 (`\label{prop:unique-dihedral}`,
`Revisioin2.tex`) of `arXiv:2605.00006`, proving:

- Geodesic invariance of the dihedral action `dihedralAct` on `S^2` and exact invariance of
  `discreteDistortion` under lattice rotations and reflections on one and two small circles
  (`discreteDistortion_dihedralAct_lattice`, `discreteDistortion_twoCircle_dihedralAct_lattice`).
- Optimality of every lattice dihedral image and exact uniqueness up to lattice rotation for
  optimal divisible codebooks in Model III (`modelIII_divisible_dihedral_optimal`,
  `modelIII_divisible_unique_up_to_rotation`) and Model I (`modelI_divisible_dihedral_optimal`,
  `modelI_divisible_unique_up_to_rotation`).
- Per-circle uniqueness up to independent lattice rotations in Model II for `φ₀ ∈ (π / 4, π / 2)`
  (`modelII_divisible_unique_per_circle`), global lattice-rotation uniqueness under antipodal
  symmetry (`modelII_divisible_antipodal_unique_up_to_rotation`, with optimality of every lattice
  dihedral image when `Even M` in `modelII_divisible_antipodal_dihedral_optimal`), and
  non-uniqueness up to global dihedral motion when antipodal symmetry is omitted and `2 ≤ M / k`
  (`modelII_divisible_independent_shift_optimal`).

All results are proved under standard Lean axioms without unfolding imported definitions.
-/

namespace Papers.arxiv_2605_00006

open scoped RealInnerProductSpace

noncomputable section

public section

/-! ### Dihedral Action and Lattice Invariance -/

/-- Dihedral isometry of `S²`: optional reflection across the `xz`-plane followed by rotation
around the `z`-axis by angle `α`. -/
def dihedralAct (b : Bool) (α : ℝ) (p : UnitSphere2) : UnitSphere2 :=
  if b then rotateZ α (reflectXZ p) else rotateZ α p

/-- Definitional equation for `dihedralAct`. -/
lemma dihedralAct_def (b : Bool) (α : ℝ) (p : UnitSphere2) :
    dihedralAct b α p = if b then rotateZ α (reflectXZ p) else rotateZ α p := by
  rfl

/-- Without reflection, `dihedralAct` is pure rotation around the `z`-axis. -/
@[simp]
theorem dihedralAct_false (α : ℝ) (p : UnitSphere2) :
    dihedralAct false α p = rotateZ α p := by
  rw [dihedralAct_def]; rfl

/-- With reflection, `dihedralAct` reflects across the `xz`-plane and rotates by `α`. -/
@[simp]
theorem dihedralAct_true (α : ℝ) (p : UnitSphere2) :
    dihedralAct true α p = rotateZ α (reflectXZ p) := by
  rw [dihedralAct_def]; rfl

/-- Action of `dihedralAct` on parametrized spherical coordinates. -/
@[simp]
theorem dihedralAct_spherePoint (b : Bool) (α φ θ : ℝ) :
    dihedralAct b α (spherePoint φ θ) = spherePoint φ (if b then -θ + α else θ + α) := by
  cases b <;> simp

/-- Every dihedral transformation `dihedralAct b α` is a geodesic isometry of `S²`. -/
theorem sphericalDist_dihedralAct (b : Bool) (α : ℝ) (p q : UnitSphere2) :
    Metric.sphericalDist (dihedralAct b α p) (dihedralAct b α q) = Metric.sphericalDist p q := by
  cases b
  · simp [sphericalDist_rotateZ]
  · simp [sphericalDist_rotateZ, sphericalDist_reflectXZ]

private lemma sphereSetDist_image_isometry {f : UnitSphere2 → UnitSphere2}
    (hf : ∀ p q, Metric.sphericalDist (f p) (f q) = Metric.sphericalDist p q)
    (Q : Finset UnitSphere2) (x : UnitSphere2) :
    Metric.sphereSetDist (Q.image f) (f x) = Metric.sphereSetDist Q x := by
  by_cases hQ : Q.Nonempty
  · have hQ' : (Q.image f).Nonempty := hQ.image f
    apply le_antisymm
    · obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ x
      rw [← hEq, ← hf x q]
      exact Metric.sphereSetDist_le (Finset.mem_image_of_mem f hq) (f x)
    · obtain ⟨q', hq', hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ' (f x)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
      rw [hf] at hEq
      rw [← hEq]
      exact Metric.sphereSetDist_le hq x
  · have hQ' : ¬ (Q.image f).Nonempty := fun h ↦ hQ (Finset.Nonempty.of_image h)
    rw [Metric.sphereSetDist_def, Metric.sphereSetDist_def,
      dite_eq_right_iff.mpr fun h ↦ absurd h hQ',
      dite_eq_right_iff.mpr fun h ↦ absurd h hQ]

private lemma discreteDistortion_image_of_isometry_perm {N : ℕ}
    {x : Fin N → UnitSphere2} {f : UnitSphere2 → UnitSphere2}
    (hf : ∀ p q, Metric.sphericalDist (f p) (f q) = Metric.sphericalDist p q)
    (e : Fin N ≃ Fin N) (hfe : ∀ k : Fin N, f (x k) = x (e k))
    (Q : Finset UnitSphere2) :
    discreteDistortion x (Q.image f) = discreteDistortion x Q := by
  rw [discreteDistortion_def, discreteDistortion_def]
  congr 1
  rw [← Equiv.sum_comp e (fun k : Fin N ↦ Metric.sphereSetDist (Q.image f) (x k) ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hfe k, sphereSetDist_image_isometry hf Q (x k)]

private def latticePerm (N : ℕ) (b : Bool) (s : ℤ) : Fin N ≃ Fin N where
  toFun k :=
    ⟨(((if b then -(k : ℤ) else (k : ℤ)) + s) % (N : ℤ)).toNat, by
      have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
      have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      have hnn := Int.emod_nonneg ((if b then -(k : ℤ) else (k : ℤ)) + s) hNpos.ne'
      have hlt := Int.emod_lt_of_pos ((if b then -(k : ℤ) else (k : ℤ)) + s) hNpos
      omega⟩
  invFun k :=
    ⟨(((if b then s - (k : ℤ) else (k : ℤ) - s)) % (N : ℤ)).toNat, by
      have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
      have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      have hnn := Int.emod_nonneg (if b then s - (k : ℤ) else (k : ℤ) - s) hNpos.ne'
      have hlt := Int.emod_lt_of_pos (if b then s - (k : ℤ) else (k : ℤ) - s) hNpos
      omega⟩
  left_inv k := by
    apply Fin.ext
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
    have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    cases b <;> dsimp only
    · have h1 : ((((k : ℤ) + s) % (N : ℤ)).toNat : ℤ) = ((k : ℤ) + s) % (N : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hNpos.ne')
      have hmod : (((((k : ℤ) + s) % (N : ℤ)).toNat : ℤ) - s) % (N : ℤ) = (k : ℤ) := by
        rw [h1, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k.is_lt)]
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg
        (((((k : ℤ) + s) % (N : ℤ)).toNat : ℤ) - s) hNpos.ne')
      exact_mod_cast h2.trans hmod
    · have h1 : (((-(k : ℤ) + s) % (N : ℤ)).toNat : ℤ) = (-(k : ℤ) + s) % (N : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hNpos.ne')
      have hmod : (s - (((-(k : ℤ) + s) % (N : ℤ)).toNat : ℤ)) % (N : ℤ) = (k : ℤ) := by
        rw [h1, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
          show s - (-(k : ℤ) + s) = (k : ℤ) by ring,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k.is_lt)]
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg
        (s - (((-(k : ℤ) + s) % (N : ℤ)).toNat : ℤ)) hNpos.ne')
      exact_mod_cast h2.trans hmod
  right_inv k := by
    apply Fin.ext
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
    have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    cases b <;> dsimp only
    · have h1 : ((((k : ℤ) - s) % (N : ℤ)).toNat : ℤ) = ((k : ℤ) - s) % (N : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hNpos.ne')
      have hmod : (((((k : ℤ) - s) % (N : ℤ)).toNat : ℤ) + s) % (N : ℤ) = (k : ℤ) := by
        rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k.is_lt)]
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg
        (((((k : ℤ) - s) % (N : ℤ)).toNat : ℤ) + s) hNpos.ne')
      exact_mod_cast h2.trans hmod
    · have h1 : (((s - (k : ℤ)) % (N : ℤ)).toNat : ℤ) = (s - (k : ℤ)) % (N : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hNpos.ne')
      have hmod : (-(((s - (k : ℤ)) % (N : ℤ)).toNat : ℤ) + s) % (N : ℤ) = (k : ℤ) := by
        rw [h1]
        have hsum : (-((s - (k : ℤ)) % (N : ℤ)) + s) =
            (k : ℤ) + (N : ℤ) * ((s - (k : ℤ)) / (N : ℤ)) := by
          have hdiv := Int.mul_ediv_add_emod (s - (k : ℤ)) (N : ℤ)
          linarith
        rw [hsum, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k.is_lt)]
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg
        (-(((s - (k : ℤ)) % (N : ℤ)).toNat : ℤ) + s) hNpos.ne')
      exact_mod_cast h2.trans hmod

private lemma dihedralAct_smallCircleSample (φ₀ : ℝ) (N : ℕ) (b : Bool) (s : ℤ) (k : Fin N) :
    dihedralAct b ((s : ℝ) * (2 * Real.pi / (N : ℝ))) (smallCircleSample φ₀ N k) =
      smallCircleSample φ₀ N (latticePerm N b s k) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  rw [smallCircleSample_def, smallCircleSample_def, dihedralAct_spherePoint]
  set z : ℤ := (if b then -(k : ℤ) else (k : ℤ)) + s
  have hval : ((latticePerm N b s k : ℕ) : ℤ) = z % (N : ℤ) := by
    dsimp only [latticePerm]
    exact Int.toNat_of_nonneg (Int.emod_nonneg z hNpos.ne')
  set q : ℤ := z / (N : ℤ)
  have hdiv : (z : ℝ) = ((latticePerm N b s k : ℕ) : ℝ) + (q : ℝ) * (N : ℝ) := by
    have hz : (N : ℤ) * q + ((latticePerm N b s k : ℕ) : ℤ) = z := by
      rw [hval]; exact Int.mul_ediv_add_emod z (N : ℤ)
    have hzR := congr_arg (Int.cast (R := ℝ)) hz
    push_cast at hzR
    linarith
  have hang :
      (if b then -(2 * Real.pi * (k : ℝ) / (N : ℝ)) + (s : ℝ) * (2 * Real.pi / (N : ℝ))
        else 2 * Real.pi * (k : ℝ) / (N : ℝ) + (s : ℝ) * (2 * Real.pi / (N : ℝ))) =
      2 * Real.pi * ((latticePerm N b s k : ℕ) : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) := by
    have hz_eq : (if b then -(2 * Real.pi * (k : ℝ) / (N : ℝ)) + (s : ℝ) * (2 * Real.pi / (N : ℝ))
        else 2 * Real.pi * (k : ℝ) / (N : ℝ) + (s : ℝ) * (2 * Real.pi / (N : ℝ))) =
        (z : ℝ) * (2 * Real.pi / (N : ℝ)) := by
      cases b <;> simp only [z, ↓reduceIte, Bool.false_eq_true, Int.cast_add, Int.cast_neg,
        Int.cast_natCast] <;> ring
    rw [hz_eq, hdiv]
    field_simp [hN0]
  rw [hang, spherePoint_add_int_mul_two_pi]

/-- Lattice dihedral invariance for `smallCircleSample`: every lattice rotation or reflection
`dihedralAct b (s · 2π / N)` preserves `discreteDistortion (smallCircleSample φ₀ N)`. -/
theorem discreteDistortion_dihedralAct_lattice (φ₀ : ℝ) (N : ℕ) (b : Bool) (s : ℤ)
    (Q : Finset UnitSphere2) :
    discreteDistortion (smallCircleSample φ₀ N)
        (Q.image (dihedralAct b ((s : ℝ) * (2 * Real.pi / (N : ℝ))))) =
      discreteDistortion (smallCircleSample φ₀ N) Q :=
  discreteDistortion_image_of_isometry_perm
    (sphericalDist_dihedralAct b _)
    (latticePerm N b s)
    (dihedralAct_smallCircleSample φ₀ N b s)
    Q

private def twoCircleLatticePerm (M : ℕ) (b : Bool) (s : ℤ) : Fin (2 * M) ≃ Fin (2 * M) where
  toFun k :=
    if h : (k : ℕ) < M then
      ⟨(latticePerm M b s ⟨k, h⟩ : ℕ), by omega⟩
    else
      ⟨M + (latticePerm M b s ⟨(k : ℕ) - M, by omega⟩ : ℕ), by omega⟩
  invFun k :=
    if h : (k : ℕ) < M then
      ⟨((latticePerm M b s).symm ⟨k, h⟩ : ℕ), by omega⟩
    else
      ⟨M + ((latticePerm M b s).symm ⟨(k : ℕ) - M, by omega⟩ : ℕ), by omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    by_cases h1 : (k : ℕ) < M
    · have h2 : (latticePerm M b s ⟨k, h1⟩ : ℕ) < M := (latticePerm M b s ⟨k, h1⟩).is_lt
      simp only [h1, h2, ↓reduceDIte, Fin.eta]
      exact congr_arg Fin.val ((latticePerm M b s).symm_apply_apply ⟨k, h1⟩)
    · have h2 : ¬ M + (latticePerm M b s ⟨(k : ℕ) - M, by omega⟩ : ℕ) < M := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      have := congr_arg Fin.val ((latticePerm M b s).symm_apply_apply ⟨(k : ℕ) - M, by omega⟩)
      dsimp at this; omega
  right_inv k := by
    apply Fin.ext
    dsimp only
    by_cases h1 : (k : ℕ) < M
    · have h2 : ((latticePerm M b s).symm ⟨k, h1⟩ : ℕ) < M :=
        ((latticePerm M b s).symm ⟨k, h1⟩).is_lt
      simp only [h1, h2, ↓reduceDIte, Fin.eta]
      exact congr_arg Fin.val ((latticePerm M b s).apply_symm_apply ⟨k, h1⟩)
    · have h2 : ¬ M + ((latticePerm M b s).symm ⟨(k : ℕ) - M, by omega⟩ : ℕ) < M := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      have := congr_arg Fin.val ((latticePerm M b s).apply_symm_apply ⟨(k : ℕ) - M, by omega⟩)
      dsimp at this; omega

private lemma twoCircleLatticePerm_lt {M : ℕ} {b : Bool} {s : ℤ} {k : Fin (2 * M)}
    (hk : (k : ℕ) < M) :
    (twoCircleLatticePerm M b s k : ℕ) = (latticePerm M b s ⟨k, hk⟩ : ℕ) := by
  simp [twoCircleLatticePerm, hk]

private lemma twoCircleLatticePerm_ge {M : ℕ} {b : Bool} {s : ℤ} {k : Fin (2 * M)}
    (hk : ¬ (k : ℕ) < M) :
    (twoCircleLatticePerm M b s k : ℕ) =
      M + (latticePerm M b s ⟨(k : ℕ) - M, by omega⟩ : ℕ) := by
  simp [twoCircleLatticePerm, hk]

/-- Lattice dihedral invariance for `twoCircleSample`: every lattice rotation or reflection
`dihedralAct b (s · 2π / M)` preserves `discreteDistortion (twoCircleSample φ₀ M)`. -/
theorem discreteDistortion_twoCircle_dihedralAct_lattice (φ₀ : ℝ) (M : ℕ) (b : Bool) (s : ℤ)
    (Q : Finset UnitSphere2) :
    discreteDistortion (twoCircleSample φ₀ M)
        (Q.image (dihedralAct b ((s : ℝ) * (2 * Real.pi / (M : ℝ))))) =
      discreteDistortion (twoCircleSample φ₀ M) Q := by
  refine discreteDistortion_image_of_isometry_perm (sphericalDist_dihedralAct b _)
    (twoCircleLatticePerm M b s) (fun k ↦ ?_) Q
  by_cases hk : (k : ℕ) < M
  · have h1 : twoCircleSample φ₀ M k = smallCircleSample φ₀ M ⟨k, hk⟩ := by
      rw [twoCircleSample_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h, smallCircleSample_def]
    have hlt' : (twoCircleLatticePerm M b s k : ℕ) < M := by
      rw [twoCircleLatticePerm_lt hk]
      exact (latticePerm M b s ⟨k, hk⟩).is_lt
    have h2 : twoCircleSample φ₀ M (twoCircleLatticePerm M b s k) =
        smallCircleSample φ₀ M (latticePerm M b s ⟨k, hk⟩) := by
      rw [twoCircleSample_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
        smallCircleSample_def, twoCircleLatticePerm_lt hk]
    rw [h1, h2, dihedralAct_smallCircleSample]
  · have h1 : twoCircleSample φ₀ M k = smallCircleSample (-φ₀) M ⟨(k : ℕ) - M, by omega⟩ := by
      rw [twoCircleSample_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk, smallCircleSample_def]
    have hge' : ¬ (twoCircleLatticePerm M b s k : ℕ) < M := by
      rw [twoCircleLatticePerm_ge hk]; omega
    have h2 : twoCircleSample φ₀ M (twoCircleLatticePerm M b s k) =
        smallCircleSample (-φ₀) M (latticePerm M b s ⟨(k : ℕ) - M, by omega⟩) := by
      rw [twoCircleSample_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge',
        smallCircleSample_def, twoCircleLatticePerm_ge hk, Nat.add_sub_cancel_left]
    rw [h1, h2, dihedralAct_smallCircleSample]

/-! ### Models III and I: Divisible Uniqueness and Dihedral Orbit Optimality -/

private lemma smallCircleRegularCodebook_image_rotateZ (φ₀ : ℝ) (N n : ℕ) (α : ℝ) :
    (smallCircleRegularCodebook φ₀ N n 0).image (rotateZ α) =
      smallCircleRegularCodebook φ₀ N n α := by
  ext p
  rw [Finset.mem_image, mem_smallCircleRegularCodebook]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hq
    exact ⟨i, by rw [rotateZ_spherePoint]; congr 1; ring⟩
  · rintro ⟨i, rfl⟩
    refine ⟨spherePoint φ₀
        (0 + ((i : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (N : ℝ))),
      mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩, ?_⟩
    rw [rotateZ_spherePoint]; congr 1; ring

private lemma smallCircleBlockDist_strictConvex_on {φ₀ : ℝ} (h0 : 0 ≤ φ₀)
    (hπ : φ₀ < Real.pi / 2) (N : ℕ) :
    IsStrictlyDiscreteConvexOn (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))) N := by
  rw [isStrictlyDiscreteConvexOn_def]
  intro s hs1 hsN
  exact smallCircleBlockDist_strict_discrete_convex h0 hπ hs1 hsN

private lemma cyclicBlock_equal_size_partition_starts {N r m : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hrm : r * m = N) (start : Fin r → ℕ)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      Disjoint (cyclicBlock N (start i) m hN) (cyclicBlock N (start j) m hN)) :
    let s₀ : ℕ := start ⟨0, by omega⟩ % N
    ∀ a : ℕ, ∃ i : Fin r, start i % N = (s₀ + a * m) % N := by
  intro s₀
  have hmN : m ≤ N := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ r * m := Nat.mul_le_mul_right m hr
      _ = N := hrm
  have hcover :
      Finset.univ.biUnion (fun i : Fin r ↦ cyclicBlock N (start i) m hN) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ ↦ card_cyclicBlock hN hmN]
    simp [hrm]
  intro a
  induction a with
  | zero =>
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [s₀]
  | succ a ih =>
    obtain ⟨i, hi⟩ := ih
    let x : Fin N := ⟨(s₀ + (a + 1) * m) % N, Nat.mod_lt _ hN⟩
    have hx_mem : x ∈ Finset.univ.biUnion (fun j : Fin r ↦ cyclicBlock N (start j) m hN) := by
      rw [hcover]; exact Finset.mem_univ x
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx_mem
    obtain ⟨t, ht, htx⟩ := mem_cyclicBlock.mp hxj
    have hmod_x : (start j + t) % N = (start i + m) % N := by
      calc (start j + t) % N
          = (s₀ + (a + 1) * m) % N := htx
        _ = (s₀ + a * m + m) % N := by congr 1; ring
        _ = ((s₀ + a * m) % N + m % N) % N := Nat.add_mod _ _ _
        _ = (start i % N + m % N) % N := by rw [hi]
        _ = (start i + m) % N := (Nat.add_mod _ _ _).symm
    have ht0 : t = 0 := by
      by_contra htne
      have ht1 : 1 ≤ t := by omega
      have hpred : (start j + (t - 1)) % N = (start i + (m - 1)) % N := by
        have hmeq : (start j + (t - 1)) + 1 ≡ (start i + (m - 1)) + 1 [MOD N] := by
          change ((start j + (t - 1)) + 1) % N = ((start i + (m - 1)) + 1) % N
          have h1 : start j + (t - 1) + 1 = start j + t := by omega
          have h2 : start i + (m - 1) + 1 = start i + m := by omega
          rw [h1, h2, hmod_x]
        exact Nat.ModEq.add_right_cancel' 1 hmeq
      let y : Fin N := ⟨(start j + (t - 1)) % N, Nat.mod_lt _ hN⟩
      have hyj : y ∈ cyclicBlock N (start j) m hN :=
        mem_cyclicBlock.mpr ⟨t - 1, by omega, rfl⟩
      have hyi : y ∈ cyclicBlock N (start i) m hN :=
        mem_cyclicBlock.mpr ⟨m - 1, by omega, hpred.symm⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj i j hne) hyi hyj
      subst hij
      have htm : t ≡ m [MOD N] := Nat.ModEq.add_left_cancel' (start i) hmod_x
      change t % N = m % N at htm
      rw [Nat.mod_eq_of_lt (by omega : t < N)] at htm
      rcases lt_or_eq_of_le hmN with hmlt | rfl
      · rw [Nat.mod_eq_of_lt hmlt] at htm; omega
      · rw [Nat.mod_self] at htm; omega
    refine ⟨j, ?_⟩
    simpa [ht0, x] using htx

/-- Every lattice dihedral image of the canonical regular `n`-point codebook on `smallCircle φ₀`
is optimal in the divisible case `n ∣ N`. -/
theorem modelIII_divisible_dihedral_optimal {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) (b : Bool) (s : ℤ) :
    let Q := (smallCircleRegularCodebook φ₀ N n 0).image
      (dihedralAct b ((s : ℝ) * (2 * Real.pi / (N : ℝ))))
    Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∧
      discreteDistortion (smallCircleSample φ₀ N) Q =
        constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n := by
  intro Q
  have hopt0 := modelIII_divisible_optimal_codebook h0 hπ hN hn hdvd 0
  simp only [Nat.cast_zero, zero_mul] at hopt0
  have hQ_ne : Q.Nonempty := hopt0.1.image _
  have hQ_card : Q.card = n := by
    rw [Finset.card_image_of_injective _ (fun p q hpq ↦ by
      have hd : Metric.sphericalDist p q = 0 := by
        rw [← sphericalDist_dihedralAct b ((s : ℝ) * (2 * Real.pi / (N : ℝ))), hpq,
          Metric.sphericalDist_self]
      exact (Metric.sphericalDist_eq_zero_iff p q).mp hd), hopt0.2.1]
  have hQ_sub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have hq_mem := hopt0.2.2.1 (Finset.mem_coe.mpr hq)
    rw [smallCircle_def] at hq_mem
    obtain ⟨θ, rfl⟩ := hq_mem
    rw [dihedralAct_spherePoint]
    exact spherePoint_mem_smallCircle φ₀ _
  refine ⟨hQ_ne, hQ_card, hQ_sub, ?_⟩
  rw [discreteDistortion_dihedralAct_lattice, hopt0.2.2.2]

private lemma padZero_sum_eq {r n : ℕ} (hrn : r ≤ n) (len : Fin r → ℕ)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : Fin n, f (if h : (i : ℕ) < r then len ⟨i, h⟩ else 0) = ∑ i : Fin r, f (len i) := by
  set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)
  have hsub : ∑ i : Fin n, f (if h : (i : ℕ) < r then len ⟨i, h⟩ else 0) =
      ∑ i ∈ s, f (if h : (i : ℕ) < r then len ⟨i, h⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi, hf0]
  rw [hsub]
  symm
  exact Finset.sum_nbij (fun i : Fin r ↦ ⟨i, by omega⟩)
    (fun i _ ↦ by simp [s, i.is_lt])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
    (fun i _ ↦ by simp [i.is_lt])

/-- Uniqueness up to lattice rotation for Model III: in the
divisible case `n ∣ N`, every optimal circle-constrained codebook `Q ⊆ smallCircle φ₀` of size
`≤ n` is a lattice-step rotation of `smallCircleRegularCodebook φ₀ N n 0`. -/
theorem modelIII_divisible_unique_up_to_rotation {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ n)
    (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀)
    (hopt : discreteDistortion (smallCircleSample φ₀ N) Q =
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n) :
    ∃ s : ℤ,
      Q = (smallCircleRegularCodebook φ₀ N n 0).image
        (rotateZ ((s : ℝ) * (2 * Real.pi / (N : ℝ)))) := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩).ne'
  set m : ℕ := N / n
  have hnm : n * m = N := Nat.mul_div_cancel' hdvd
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hN0 hdvd) (by omega)
  obtain ⟨r, start, len, θ, hr1, hr_card, hlen1, hlen_sum, hdisj, _, hθ_mem, hdist⟩ :=
    exists_cyclicBlock_partition_discreteDistortion h0 hπ hN0 hQ hsub
  have hrn : r ≤ n := le_trans hr_card hcard
  have hopt_val : discreteDistortion (smallCircleSample φ₀ N) Q =
      ((n : ℝ) / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) m :=
    hopt.trans (modelIII_divisible_exact h0 hπ hN hn hdvd)
  have htot :
      ∑ i : Fin r, ∑ j : Fin (len i),
        sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 =
        (n : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) m := by
    set s := ∑ i : Fin r, ∑ j : Fin (len i),
      sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2
    have heq : (1 / (N : ℝ)) * s =
        ((n : ℝ) / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) m :=
      hdist.symm.trans hopt_val
    have hmul := congr_arg (fun t : ℝ ↦ (N : ℝ) * t) heq
    field_simp [hNpos.ne'] at hmul
    exact hmul
  let S : ℕ → ℝ := smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))
  let b : Fin n → ℕ := fun i ↦ if h : (i : ℕ) < r then len ⟨i, h⟩ else 0
  have hb_sum : ∑ i : Fin n, b i = N := by
    have hR := padZero_sum_eq hrn len (fun x : ℕ ↦ (x : ℝ)) Nat.cast_zero
    simp only [← Nat.cast_sum] at hR
    have hnat : ∑ i : Fin n, b i = ∑ i : Fin r, len i := by exact_mod_cast hR
    exact hnat.trans hlen_sum
  have hpad : ∑ i : Fin n, S (b i) = ∑ i : Fin r, S (len i) :=
    padZero_sum_eq hrn len S (smallCircleBlockDist_zero _ _)
  have hconv := smallCircleBlockDist_strictConvex_on h0 hπ N
  have hsmooth := smoothing_min_sum_dvd hn hdvd hconv b hb_sum
  have hmid_each : ∀ i : Fin r, S (len i) ≤
      ∑ j : Fin (len i),
        sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := fun i ↦ by
    have hlenN : len i ≤ N := by
      rw [← hlen_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hle := smallCircle_midpoint_le h0 hπ (hlen1 i) hlenN
      (2 * Real.pi * (start i : ℝ) / (N : ℝ)) (θ i)
    exact hle.trans_eq (Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring)
  have hmid_sum : ∑ i : Fin r, S (len i) ≤
      ∑ i : Fin r, ∑ j : Fin (len i),
        sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hmid_each i
  have hsmooth_eq : ∑ i : Fin n, S (b i) = (n : ℝ) * S m :=
    le_antisymm (by linarith [hpad, hmid_sum, htot]) hsmooth
  have hb_eq : ∀ i : Fin n, b i = m :=
    (smoothing_eq_iff_dvd hn hdvd hconv hb_sum).mp hsmooth_eq
  have hr_eq : r = n := by
    by_contra hne
    have hlt : r < n := lt_of_le_of_ne hrn hne
    have h0' : b ⟨r, hlt⟩ = 0 := by simp [b]
    have hm' := hb_eq ⟨r, hlt⟩
    omega
  have hlen_eq : ∀ i : Fin r, len i = m := fun i ↦ by
    have hbi := hb_eq ⟨i, by omega⟩
    simpa [b, i.is_lt] using hbi
  have hmid_eq : ∀ i : Fin r,
      ∑ j : Fin (len i),
        sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 =
        S (len i) := by
    have hsum_eq : ∑ i : Fin r, S (len i) =
        ∑ i : Fin r, ∑ j : Fin (len i),
          sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := by
      linarith [hpad, hsmooth_eq, htot]
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hmid_each j).mp hsum_eq i
      (Finset.mem_univ i)).symm
  by_cases hn1 : n = 1
  · subst hn1
    have hr1' : r = 1 := hr_eq
    have hmN : m = N := by simp [m]
    let i0 : Fin r := ⟨0, by omega⟩
    have hlen0 : len i0 = N := (hlen_eq i0).trans hmN
    have hsum0 : ∑ j : Fin N,
        sigma φ₀ (2 * Real.pi * (start i0 : ℝ) / (N : ℝ) +
          (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ i0) ^ 2 =
        smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) N := by
      have h0eq := hmid_eq i0
      rw [hlen0] at h0eq
      exact (Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring).trans h0eq
    obtain ⟨k, hk⟩ := (smallCircle_midpoint_eq_iff_full h0 hπ hN _ _).mp hsum0
    refine ⟨(start i0 : ℤ) + k, ?_⟩
    rw [smallCircleRegularCodebook_image_rotateZ]
    have hQ_sub_eq : smallCircleRegularCodebook φ₀ N 1
        ((((start i0 : ℤ) + k : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ))) ⊆ Q := by
      intro p hp
      obtain ⟨j, rfl⟩ := mem_smallCircleRegularCodebook.mp hp
      have hj0 : (j : ℕ) = 0 := by omega
      have hθ_eq :
          (((start i0 : ℤ) + k : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) +
            ((j : ℝ) * ((N / 1 : ℕ) : ℝ) + (((N / 1 : ℕ) : ℝ) - 1) / 2) *
              (2 * Real.pi / (N : ℝ)) = θ i0 := by
        simp only [hj0, Nat.cast_zero, zero_mul, zero_add, Nat.div_one, Int.cast_add,
          Int.cast_natCast]
        have hstep : 2 * Real.pi * (start i0 : ℝ) / (N : ℝ) =
            (start i0 : ℝ) * (2 * Real.pi / (N : ℝ)) := by ring
        linarith
      rw [hθ_eq]
      exact hθ_mem i0
    have hcard_reg : (smallCircleRegularCodebook φ₀ N 1
        ((((start i0 : ℤ) + k : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)))).card = 1 :=
      smallCircleRegularCodebook_card hcos hN le_rfl (one_dvd N) _
    exact (Finset.eq_of_subset_of_card_le hQ_sub_eq (by omega)).symm
  · have hn2 : 2 ≤ n := by omega
    have hm_lt : m < N := by
      have : 2 * m ≤ n * m := Nat.mul_le_mul_right m hn2
      omega
    have hθ_pt : ∀ i : Fin r,
        spherePoint φ₀ (θ i) =
          spherePoint φ₀ (((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))) := by
      intro i
      have hsumi : ∑ j : Fin m,
          sigma φ₀ (2 * Real.pi * (start i : ℝ) / (N : ℝ) +
            (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ i) ^ 2 =
          smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) m := by
        have hieq := hmid_eq i
        rw [hlen_eq i] at hieq
        exact (Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring).trans hieq
      obtain ⟨k, hk⟩ := (smallCircle_midpoint_eq_iff h0 hπ hm1 hm_lt _ _).mp hsumi
      have hθ_eq : θ i =
          ((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) +
            (k : ℝ) * (2 * Real.pi) := by
        have hstep : 2 * Real.pi * (start i : ℝ) / (N : ℝ) +
            ((m : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)) =
            ((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) := by ring
        linarith
      rw [hθ_eq, spherePoint_add_int_mul_two_pi]
    have hdisj_m : ∀ i j : Fin r, i ≠ j →
        Disjoint (cyclicBlock N (start i) m hN0) (cyclicBlock N (start j) m hN0) := fun i j hij ↦ by
      have hi := hdisj i j hij
      rwa [hlen_eq i, hlen_eq j] at hi
    have hrm : r * m = N := by rw [hr_eq, hnm]
    have hstarts := cyclicBlock_equal_size_partition_starts hN0 hr1 hm1 hrm start hdisj_m
    set s₀ : ℕ := start ⟨0, by omega⟩ % N
    refine ⟨(s₀ : ℤ), ?_⟩
    rw [smallCircleRegularCodebook_image_rotateZ]
    have hreg_sub :
        smallCircleRegularCodebook φ₀ N n (((s₀ : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ))) ⊆ Q := by
      intro p hp
      obtain ⟨a, rfl⟩ := mem_smallCircleRegularCodebook.mp hp
      obtain ⟨i, hi⟩ := hstarts (a : ℕ)
      have hdiv_int : ((N : ℤ)) ∣ ((s₀ + (a : ℕ) * m : ℕ) : ℤ) - (start i : ℤ) := by
        have hmodZ : (((s₀ + (a : ℕ) * m : ℕ) : ℤ) % (N : ℤ)) = ((start i : ℤ) % (N : ℤ)) := by
          exact_mod_cast hi.symm
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmodZ, sub_self, Int.zero_emod])
      obtain ⟨q, hq⟩ := hdiv_int
      have hqR : ((s₀ : ℝ) + (a : ℝ) * (m : ℝ)) = (start i : ℝ) + (q : ℝ) * (N : ℝ) := by
        have h1 := congr_arg (Int.cast (R := ℝ)) hq
        push_cast at h1
        linarith
      have hpt_eq :
          spherePoint φ₀
            (((s₀ : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) +
              ((a : ℝ) * (m : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))) =
          spherePoint φ₀ (((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))) := by
        have hang :
            ((s₀ : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) +
              ((a : ℝ) * (m : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) =
            ((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) +
              (q : ℝ) * (2 * Real.pi) := by
          simp only [Int.cast_natCast]
          have h2 : ((s₀ : ℝ) + (a : ℝ) * (m : ℝ)) * (2 * Real.pi / (N : ℝ)) =
              (start i : ℝ) * (2 * Real.pi / (N : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
            rw [hqR]; field_simp [hNpos.ne']
          linarith
        rw [hang, spherePoint_add_int_mul_two_pi]
      rw [hpt_eq, ← hθ_pt i]
      exact hθ_mem i
    have hcard_reg :
        (smallCircleRegularCodebook φ₀ N n (((s₀ : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)))).card = n :=
      smallCircleRegularCodebook_card hcos hN hn hdvd _
    exact (Finset.eq_of_subset_of_card_le hreg_sub (by omega)).symm

private lemma smallCircleRegularCodebook_zero_eq_equator {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) (θ₀ : ℝ) :
    smallCircleRegularCodebook 0 N n θ₀ =
      equatorRegularCodebook n (θ₀ + (((N / n : ℕ) : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm : (n : ℝ) * ((N / n : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  ext p
  rw [mem_smallCircleRegularCodebook, mem_equatorRegularCodebook]
  refine exists_congr fun i ↦ ?_
  have hang :
      θ₀ + ((i : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
        (2 * Real.pi / (N : ℝ)) =
      (θ₀ + (((N / n : ℕ) : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ))) +
        2 * Real.pi * (i : ℝ) / (n : ℝ) := by
    have hstep : (i : ℝ) * ((N / n : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ)) =
        2 * Real.pi * (i : ℝ) / (n : ℝ) := by
      rw [← hnm]
      have hm0 : ((N / n : ℕ) : ℝ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hnm; exact hN0 hnm.symm
      field_simp [hn0, hm0]
    linarith
  rw [hang]

/-- Every lattice dihedral image of the canonical regular `n`-point midpoint codebook on the
equator is optimal in the divisible case `n ∣ N` of Model I. -/
theorem modelI_divisible_dihedral_optimal {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N)
    (b : Bool) (s : ℤ) :
    let θ₀ : ℝ := (((N / n : ℕ) : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ))
    let Q := (equatorRegularCodebook n θ₀).image
      (dihedralAct b ((s : ℝ) * (2 * Real.pi / (N : ℝ))))
    Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ equator ∧
      discreteDistortion (equatorSample N) Q =
        constrainedQuantError equator (equatorSample N) n := by
  intro θ₀ Q
  have hs : equatorSample N = smallCircleSample 0 N :=
    funext fun k ↦ by rw [equatorSample_def, smallCircleSample_def]
  have hreg : equatorRegularCodebook n θ₀ = smallCircleRegularCodebook 0 N n 0 := by
    rw [smallCircleRegularCodebook_zero_eq_equator hN hn hdvd 0, zero_add]
  have hQeq : Q = (smallCircleRegularCodebook 0 N n 0).image
      (dihedralAct b ((s : ℝ) * (2 * Real.pi / (N : ℝ)))) := by
    simp only [Q, hreg]
  have hopt := modelIII_divisible_dihedral_optimal le_rfl Real.pi_div_two_pos hN hn hdvd b s
  rw [← hQeq, ← equator_def, ← hs] at hopt
  exact hopt

/-- Uniqueness up to lattice rotation for Model I: in the
divisible case `n ∣ N`, every optimal equatorial codebook of size `≤ n` is a lattice-step
rotation of the canonical `n`-point midpoint codebook on the equator. -/
theorem modelI_divisible_unique_up_to_rotation {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ n)
    (hsub : (↑Q : Set UnitSphere2) ⊆ equator)
    (hopt : discreteDistortion (equatorSample N) Q =
      constrainedQuantError equator (equatorSample N) n) :
    ∃ s : ℤ,
      Q = equatorRegularCodebook n
        (((s : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))) := by
  have hs : equatorSample N = smallCircleSample 0 N :=
    funext fun k ↦ by rw [equatorSample_def, smallCircleSample_def]
  rw [equator_def] at hsub hopt
  rw [hs] at hopt
  obtain ⟨s, hsQ⟩ := modelIII_divisible_unique_up_to_rotation
    le_rfl Real.pi_div_two_pos hN hn hdvd hQ hcard hsub hopt
  refine ⟨s, ?_⟩
  rw [hsQ, smallCircleRegularCodebook_image_rotateZ,
    smallCircleRegularCodebook_zero_eq_equator hN hn hdvd]
  congr 1
  ring

/-! ### Model II: Per-Circle, Antipodal, and Independent-Shift Uniqueness Results -/

private lemma smallCircle_disjoint_neg {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    Disjoint (smallCircle φ₀) (smallCircle (-φ₀)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [smallCircle_def] at hp1 hp2
  obtain ⟨θ₁, rfl⟩ := hp1
  obtain ⟨θ₂, h2⟩ := hp2
  have hz : Real.sin (-φ₀) = Real.sin φ₀ := by
    have := congr_arg (fun q : UnitSphere2 ↦ (q : EuclideanSpace ℝ (Fin 3)) 2) h2
    simpa using this
  rw [Real.sin_neg] at hz
  have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  linarith

private lemma single_circle_twoCircle_dist_ge {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {M : ℕ} (hM : 1 ≤ M) {Q : Finset UnitSphere2} (hQ : Q.Nonempty)
    (hsingle : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∨
      (↑Q : Set UnitSphere2) ⊆ smallCircle (-φ₀)) :
    2 * φ₀ ^ 2 ≤ discreteDistortion (twoCircleSample φ₀ M) Q := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [discreteDistortion_def]
  have hsum_ge : (M : ℝ) * (2 * φ₀) ^ 2 ≤
      ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 := by
    rcases hsingle with hnorth | hsouth
    · let f : Fin M → Fin (2 * M) := fun j ↦ ⟨M + (j : ℕ), by omega⟩
      have hfinj : Function.Injective f := fun a b h ↦
        Fin.ext (by have := congr_arg Fin.val h; dsimp [f] at this; omega)
      calc (M : ℝ) * (2 * φ₀) ^ 2
          = ∑ _j : Fin M, (2 * φ₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin M, Metric.sphereSetDist Q (twoCircleSample φ₀ M (f j)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have htw : twoCircleSample φ₀ M (f j) =
                spherePoint (-φ₀) (2 * Real.pi * (j : ℝ) / (M : ℝ)) := by
              rw [twoCircleSample_def,
                ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [f]; omega)]
              simp [f]
            rw [htw]
            obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ
              (spherePoint (-φ₀) (2 * Real.pi * (j : ℝ) / (M : ℝ)))
            have hq' := hnorth (Finset.mem_coe.mpr hq)
            rw [smallCircle_def] at hq'; obtain ⟨θ₂, rfl⟩ := hq'
            have hd : 2 * φ₀ ≤ Metric.sphereSetDist Q
                (spherePoint (-φ₀) (2 * Real.pi * (j : ℝ) / (M : ℝ))) := by
              rw [← hEq, Metric.sphericalDist_comm]
              exact two_mul_le_sphericalDist_opp_lat h0 hπ _ _
            exact pow_le_pow_left₀ (by linarith) hd 2
        _ = ∑ k ∈ Finset.univ.image f,
              Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 := by
            rw [Finset.sum_image fun a _ b _ h ↦ hfinj h]
        _ ≤ ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    · let f : Fin M → Fin (2 * M) := fun j ↦ ⟨(j : ℕ), by omega⟩
      have hfinj : Function.Injective f := fun a b h ↦
        Fin.ext (by simpa [f] using congr_arg Fin.val h)
      calc (M : ℝ) * (2 * φ₀) ^ 2
          = ∑ _j : Fin M, (2 * φ₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin M, Metric.sphereSetDist Q (twoCircleSample φ₀ M (f j)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have htw : twoCircleSample φ₀ M (f j) =
                spherePoint φ₀ (2 * Real.pi * (j : ℝ) / (M : ℝ)) := by
              rw [twoCircleSample_def, ite_eq_left_iff.mpr fun h ↦ absurd j.is_lt h]
            rw [htw]
            obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ
              (spherePoint φ₀ (2 * Real.pi * (j : ℝ) / (M : ℝ)))
            have hq' := hsouth (Finset.mem_coe.mpr hq)
            rw [smallCircle_def] at hq'; obtain ⟨θ₂, rfl⟩ := hq'
            have hd : 2 * φ₀ ≤ Metric.sphereSetDist Q
                (spherePoint φ₀ (2 * Real.pi * (j : ℝ) / (M : ℝ))) := by
              rw [← hEq]
              exact two_mul_le_sphericalDist_opp_lat h0 hπ _ _
            exact pow_le_pow_left₀ (by linarith) hd 2
        _ = ∑ k ∈ Finset.univ.image f,
              Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 := by
            rw [Finset.sum_image fun a _ b _ h ↦ hfinj h]
        _ ≤ ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hdiv := mul_le_mul_of_nonneg_left hsum_ge
    (by positivity : (0 : ℝ) ≤ 1 / ((2 * M : ℕ) : ℝ))
  have hlhs : (1 / ((2 * M : ℕ) : ℝ)) * ((M : ℝ) * (2 * φ₀) ^ 2) = 2 * φ₀ ^ 2 := by
    push_cast; field_simp [hMpos.ne']
  linarith

private lemma modelII_opt_lt_two_mul_sq {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) <
      2 * φ₀ ^ 2 := by
  have h0 : 0 ≤ φ₀ := by linarith [Real.pi_pos]
  let b : Fin k → ℕ := fun i ↦ if (i : ℕ) = 0 then M else 0
  have hb_sum : ∑ i : Fin k, b i = M := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [b]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [b, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsmooth := smoothing_min_sum_dvd hk hdvd (smallCircleBlockDist_strictConvex_on h0 hhi M)
    b hb_sum
  have hb_cost :
      ∑ i : Fin k, smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b i) =
        smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [b]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [b, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hb_cost] at hsmooth
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle1 : ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) ≤
      (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    have := mul_le_mul_of_nonneg_left hsmooth (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    linarith [show (1 / (M : ℝ)) * ((k : ℝ) *
        smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k)) =
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) by ring]
  have hle2 := smallCircleBlockDist_full_avg_le h0 hhi hM
  have hlt3 : (1 / 2) * (Real.pi - 2 * φ₀) ^ 2 < 2 * φ₀ ^ 2 := by nlinarith [Real.pi_pos]
  linarith

private lemma discreteDistortion_neg_lat_reflectXY (φ₀ : ℝ) (M : ℕ) (Q : Finset UnitSphere2) :
    discreteDistortion (smallCircleSample (-φ₀) M) Q =
      discreteDistortion (smallCircleSample φ₀ M) (Q.image reflectXY) := by
  rw [discreteDistortion_def, discreteDistortion_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : reflectXY (smallCircleSample (-φ₀) M k) = smallCircleSample φ₀ M k := by
    rw [smallCircleSample_def, smallCircleSample_def, reflectXY_spherePoint, neg_neg]
  rw [← hs, sphereSetDist_image_isometry sphericalDist_reflectXY Q]

private lemma smallCircleRegularCodebook_image_reflectXY (φ₀ : ℝ) (N n : ℕ) (θ₀ : ℝ) :
    (smallCircleRegularCodebook φ₀ N n θ₀).image reflectXY =
      smallCircleRegularCodebook (-φ₀) N n θ₀ := by
  ext p
  rw [Finset.mem_image, mem_smallCircleRegularCodebook]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hq
    exact ⟨i, (reflectXY_spherePoint φ₀ _).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩, reflectXY_spherePoint φ₀ _⟩

/-- Per-circle uniqueness up to independent lattice rotations for Model II
(`\label{prop:unique-dihedral}`, repaired for `φ₀ ∈ (π / 4, π / 2)`): every optimal
circle-constrained codebook of size `≤ 2k` splits into an optimal regular `k`-point codebook
on each of the two circles `±φ₀`, each unique up to an independent lattice rotation. -/
theorem modelII_divisible_unique_per_circle {φ₀ : ℝ}
    (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ 2 * k)
    (hsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀)
    (hopt : discreteDistortion (twoCircleSample φ₀ M) Q =
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k)) :
    ∃ s₁ s₂ : ℤ,
      Q = (smallCircleRegularCodebook φ₀ M k 0).image
            (rotateZ ((s₁ : ℝ) * (2 * Real.pi / (M : ℝ)))) ∪
          (smallCircleRegularCodebook (-φ₀) M k 0).image
            (rotateZ ((s₂ : ℝ) * (2 * Real.pi / (M : ℝ)))) := by
  classical
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hM0 : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  set Qp : Finset UnitSphere2 := Q.filter (fun q ↦ q ∈ smallCircle φ₀)
  set Qm : Finset UnitSphere2 := Q.filter (fun q ↦ q ∈ smallCircle (-φ₀))
  have hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀ := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀) := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have hQ_union : Q = Qp ∪ Qm := by
    ext q
    simp only [Qp, Qm, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hmem := hsub (Finset.mem_coe.mpr hq)
      rw [twoSmallCircles_def] at hmem
      rcases hmem with h1 | h2
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h2⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj_pm : Disjoint Qp Qm := by
    rw [Finset.disjoint_left]
    intro q hqp hqm
    exact Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
      (hQp_sub (Finset.mem_coe.mpr hqp)) (hQm_sub (Finset.mem_coe.mpr hqm))
  have hcard_sum : Qp.card + Qm.card ≤ 2 * k := by
    have : Q.card = Qp.card + Qm.card := by
      rw [hQ_union, Finset.card_union_of_disjoint hdisj_pm]
    omega
  have hopt_val : discreteDistortion (twoCircleSample φ₀ M) Q =
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) :=
    hopt.trans (modelII_divisible_exact hlo hhi hM hk hdvd)
  have hopt_lt := modelII_opt_lt_two_mul_sq hlo hhi hM hk hdvd
  have hQp_ne : Qp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hQ_eq : Q = Qm := by rw [hQ_union, hemp, Finset.empty_union]
    have hge := single_circle_twoCircle_dist_ge h0.le hhi.le hM hQ
      (Or.inr (hQ_eq ▸ hQm_sub))
    linarith
  have hQm_ne : Qm.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hQ_eq : Q = Qp := by rw [hQ_union, hemp, Finset.union_empty]
    have hge := single_circle_twoCircle_dist_ge h0.le hhi.le hM hQ
      (Or.inl (hQ_eq ▸ hQp_sub))
    linarith
  have hQ_mem : ∀ q, q ∈ Q ↔ q ∈ Qp ∨ q ∈ Qm := fun q ↦ by
    rw [hQ_union, Finset.mem_union]
  have hsplit := (modelII_no_cross_circle_of_gt_pi_div_four hlo hhi (Q := Q) hQp_sub hQm_sub
    hQ_mem hQp_ne hQm_ne).2.2 M
  set Qm' : Finset UnitSphere2 := Qm.image reflectXY
  have hQm'_ne : Qm'.Nonempty := hQm_ne.image _
  have hQm'_card : Qm'.card = Qm.card :=
    Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congr_arg reflectXY h; rwa [reflectXY_reflectXY, reflectXY_reflectXY] at this)
  have hQm'_sub : (↑Qm' : Set UnitSphere2) ⊆ smallCircle φ₀ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have hq' := hQm_sub (Finset.mem_coe.mpr hq)
    rw [smallCircle_def] at hq'; obtain ⟨θ, rfl⟩ := hq'
    rw [reflectXY_spherePoint, neg_neg]
    exact spherePoint_mem_smallCircle φ₀ θ
  rw [discreteDistortion_neg_lat_reflectXY] at hsplit
  obtain ⟨r₁, start₁, len₁, θ₁, _, hr₁_card, hlen₁_pos, hlen₁_sum, _, _, _, hdist₁⟩ :=
    exists_cyclicBlock_partition_discreteDistortion h0.le hhi hM0 hQp_ne hQp_sub
  obtain ⟨r₂, start₂, len₂, θ₂, _, hr₂_card, hlen₂_pos, hlen₂_sum, _, _, _, hdist₂⟩ :=
    exists_cyclicBlock_partition_discreteDistortion h0.le hhi hM0 hQm'_ne hQm'_sub
  let S : ℕ → ℝ := smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ))
  have hS_conv := smallCircleBlockDist_strictConvex_on h0.le hhi M
  have hge₁ : (1 / (M : ℝ)) * ∑ i : Fin r₁, S (len₁ i) ≤
      discreteDistortion (smallCircleSample φ₀ M) Qp := by
    rw [hdist₁]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hleM : len₁ i ≤ M := by
      rw [← hlen₁_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    refine (smallCircle_midpoint_le h0.le hhi (hlen₁_pos i) hleM
      (2 * Real.pi * (start₁ i : ℝ) / (M : ℝ)) (θ₁ i)).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  have hge₂ : (1 / (M : ℝ)) * ∑ j : Fin r₂, S (len₂ j) ≤
      discreteDistortion (smallCircleSample φ₀ M) Qm' := by
    rw [hdist₂]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hleM : len₂ i ≤ M := by
      rw [← hlen₂_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    refine (smallCircle_midpoint_le h0.le hhi (hlen₂_pos i) hleM
      (2 * Real.pi * (start₂ i : ℝ) / (M : ℝ)) (θ₂ i)).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  have hr_sum : r₁ + r₂ ≤ 2 * k := by omega
  have htwo_min := smoothing_two_circle_min hk hdvd hr_sum hS_conv
    (smallCircleBlockDist_zero _ _) len₁ hlen₁_sum len₂ hlen₂_sum
  have hsum_le : ∑ i : Fin r₁, S (len₁ i) + ∑ j : Fin r₂, S (len₂ j) ≤
      2 * (k : ℝ) * S (M / k) := by
    have havg : (1 / (M : ℝ)) * (∑ i : Fin r₁, S (len₁ i) + ∑ j : Fin r₂, S (len₂ j)) ≤
        2 * (((k : ℝ) / (M : ℝ)) * S (M / k)) := by
      linarith [hge₁, hge₂, hsplit, hopt_val]
    have hmul := mul_le_mul_of_nonneg_left havg hMpos.le
    have hlhs : (M : ℝ) * ((1 / (M : ℝ)) *
        (∑ i : Fin r₁, S (len₁ i) + ∑ j : Fin r₂, S (len₂ j))) =
        ∑ i : Fin r₁, S (len₁ i) + ∑ j : Fin r₂, S (len₂ j) := by
      field_simp [hMpos.ne']
    have hrhs : (M : ℝ) * (2 * (((k : ℝ) / (M : ℝ)) * S (M / k))) =
        2 * (k : ℝ) * S (M / k) := by
      field_simp [hMpos.ne']
    linarith
  have htwo_eq : ∑ i : Fin r₁, S (len₁ i) + ∑ j : Fin r₂, S (len₂ j) =
      2 * (k : ℝ) * S (M / k) := le_antisymm hsum_le htwo_min
  obtain ⟨hr₁_eq, hr₂_eq, _, _⟩ :=
    (smoothing_two_circle_eq_iff hM hk hdvd hr_sum hS_conv
      (smallCircleBlockDist_zero _ _) hlen₁_sum hlen₂_sum).mp htwo_eq
  have hQp_card : Qp.card = k := by omega
  have hQm'_card_eq : Qm'.card = k := by omega
  have hQp_ge : constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ M) k ≤
      discreteDistortion (smallCircleSample φ₀ M) Qp :=
    constrainedQuantError_le hQp_ne hQp_card.le hQp_sub
  have hQm'_ge : constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ M) k ≤
      discreteDistortion (smallCircleSample φ₀ M) Qm' :=
    constrainedQuantError_le hQm'_ne hQm'_card_eq.le hQm'_sub
  have herr := modelIII_divisible_exact h0.le hhi hM hk hdvd
  have hQp_opt : discreteDistortion (smallCircleSample φ₀ M) Qp =
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ M) k := by
    linarith [hQp_ge, hQm'_ge, hsplit, hopt_val, herr]
  have hQm'_opt : discreteDistortion (smallCircleSample φ₀ M) Qm' =
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ M) k := by
    linarith [hQp_ge, hQm'_ge, hsplit, hopt_val, herr]
  obtain ⟨s₁, hs₁⟩ := modelIII_divisible_unique_up_to_rotation
    h0.le hhi hM hk hdvd hQp_ne hQp_card.le hQp_sub hQp_opt
  obtain ⟨s₂, hs₂⟩ := modelIII_divisible_unique_up_to_rotation
    h0.le hhi hM hk hdvd hQm'_ne hQm'_card_eq.le hQm'_sub hQm'_opt
  have hQm_eq : Qm = (smallCircleRegularCodebook (-φ₀) M k 0).image
      (rotateZ ((s₂ : ℝ) * (2 * Real.pi / (M : ℝ)))) := by
    have hinv : Qm'.image reflectXY = Qm := by
      ext p
      simp only [Qm', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [reflectXY_reflectXY]
      · intro hp; exact ⟨reflectXY p, ⟨p, hp, rfl⟩, reflectXY_reflectXY p⟩
    rw [← hinv, hs₂, smallCircleRegularCodebook_image_rotateZ,
      smallCircleRegularCodebook_image_reflectXY, smallCircleRegularCodebook_image_rotateZ]
  exact ⟨s₁, s₂, by rw [hQ_union, hs₁, hQm_eq]⟩

/-- Canonical antipodally symmetric regular `2k`-point codebook on `twoSmallCircles φ₀`:
a regular `k`-point codebook on `smallCircle φ₀` at phase `θ₀` paired with its antipodal image
on `smallCircle (-φ₀)` at phase `θ₀ + π`. -/
def twoCircleRegularCodebook (φ₀ : ℝ) (M k : ℕ) (θ₀ : ℝ) : Finset UnitSphere2 :=
  smallCircleRegularCodebook φ₀ M k θ₀ ∪
    smallCircleRegularCodebook (-φ₀) M k (θ₀ + Real.pi)

/-- Definitional equation for `twoCircleRegularCodebook`. -/
lemma twoCircleRegularCodebook_def (φ₀ : ℝ) (M k : ℕ) (θ₀ : ℝ) :
    twoCircleRegularCodebook φ₀ M k θ₀ =
      smallCircleRegularCodebook φ₀ M k θ₀ ∪
        smallCircleRegularCodebook (-φ₀) M k (θ₀ + Real.pi) := by
  rfl

/-- Every codebook `twoCircleRegularCodebook φ₀ M k θ₀` is antipodally symmetric (`Q = -Q`). -/
theorem twoCircleRegularCodebook_antipodal (φ₀ : ℝ) (M k : ℕ) (θ₀ : ℝ) :
    ∀ q ∈ twoCircleRegularCodebook φ₀ M k θ₀, -q ∈ twoCircleRegularCodebook φ₀ M k θ₀ := by
  intro q hq
  rw [twoCircleRegularCodebook_def, Finset.mem_union] at hq ⊢
  rcases hq with h1 | h2
  · right
    obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp h1
    rw [neg_spherePoint]
    exact mem_smallCircleRegularCodebook.mpr ⟨i, by congr 1; ring⟩
  · left
    obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp h2
    rw [neg_spherePoint, neg_neg]
    refine mem_smallCircleRegularCodebook.mpr ⟨i, ?_⟩
    have hang :
        θ₀ + Real.pi +
            ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
              (2 * Real.pi / (M : ℝ)) + Real.pi =
          θ₀ + ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (M : ℝ)) + 2 * Real.pi := by ring
    rw [hang, spherePoint_add_two_pi]

private lemma twoCircleRegularCodebook_image_rotateZ (φ₀ : ℝ) (M k : ℕ) (α : ℝ) :
    (twoCircleRegularCodebook φ₀ M k 0).image (rotateZ α) =
      twoCircleRegularCodebook φ₀ M k α := by
  rw [twoCircleRegularCodebook_def, twoCircleRegularCodebook_def, Finset.image_union,
    smallCircleRegularCodebook_image_rotateZ]
  congr 1
  ext p
  rw [Finset.mem_image, mem_smallCircleRegularCodebook]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hq
    exact ⟨i, by rw [rotateZ_spherePoint]; congr 1; ring⟩
  · rintro ⟨i, rfl⟩
    refine ⟨spherePoint (-φ₀)
        ((0 + Real.pi) + ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (M : ℝ))),
      mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩, ?_⟩
    rw [rotateZ_spherePoint]; congr 1; ring

private lemma dihedralAct_antipodal_twoSmallCircles (φ₀ : ℝ) (b : Bool) (α : ℝ)
    {p : UnitSphere2} (hp : p ∈ twoSmallCircles φ₀) :
    dihedralAct b α (-p) = -dihedralAct b α p := by
  rw [twoSmallCircles_def] at hp
  rcases hp with h1 | h2
  · rw [smallCircle_def] at h1; obtain ⟨θ, rfl⟩ := h1
    rw [neg_spherePoint, dihedralAct_spherePoint, dihedralAct_spherePoint, neg_spherePoint]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring
    · simp only [↓reduceIte]
      have : -θ - Real.pi + α = (-θ + α + Real.pi) + (-1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [show -(θ + Real.pi) + α = -θ - Real.pi + α by ring, this,
        spherePoint_add_int_mul_two_pi]
  · rw [smallCircle_def] at h2; obtain ⟨θ, rfl⟩ := h2
    rw [neg_spherePoint, dihedralAct_spherePoint, dihedralAct_spherePoint, neg_spherePoint]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring
    · simp only [↓reduceIte]
      have : -θ - Real.pi + α = (-θ + α + Real.pi) + (-1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [show -(θ + Real.pi) + α = -θ - Real.pi + α by ring, this,
        spherePoint_add_int_mul_two_pi]

/-- When `Even M` and `k ∣ M`, every lattice dihedral image of `twoCircleRegularCodebook φ₀ M k 0`
is nonempty, has cardinality `2k`, lies on `twoSmallCircles φ₀`, is antipodally symmetric, and
attains `constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k)`. -/
theorem modelII_divisible_antipodal_dihedral_optimal {φ₀ : ℝ}
    (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) (hMeven : Even M)
    (b : Bool) (s : ℤ) :
    let Q := (twoCircleRegularCodebook φ₀ M k 0).image
      (dihedralAct b ((s : ℝ) * (2 * Real.pi / (M : ℝ))))
    Q.Nonempty ∧ Q.card = 2 * k ∧ (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ ∧
      (∀ q ∈ Q, -q ∈ Q) ∧
      discreteDistortion (twoCircleSample φ₀ M) Q =
        constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) := by
  intro Q
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).ne'
  have hcos_neg : Real.cos (-φ₀) ≠ 0 := by rwa [Real.cos_neg]
  obtain ⟨M', hM'⟩ := hMeven
  have hM'pos : 0 < M' := by omega
  have hM'0 : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiM : (0 : ℝ) + Real.pi = (M' : ℝ) * (2 * Real.pi / (M : ℝ)) := by
    have hMR : (M : ℝ) = 2 * (M' : ℝ) := by exact_mod_cast (show M = 2 * M' by omega)
    rw [hMR]; field_simp [hM'0]; ring
  set Qp : Finset UnitSphere2 := smallCircleRegularCodebook φ₀ M k 0
  set Qm : Finset UnitSphere2 := smallCircleRegularCodebook (-φ₀) M k Real.pi
  have hQp_ne : Qp.Nonempty := smallCircleRegularCodebook_nonempty φ₀ M hk 0
  have hQm_ne : Qm.Nonempty := smallCircleRegularCodebook_nonempty (-φ₀) M hk Real.pi
  have hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀ :=
    smallCircleRegularCodebook_subset φ₀ M k 0
  have hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀) :=
    smallCircleRegularCodebook_subset (-φ₀) M k Real.pi
  have hdisj : Disjoint Qp Qm := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
      (hQp_sub (Finset.mem_coe.mpr hp1)) (hQm_sub (Finset.mem_coe.mpr hp2))
  have hcard0 : (twoCircleRegularCodebook φ₀ M k 0).card = 2 * k := by
    rw [twoCircleRegularCodebook_def, zero_add,
      Finset.card_union_of_disjoint hdisj,
      smallCircleRegularCodebook_card hcos hM hk hdvd 0,
      smallCircleRegularCodebook_card hcos_neg hM hk hdvd Real.pi]
    omega
  have hsub0 : (↑(twoCircleRegularCodebook φ₀ M k 0) : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro p hp
    rw [Finset.mem_coe, twoCircleRegularCodebook_def, zero_add, Finset.mem_union] at hp
    rw [twoSmallCircles_def]
    rcases hp with h1 | h2
    · exact Or.inl (hQp_sub (Finset.mem_coe.mpr h1))
    · exact Or.inr (hQm_sub (Finset.mem_coe.mpr h2))
  have hinj : Function.Injective (dihedralAct b ((s : ℝ) * (2 * Real.pi / (M : ℝ)))) := by
    intro p q hpq
    have hd : Metric.sphericalDist p q = 0 := by
      rw [← sphericalDist_dihedralAct b ((s : ℝ) * (2 * Real.pi / (M : ℝ))), hpq,
        Metric.sphericalDist_self]
    exact (Metric.sphericalDist_eq_zero_iff p q).mp hd
  have hQ_ne : Q.Nonempty := (hQp_ne.mono (by
    rw [twoCircleRegularCodebook_def, zero_add]; exact Finset.subset_union_left)).image _
  have hQ_card : Q.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, hcard0]
  have hQ_sub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have hq_mem := hsub0 (Finset.mem_coe.mpr hq)
    rw [twoSmallCircles_def] at hq_mem ⊢
    rcases hq_mem with h1 | h2
    · rw [smallCircle_def] at h1; obtain ⟨θ, rfl⟩ := h1
      rw [dihedralAct_spherePoint]; exact Or.inl (spherePoint_mem_smallCircle φ₀ _)
    · rw [smallCircle_def] at h2; obtain ⟨θ, rfl⟩ := h2
      rw [dihedralAct_spherePoint]; exact Or.inr (spherePoint_mem_smallCircle (-φ₀) _)
  have hQ_ant : ∀ q ∈ Q, -q ∈ Q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨-p, twoCircleRegularCodebook_antipodal φ₀ M k 0 p hp, ?_⟩
    exact dihedralAct_antipodal_twoSmallCircles φ₀ b ((s : ℝ) * (2 * Real.pi / (M : ℝ)))
      (hsub0 (Finset.mem_coe.mpr hp))
  refine ⟨hQ_ne, hQ_card, hQ_sub, hQ_ant, ?_⟩
  rw [discreteDistortion_twoCircle_dihedralAct_lattice]
  have hsplit := (modelII_no_cross_circle_of_gt_pi_div_four hlo hhi
    (Q := twoCircleRegularCodebook φ₀ M k 0) hQp_sub hQm_sub
    (fun q ↦ by rw [twoCircleRegularCodebook_def, zero_add, Finset.mem_union])
    hQp_ne hQm_ne).2.2 M
  rw [discreteDistortion_neg_lat_reflectXY, smallCircleRegularCodebook_image_reflectXY,
    neg_neg] at hsplit
  have hopt1 := (modelIII_divisible_optimal_codebook h0.le hhi hM hk hdvd 0).2.2.2
  simp only [Nat.cast_zero, zero_mul] at hopt1
  have hopt2 := (modelIII_divisible_optimal_codebook h0.le hhi hM hk hdvd M').2.2.2
  have hQm_eq : smallCircleRegularCodebook φ₀ M k Real.pi =
      smallCircleRegularCodebook φ₀ M k ((M' : ℝ) * (2 * Real.pi / (M : ℝ))) := by
    congr 1; linarith
  rw [hQm_eq, hopt2, hopt1, modelIII_divisible_exact h0.le hhi hM hk hdvd] at hsplit
  rw [hsplit, modelII_divisible_exact hlo hhi hM hk hdvd]
  ring

/-- Global rotation uniqueness for antipodally symmetric optimal codebooks in Model II:
every antipodally symmetric (`Q = -Q`) optimal circle-constrained codebook of size `≤ 2k` is a
global lattice rotation of `twoCircleRegularCodebook φ₀ M k 0`. -/
theorem modelII_divisible_antipodal_unique_up_to_rotation {φ₀ : ℝ}
    (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ 2 * k)
    (hsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀)
    (hantip : ∀ q ∈ Q, -q ∈ Q)
    (hopt : discreteDistortion (twoCircleSample φ₀ M) Q =
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k)) :
    ∃ s : ℤ,
      Q = (twoCircleRegularCodebook φ₀ M k 0).image
        (rotateZ ((s : ℝ) * (2 * Real.pi / (M : ℝ)))) := by
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).ne'
  have hcos_neg : Real.cos (-φ₀) ≠ 0 := by rwa [Real.cos_neg]
  obtain ⟨s₁, s₂, hQeq⟩ :=
    modelII_divisible_unique_per_circle hlo hhi hM hk hdvd hQ hcard hsub hopt
  refine ⟨s₁, ?_⟩
  rw [twoCircleRegularCodebook_image_rotateZ, twoCircleRegularCodebook_def]
  rw [smallCircleRegularCodebook_image_rotateZ, smallCircleRegularCodebook_image_rotateZ] at hQeq
  set Qm := smallCircleRegularCodebook (-φ₀) M k ((s₂ : ℝ) * (2 * Real.pi / (M : ℝ)))
  set Qm_ant := smallCircleRegularCodebook (-φ₀) M k
    ((s₁ : ℝ) * (2 * Real.pi / (M : ℝ)) + Real.pi)
  have hsub_ant : Qm_ant ⊆ Qm := by
    intro p hp
    obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hp
    let q : UnitSphere2 := spherePoint φ₀
      ((s₁ : ℝ) * (2 * Real.pi / (M : ℝ)) +
        ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (M : ℝ)))
    have hq_mem : q ∈ Q := by
      rw [hQeq, Finset.mem_union]
      exact Or.inl (mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩)
    have hneg_mem : -q ∈ Q := hantip q hq_mem
    have hneg_eq : -q = spherePoint (-φ₀)
        ((s₁ : ℝ) * (2 * Real.pi / (M : ℝ)) + Real.pi +
          ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (M : ℝ))) := by
      dsimp only [q]; rw [neg_spherePoint]; congr 1; ring
    rw [hneg_eq, hQeq, Finset.mem_union] at hneg_mem
    rcases hneg_mem with h1 | h2
    · exfalso
      exact Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
        (smallCircleRegularCodebook_subset φ₀ M k _ (Finset.mem_coe.mpr h1))
        (spherePoint_mem_smallCircle (-φ₀) _)
    · exact h2
  have hcard1 : Qm_ant.card = k := smallCircleRegularCodebook_card hcos_neg hM hk hdvd _
  have hcard2 : Qm.card = k := smallCircleRegularCodebook_card hcos_neg hM hk hdvd _
  have hQm_eq : Qm_ant = Qm := Finset.eq_of_subset_of_card_le hsub_ant (by omega)
  rw [hQeq, hQm_eq]

/-- Non-uniqueness without antipodal symmetry in Model II: for `φ₀ ∈ (π / 4, π / 2)`, `Even M`,
`k ∣ M`, and `2 ≤ M / k`, shifting the southern circle codebook independently by one lattice step
`2π / M` preserves optimality yet leaves the global dihedral orbit of the canonical antipodal
codebook `twoCircleRegularCodebook φ₀ M k 0`. -/
theorem modelII_divisible_independent_shift_optimal {φ₀ : ℝ}
    (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) (hMeven : Even M)
    (hm2 : 2 ≤ M / k) :
    let Q := smallCircleRegularCodebook φ₀ M k 0 ∪
      (smallCircleRegularCodebook (-φ₀) M k Real.pi).image (rotateZ (2 * Real.pi / (M : ℝ)))
    Q.Nonempty ∧ Q.card = 2 * k ∧ (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ ∧
      discreteDistortion (twoCircleSample φ₀ M) Q =
        constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) ∧
      ∀ (b : Bool) (α : ℝ),
        Q ≠ (twoCircleRegularCodebook φ₀ M k 0).image (dihedralAct b α) := by
  intro Q
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hM0 : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).ne'
  have hcos_neg : Real.cos (-φ₀) ≠ 0 := by rwa [Real.cos_neg]
  obtain ⟨M', hM'⟩ := hMeven
  have hM'pos : 0 < M' := by omega
  have hM'0 : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift_eq :
      (smallCircleRegularCodebook (-φ₀) M k Real.pi).image (rotateZ (2 * Real.pi / (M : ℝ))) =
        smallCircleRegularCodebook (-φ₀) M k (((M' + 1 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ))) := by
    have hpiM : Real.pi + 2 * Real.pi / (M : ℝ) =
        ((M' + 1 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ)) := by
      have hMR : (M : ℝ) = 2 * (M' : ℝ) := by exact_mod_cast (show M = 2 * M' by omega)
      push_cast; rw [hMR]; field_simp [hM'0]
    ext p
    rw [Finset.mem_image, mem_smallCircleRegularCodebook]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hq
      refine ⟨i, ?_⟩
      rw [rotateZ_spherePoint]; congr 1; linarith
    · rintro ⟨i, rfl⟩
      refine ⟨spherePoint (-φ₀)
          (Real.pi + ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (M : ℝ))),
        mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩, ?_⟩
      rw [rotateZ_spherePoint]; congr 1; linarith
  set Qp := smallCircleRegularCodebook φ₀ M k 0
  set Qm := smallCircleRegularCodebook (-φ₀) M k (((M' + 1 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ)))
  have hQ_eq : Q = Qp ∪ Qm := by simp only [Q, Qp, Qm, hshift_eq]
  have hQp_ne : Qp.Nonempty := smallCircleRegularCodebook_nonempty φ₀ M hk 0
  have hQm_ne : Qm.Nonempty := smallCircleRegularCodebook_nonempty (-φ₀) M hk _
  have hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀ :=
    smallCircleRegularCodebook_subset φ₀ M k 0
  have hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀) :=
    smallCircleRegularCodebook_subset (-φ₀) M k _
  have hdisj : Disjoint Qp Qm := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
      (hQp_sub (Finset.mem_coe.mpr hp1)) (hQm_sub (Finset.mem_coe.mpr hp2))
  have hQ_ne : Q.Nonempty := hQ_eq ▸ hQp_ne.mono Finset.subset_union_left
  have hQ_card : Q.card = 2 * k := by
    rw [hQ_eq, Finset.card_union_of_disjoint hdisj,
      smallCircleRegularCodebook_card hcos hM hk hdvd 0,
      smallCircleRegularCodebook_card hcos_neg hM hk hdvd _]
    omega
  have hQ_sub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro p hp
    rw [Finset.mem_coe, hQ_eq, Finset.mem_union] at hp
    rw [twoSmallCircles_def]
    rcases hp with h1 | h2
    · exact Or.inl (hQp_sub (Finset.mem_coe.mpr h1))
    · exact Or.inr (hQm_sub (Finset.mem_coe.mpr h2))
  have hQ_opt : discreteDistortion (twoCircleSample φ₀ M) Q =
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) := by
    have hsplit := (modelII_no_cross_circle_of_gt_pi_div_four hlo hhi (Q := Q) hQp_sub hQm_sub
      (fun q ↦ by rw [hQ_eq, Finset.mem_union]) hQp_ne hQm_ne).2.2 M
    rw [discreteDistortion_neg_lat_reflectXY,
      smallCircleRegularCodebook_image_reflectXY, neg_neg] at hsplit
    have hopt1 := (modelIII_divisible_optimal_codebook h0.le hhi hM hk hdvd 0).2.2.2
    simp only [Nat.cast_zero, zero_mul] at hopt1
    have hopt2 := (modelIII_divisible_optimal_codebook h0.le hhi hM hk hdvd (M' + 1)).2.2.2
    rw [modelIII_divisible_exact h0.le hhi hM hk hdvd] at hopt1 hopt2
    rw [hsplit, hopt1, hopt2, modelII_divisible_exact hlo hhi hM hk hdvd]
    ring
  refine ⟨hQ_ne, hQ_card, hQ_sub, hQ_opt, fun b α heq ↦ ?_⟩
  have hQ_antip : ∀ q ∈ Q, -q ∈ Q := by
    intro q hq
    rw [heq, Finset.mem_image] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    have hp_sub : p ∈ twoSmallCircles φ₀ := by
      rw [twoCircleRegularCodebook_def, Finset.mem_union] at hp
      rw [twoSmallCircles_def]
      rcases hp with h1 | h2
      · exact Or.inl (smallCircleRegularCodebook_subset φ₀ M k 0 (Finset.mem_coe.mpr h1))
      · exact Or.inr (smallCircleRegularCodebook_subset (-φ₀) M k _ (Finset.mem_coe.mpr h2))
    exact ⟨-p, twoCircleRegularCodebook_antipodal φ₀ M k 0 p hp,
      dihedralAct_antipodal_twoSmallCircles φ₀ b α hp_sub⟩
  let p0 : UnitSphere2 := spherePoint φ₀
    (0 + (((⟨0, hk⟩ : Fin k) : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
      (2 * Real.pi / (M : ℝ)))
  have hp0_mem : p0 ∈ Q := by
    rw [hQ_eq, Finset.mem_union]
    exact Or.inl (mem_smallCircleRegularCodebook.mpr ⟨⟨0, hk⟩, rfl⟩)
  have hneg_mem : -p0 ∈ Q := hQ_antip p0 hp0_mem
  rw [hQ_eq, Finset.mem_union] at hneg_mem
  rcases hneg_mem with h1 | h2
  · exact Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
      (hQp_sub (Finset.mem_coe.mpr h1))
      (by dsimp only [p0]; rw [neg_spherePoint]; exact spherePoint_mem_smallCircle (-φ₀) _)
  · obtain ⟨i, hi⟩ := mem_smallCircleRegularCodebook.mp h2
    have hneg_p0 : -p0 = spherePoint (-φ₀)
        ((((M' : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ))) := by
      dsimp only [p0]; rw [neg_spherePoint]; congr 1
      simp only [Nat.cast_zero, zero_mul, zero_add]
      have hMR : (M : ℝ) = 2 * (M' : ℝ) := by exact_mod_cast (show M = 2 * M' by omega)
      rw [hMR]; field_simp [hM'0]; ring
    rw [hneg_p0] at hi
    obtain ⟨q, hq⟩ := (spherePoint_eq_iff hcos_neg).mp hi
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff : ((1 : ℝ) + (i : ℝ) * ((M / k : ℕ) : ℝ)) = (q : ℝ) * (M : ℝ) := by
      have hmul : (((1 : ℝ) + (i : ℝ) * ((M / k : ℕ) : ℝ)) / (M : ℝ)) * (2 * Real.pi) =
          (q : ℝ) * (2 * Real.pi) := by
        have hstep :
            (((M' + 1 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ)) +
                ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
                  (2 * Real.pi / (M : ℝ))) -
              (((M' : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ)) =
            (((1 : ℝ) + (i : ℝ) * ((M / k : ℕ) : ℝ)) / (M : ℝ)) * (2 * Real.pi) := by
          push_cast; ring
        linarith
      have hdiv := mul_right_cancel₀ h2pi.ne' hmul
      exact (div_eq_iff hMpos.ne').mp hdiv
    have hint : (1 : ℤ) + (i : ℤ) * ((M / k : ℕ) : ℤ) = q * (M : ℤ) := by
      have hdiffZ : ((1 + (i : ℤ) * ((M / k : ℕ) : ℤ) : ℤ) : ℝ) = ((q * (M : ℤ) : ℤ) : ℝ) := by
        push_cast; exact hdiff
      exact Int.cast_injective hdiffZ
    have hkm : (M : ℤ) = (k : ℤ) * ((M / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hdvd1 : ((M / k : ℕ) : ℤ) ∣ (1 : ℤ) := by
      refine ⟨q * (k : ℤ) - (i : ℤ), ?_⟩
      rw [hkm] at hint; linarith
    have hle1 : (M / k : ℕ) ≤ 1 := Int.le_of_dvd one_pos hdvd1 |> fun h ↦ by omega
    omega

end

end

end Papers.arxiv_2605_00006
