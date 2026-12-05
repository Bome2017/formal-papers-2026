module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Tight-Binding Spectra of
   Finite Incidence Geometries: From Spatial Localization to $SU(6)$ Flavor Symmetry",
   arXiv:2606.08753 (v1), https://arxiv.org/abs/2606.08753. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.Desargues
public import PaperLib.Combinatorics.Configuration.Tactical
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2606_08753.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Kantor's Cyclic $10_3$ Configuration: Bloch Spectrum, Realizability, and Gauge Equivalence

Formalization of Part I (§1, §2.2, §3, Fig. 1 Right) of `arXiv:2606.08753v1`
(P. Nurowski, *Tight-Binding Spectra of Finite Incidence Geometries: From Spatial Localization
to $SU(6)$ Flavor Symmetry*).

## Main definitions

- `Papers.«arxiv-2606.08753».kantorDiffSet`, `KantorPoint`, `KantorLine`: the canonical cyclic
  $10_3$ difference configuration `(ZMod 10, Configuration.CyclicLine 10 {0, 1, 3})`.
- `Papers.«arxiv-2606.08753».kantorShiftHom`: the faithful $\mathbb{Z}_{10}$ cyclic collineation
  action on Kantor's configuration.
- `Papers.«arxiv-2606.08753».kantorPlaneWave`, `kantorStructureFactor`, `kantorUnitPhase`,
  `kantorBlochState`: exact Bloch waves and complex structure factor
  `f_k = 1 + e^{i 2πk/10} + e^{i 6πk/10}`.
- `Papers.«arxiv-2606.08753».kantorRealPt`, `kantorRealLine`: explicit rational-coordinate
  realization of Kantor's cyclic $10_3$ configuration in `ℙ ℝ (Fin 3 → ℝ)`.
- `Papers.«arxiv-2606.08753».kantorGaugeOp`, `kantorGaugeEquiv`: the complex-phase tight-binding
  Hamiltonian and diagonal unitary gauge equivalence.

## Main theorems

- `Papers.«arxiv-2606.08753».kantor_isSymmetricConfig`, `kantor_partialLinear`,
  `kantor_six_le_egirth`, `tightBindingOp_comm_kantorShift`: configuration structure and
  $\mathbb{Z}_{10}$ equivariance of the tight-binding Hamiltonian.
- `Papers.«arxiv-2606.08753».kantorStructureFactor_ne_zero`, `tightBindingOp_kantorBlochAnsatz_inl`,
  `tightBindingOp_kantorBlochAnsatz_inr`, `tightBindingOp_kantorBlochState_true`,
  `tightBindingOp_kantorBlochState_false`, `innerProd_kantorBlochState`,
  `kantor_hasEigenvalue_iff`: complete orthonormal Bloch eigenbasis and exact dispersion
  `E_k = ±t |f_k|`.
- `Papers.«arxiv-2606.08753».kantor_bloch_literal_sign_erratum`: the literal `+e^{iθ_k}` state
  yields eigenvalue `-t |f_k|` rather than `+t |f_k|`.
- `Papers.«arxiv-2606.08753».kantor_realizable_in_RP2`, `kantorReal_no_extra_collinear`:
  Kantor's cyclic $10_3$ configuration is faithfully realizable by straight lines in
  `ℙ ℝ (Fin 3 → ℝ)` with zero accidental collinearities.
- `Papers.«arxiv-2606.08753».kantor_no_cyclic_projective_realization`,
  `kantor_no_cyclic_collineation_realization`: sharp repair proving no projective collineation
  of order dividing `10` in `PGL(3, ℂ)` (or `PGL(3, ℝ)`) generates a Kantor orbit.
- `Papers.«arxiv-2606.08753».kantorGaugeOp_pureGauge_conj`,
  `kantorGaugeOp_pureGauge_hasEigenvalue_iff`: pure-gauge complex phases preserve the exact
  Bloch spectrum.
-/

namespace Papers.arxiv_2606_08753

public section

open scoped Matrix LinearAlgebra.Projectivization

section KantorConfiguration

/-- Base cyclic difference set `{0, 1, 3} ⊆ ZMod 10` defining Kantor's cyclic $10_3$
configuration: line `l_j` contains `p_j, p_{j+1}, p_{j+3}` modulo 10. -/
def kantorDiffSet : Finset (ZMod 10) := {0, 1, 3}

lemma kantorDiffSet_def : kantorDiffSet = ({0, 1, 3} : Finset (ZMod 10)) := by rfl

/-- Point carrier of Kantor's cyclic $10_3$ configuration. -/
abbrev KantorPoint : Type := ZMod 10

/-- Line carrier of Kantor's cyclic $10_3$ configuration. -/
abbrev KantorLine : Type := Configuration.CyclicLine 10 kantorDiffSet

/-- Kantor's cyclic $10_3$ configuration is a `3`-symmetric configuration. -/
theorem kantor_isSymmetricConfig :
    Configuration.IsSymmetricConfig KantorPoint KantorLine 3 where
  lineCount_eq p := (Configuration.CyclicLine.lineCount_eq kantorDiffSet p).trans (by decide)
  pointCount_eq l := (Configuration.CyclicLine.pointCount_eq kantorDiffSet l).trans (by decide)

/-- Kantor's cyclic $10_3$ configuration is partial linear (no two distinct lines meet in two
distinct points). -/
theorem kantor_partialLinear : Configuration.PartialLinear KantorPoint KantorLine :=
  Configuration.CyclicLine.partialLinear_of_sub_inj (by decide)

/-- The Levi graph of Kantor's cyclic $10_3$ configuration has `20` vertices. -/
theorem kantor_card_levi : Fintype.card (KantorPoint ⊕ KantorLine) = 20 := by
  simp [Fintype.card_sum, Configuration.CyclicLine.fintypeCard_eq]

/-- The Levi graph of Kantor's cyclic $10_3$ configuration has girth at least `6`. -/
theorem kantor_six_le_egirth :
    6 ≤ (Configuration.leviGraph KantorPoint KantorLine).egirth :=
  Configuration.six_le_egirth_leviGraph_iff_partialLinear.mpr kantor_partialLinear

/-- Explicit point-to-line incidence characterization: `p ∈ l` iff `l.shift ∈ {p, p - 1, p - 3}`. -/
lemma kantor_mem_iff_shift (p : KantorPoint) (l : KantorLine) :
    p ∈ l ↔ l.shift = p ∨ l.shift = p - 1 ∨ l.shift = p - 3 := by
  rcases l with ⟨s⟩
  change p - s ∈ ({0, 1, 3} : Finset (ZMod 10)) ↔ s = p ∨ s = p - 1 ∨ s = p - 3
  revert p s; decide

/-- Explicit line-to-point incidence characterization: `p ∈ l` iff `p ∈ {l.shift, l.shift + 1,
l.shift + 3}`. -/
lemma kantor_mem_iff_point (p : KantorPoint) (l : KantorLine) :
    p ∈ l ↔ p = l.shift ∨ p = l.shift + 1 ∨ p = l.shift + 3 := by
  rcases l with ⟨s⟩
  change p - s ∈ ({0, 1, 3} : Finset (ZMod 10)) ↔ p = s ∨ p = s + 1 ∨ p = s + 3
  revert p s; decide

/-- The cyclic translation collineation shifting points and lines by `s : ZMod 10`. -/
def kantorShiftCollineation (s : ZMod 10) :
    Configuration.Collineation KantorPoint KantorLine where
  pointEquiv := Equiv.addRight s
  lineEquiv :=
    { toFun := fun l ↦ ⟨l.shift + s⟩
      invFun := fun l ↦ ⟨l.shift - s⟩
      left_inv := fun l ↦ by ext; simp
      right_inv := fun l ↦ by ext; simp }
  mem_iff' {p l} := by
    change (p + s) - (l.shift + s) ∈ kantorDiffSet ↔ p - l.shift ∈ kantorDiffSet
    simp

@[simp]
lemma kantorShiftCollineation_pointEquiv (s p : ZMod 10) :
    (kantorShiftCollineation s).pointEquiv p = p + s := by rfl

@[simp]
lemma kantorShiftCollineation_lineEquiv (s : ZMod 10) (l : KantorLine) :
    (kantorShiftCollineation s).lineEquiv l = ⟨l.shift + s⟩ := by rfl

/-- The $\mathbb{Z}_{10}$ cyclic translational symmetry homomorphism into the collineation group
of Kantor's $10_3$ configuration. -/
def kantorShiftHom :
    Multiplicative (ZMod 10) →* Configuration.Collineation KantorPoint KantorLine where
  toFun g := kantorShiftCollineation (Multiplicative.toAdd g)
  map_one' := by
    ext p
    · simp
    · simp
  map_mul' g₁ g₂ := by
    ext p
    · simp only [Configuration.Collineation.mul_pointEquiv, Equiv.Perm.mul_apply,
        kantorShiftCollineation_pointEquiv, toAdd_mul]
      abel
    · simp only [Configuration.Collineation.mul_lineEquiv, Equiv.Perm.mul_apply,
        kantorShiftCollineation_lineEquiv, toAdd_mul]
      abel

@[simp]
lemma kantorShiftHom_apply (g : Multiplicative (ZMod 10)) :
    kantorShiftHom g = kantorShiftCollineation (Multiplicative.toAdd g) := by rfl

/-- The $\mathbb{Z}_{10}$ translational symmetry action on Kantor's configuration is faithful
(injective, hence generates a cyclic subgroup of order `10`). -/
theorem kantorShiftHom_injective : Function.Injective kantorShiftHom := by
  intro g₁ g₂ h
  have hp := congrArg (fun f : Configuration.Collineation KantorPoint KantorLine ↦
    f.pointEquiv 0) h
  simp only [kantorShiftHom_apply, kantorShiftCollineation_pointEquiv, zero_add] at hp
  exact Multiplicative.toAdd.injective hp

/-- The Levi graph action of every cyclic translation in `kantorShiftHom` commutes with the
tight-binding Hamiltonian `tightBindingOp`. -/
theorem tightBindingOp_comm_kantorShift {K : Type*} [CommRing K]
    (g : Multiplicative (ZMod 10)) (t : K) (ψ : KantorPoint ⊕ KantorLine → K) :
    tightBindingOp KantorPoint KantorLine t (leviPermOp (kantorShiftHom g).toIso.leviGraphIso ψ) =
      leviPermOp (kantorShiftHom g).toIso.leviGraphIso
        (tightBindingOp KantorPoint KantorLine t ψ) :=
  tightBindingOp_comm_leviPermOp (kantorShiftHom g).toIso.leviGraphIso t ψ

end KantorConfiguration

section BlochWaves

/-- The 10th root of unity `ζ_k = exp(i * 2π k / 10)` associated with quasimomentum `k : Fin 10`. -/
noncomputable def kantorRoot (k : Fin 10) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ))

lemma kantorRoot_def (k : Fin 10) :
    kantorRoot k = Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ)) := by rfl

/-- Plane-wave phase factor `e^{i 2π k n / 10}` on the cyclic lattice `ZMod 10`. -/
noncomputable def kantorPlaneWave (k : Fin 10) (n : ZMod 10) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) * (n.val : ℝ) / 10 : ℝ) : ℂ))

lemma kantorPlaneWave_def (k : Fin 10) (n : ZMod 10) :
    kantorPlaneWave k n =
      Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) * (n.val : ℝ) / 10 : ℝ) : ℂ)) := by
  rfl

/-- Complex Bloch structure factor `f_k = 1 + e^{i 2π k / 10} + e^{i 6π k / 10}` of Kantor's
cyclic configuration. -/
noncomputable def kantorStructureFactor (k : Fin 10) : ℂ :=
  1 + Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ)) +
    Complex.exp (Complex.I * ((6 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ))

lemma kantorStructureFactor_def (k : Fin 10) :
    kantorStructureFactor k =
      1 + Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((6 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ)) := by rfl

lemma kantorRoot_pow_ten (k : Fin 10) : kantorRoot k ^ 10 = 1 := by
  rw [kantorRoot_def, ← Complex.exp_nat_mul]
  have harg : (10 : ℕ) * (Complex.I * ((2 * Real.pi * (k.val : ℝ) / 10 : ℝ) : ℂ)) =
      (k.val : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I k.val

lemma norm_kantorRoot (k : Fin 10) : ‖kantorRoot k‖ = 1 := by
  rw [kantorRoot_def, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma kantorPlaneWave_eq_root_pow (k : Fin 10) (n : ZMod 10) :
    kantorPlaneWave k n = kantorRoot k ^ n.val := by
  rw [kantorPlaneWave_def, kantorRoot_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma kantorStructureFactor_eq_root (k : Fin 10) :
    kantorStructureFactor k = 1 + kantorRoot k + kantorRoot k ^ 3 := by
  rw [kantorStructureFactor_def, kantorRoot_def, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

@[simp]
lemma kantorPlaneWave_zero (k : Fin 10) : kantorPlaneWave k 0 = 1 := by
  simp [kantorPlaneWave_eq_root_pow]

/-- Multiplicativity of the discrete plane wave on `ZMod 10`. -/
theorem kantorPlaneWave_add (k : Fin 10) (n m : ZMod 10) :
    kantorPlaneWave k (n + m) = kantorPlaneWave k n * kantorPlaneWave k m := by
  rw [kantorPlaneWave_eq_root_pow, kantorPlaneWave_eq_root_pow, kantorPlaneWave_eq_root_pow,
    ← pow_add, ZMod.val_add]
  have hdiv : n.val + m.val = 10 * ((n.val + m.val) / 10) + (n.val + m.val) % 10 :=
    (Nat.div_add_mod _ 10).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, kantorRoot_pow_ten, one_pow, one_mul]

lemma norm_kantorPlaneWave (k : Fin 10) (n : ZMod 10) : ‖kantorPlaneWave k n‖ = 1 := by
  rw [kantorPlaneWave_eq_root_pow, norm_pow, norm_kantorRoot, one_pow]

lemma star_kantorPlaneWave (k : Fin 10) (n : ZMod 10) :
    star (kantorPlaneWave k n) = kantorPlaneWave k (-n) := by
  have hmul : kantorPlaneWave k n * kantorPlaneWave k (-n) = 1 := by
    rw [← kantorPlaneWave_add, add_neg_cancel, kantorPlaneWave_zero]
  have hconj : kantorPlaneWave k n * star (kantorPlaneWave k n) = 1 := by
    have h := Complex.mul_conj' (kantorPlaneWave k n)
    rw [norm_kantorPlaneWave] at h
    simpa [RCLike.star_def] using h
  have hne : kantorPlaneWave k n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hconj.trans hmul.symm)

lemma kantorPlaneWave_sub (k : Fin 10) (n m : ZMod 10) :
    kantorPlaneWave k (n - m) = kantorPlaneWave k n * star (kantorPlaneWave k m) := by
  rw [sub_eq_add_neg, kantorPlaneWave_add, star_kantorPlaneWave]

/-- The complex Bloch structure factor `f_k` is strictly nonzero for every quasimomentum
`k ∈ {0, ..., 9}`. -/
theorem kantorStructureFactor_ne_zero (k : Fin 10) : kantorStructureFactor k ≠ 0 := by
  rw [kantorStructureFactor_eq_root]
  intro h
  set ζ := kantorRoot k
  have h10 : ζ ^ 10 = 1 := kantorRoot_pow_ten k
  have hnorm : ‖ζ‖ = 1 := norm_kantorRoot k
  have hfac : (2 * ζ + 1) * (ζ - 2) = 0 := by
    linear_combination (ζ ^ 7 - ζ ^ 5 - ζ ^ 4 + ζ ^ 3 + 2 * ζ ^ 2 - 3) * h - h10
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hζ : ζ = -(1 / 2 : ℂ) := by linear_combination h1 / 2
    rw [hζ, norm_neg] at hnorm; norm_num at hnorm
  · have hζ : ζ = 2 := sub_eq_zero.mp h2
    rw [hζ] at hnorm; norm_num at hnorm

/-- The modulus `|f_k|` is strictly positive for every `k : Fin 10`. -/
theorem kantorStructureFactor_norm_pos (k : Fin 10) : 0 < ‖kantorStructureFactor k‖ :=
  norm_pos_iff.mpr (kantorStructureFactor_ne_zero k)

/-- General Bloch wave ansatz `|ψ_k(A, B)⟩ = ∑_{n=0}^9 e^{i 2πkn/10} (A |p_n⟩ + B |l_n⟩)`. -/
noncomputable def kantorBlochAnsatz (k : Fin 10) (A B : ℂ) : KantorPoint ⊕ KantorLine → ℂ :=
  Sum.elim (fun n ↦ A * kantorPlaneWave k n) (fun l ↦ B * kantorPlaneWave k l.shift)

lemma kantorBlochAnsatz_def (k : Fin 10) (A B : ℂ) :
    kantorBlochAnsatz k A B =
      Sum.elim (fun n ↦ A * kantorPlaneWave k n) (fun l ↦ B * kantorPlaneWave k l.shift) := by
  rfl

@[simp]
lemma kantorBlochAnsatz_inl (k : Fin 10) (A B : ℂ) (n : KantorPoint) :
    kantorBlochAnsatz k A B (Sum.inl n) = A * kantorPlaneWave k n := by rfl

@[simp]
lemma kantorBlochAnsatz_inr (k : Fin 10) (A B : ℂ) (l : KantorLine) :
    kantorBlochAnsatz k A B (Sum.inr l) = B * kantorPlaneWave k l.shift := by rfl

private lemma kantor_sum_lines_through (p : KantorPoint) (F : KantorLine → ℂ) :
    (∑ l : KantorLine, if p ∈ l then F l else 0) = F ⟨p⟩ + F ⟨p - 1⟩ + F ⟨p - 3⟩ := by
  let S : Finset KantorLine := {⟨p⟩, ⟨p - 1⟩, ⟨p - 3⟩}
  have hfilter : (Finset.univ.filter fun l : KantorLine ↦ p ∈ l) = S := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_singleton, kantor_mem_iff_shift, Configuration.CyclicLine.ext_iff]
  rw [← Finset.sum_filter, hfilter]
  have hne : (⟨p⟩ : KantorLine) ≠ ⟨p - 1⟩ ∧ (⟨p⟩ : KantorLine) ≠ ⟨p - 3⟩ ∧
      (⟨p - 1⟩ : KantorLine) ≠ ⟨p - 3⟩ := by
    simp only [ne_eq, Configuration.CyclicLine.ext_iff]; revert p; decide
  simp [S, Finset.sum_insert, hne.1, hne.2.1, hne.2.2, add_assoc]

private lemma kantor_sum_points_on (l : KantorLine) (F : KantorPoint → ℂ) :
    (∑ p : KantorPoint, if p ∈ l then F p else 0) =
      F l.shift + F (l.shift + 1) + F (l.shift + 3) := by
  let S : Finset KantorPoint := {l.shift, l.shift + 1, l.shift + 3}
  have hfilter : (Finset.univ.filter fun p : KantorPoint ↦ p ∈ l) = S := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_singleton, kantor_mem_iff_point]
  rw [← Finset.sum_filter, hfilter]
  have hne : l.shift ≠ l.shift + 1 ∧ l.shift ≠ l.shift + 3 ∧ l.shift + 1 ≠ l.shift + 3 := by
    rcases l with ⟨s⟩; revert s; decide
  simp [S, Finset.sum_insert, hne.1, hne.2.1, hne.2.2, add_assoc]

/-- Exact `2 × 2` Bloch reduction on the point sublattice:
`(H ψ_k(A, B))(p_n) = (-t f_k^* B) e^{i 2πkn/10}`. -/
theorem tightBindingOp_kantorBlochAnsatz_inl (t : ℂ) (k : Fin 10) (A B : ℂ) (n : KantorPoint) :
    tightBindingOp KantorPoint KantorLine t (kantorBlochAnsatz k A B) (Sum.inl n) =
      (-t * star (kantorStructureFactor k) * B) * kantorPlaneWave k n := by
  rw [tightBindingOp_apply_inl, kantor_sum_lines_through]
  simp only [kantorBlochAnsatz_inr, kantorPlaneWave_sub, kantorStructureFactor_eq_root,
    star_add, star_one, star_pow]
  have h1 : kantorPlaneWave k 1 = kantorRoot k := by
    rw [kantorPlaneWave_eq_root_pow]; change kantorRoot k ^ 1 = kantorRoot k; simp
  have h3 : kantorPlaneWave k 3 = kantorRoot k ^ 3 := by
    rw [kantorPlaneWave_eq_root_pow]; rfl
  rw [h1, h3, star_pow]
  ring

/-- Exact `2 × 2` Bloch reduction on the line sublattice:
`(H ψ_k(A, B))(l_n) = (-t f_k A) e^{i 2πkn/10}`. -/
theorem tightBindingOp_kantorBlochAnsatz_inr (t : ℂ) (k : Fin 10) (A B : ℂ) (l : KantorLine) :
    tightBindingOp KantorPoint KantorLine t (kantorBlochAnsatz k A B) (Sum.inr l) =
      (-t * kantorStructureFactor k * A) * kantorPlaneWave k l.shift := by
  rw [tightBindingOp_apply_inr, kantor_sum_points_on]
  simp only [kantorBlochAnsatz_inl, kantorPlaneWave_add, kantorStructureFactor_eq_root]
  have h1 : kantorPlaneWave k 1 = kantorRoot k := by
    rw [kantorPlaneWave_eq_root_pow]; change kantorRoot k ^ 1 = kantorRoot k; simp
  have h3 : kantorPlaneWave k 3 = kantorRoot k ^ 3 := by
    rw [kantorPlaneWave_eq_root_pow]; rfl
  rw [h1, h3]
  ring

/-- Unit phase factor `e^{i θ_k} = f_k / |f_k|` of the Bloch structure factor. -/
noncomputable def kantorUnitPhase (k : Fin 10) : ℂ :=
  kantorStructureFactor k / ((‖kantorStructureFactor k‖ : ℝ) : ℂ)

lemma kantorUnitPhase_def (k : Fin 10) :
    kantorUnitPhase k = kantorStructureFactor k / ((‖kantorStructureFactor k‖ : ℝ) : ℂ) := by rfl

lemma norm_kantorUnitPhase (k : Fin 10) : ‖kantorUnitPhase k‖ = 1 := by
  rw [kantorUnitPhase_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (ne_of_gt (kantorStructureFactor_norm_pos k))

lemma kantorStructureFactor_eq_norm_mul_unitPhase (k : Fin 10) :
    kantorStructureFactor k = ((‖kantorStructureFactor k‖ : ℝ) : ℂ) * kantorUnitPhase k := by
  have hne : ((‖kantorStructureFactor k‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kantorStructureFactor_norm_pos k))
  rw [kantorUnitPhase_def, mul_div_cancel₀ _ hne]

lemma star_kantorStructureFactor_mul_unitPhase (k : Fin 10) :
    star (kantorStructureFactor k) * kantorUnitPhase k = ((‖kantorStructureFactor k‖ : ℝ) : ℂ) := by
  have hne : ((‖kantorStructureFactor k‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kantorStructureFactor_norm_pos k))
  have hconj : star (kantorStructureFactor k) * kantorStructureFactor k =
      ((‖kantorStructureFactor k‖ : ℝ) : ℂ) ^ 2 := by
    simpa [RCLike.star_def, Complex.ofReal_pow] using Complex.conj_mul' (kantorStructureFactor k)
  rw [kantorUnitPhase_def, ← mul_div_assoc, hconj, sq, mul_div_cancel_right₀ _ hne]

/-- Exact normalized Bloch eigenstate for quasimomentum `k : Fin 10` and band sign `sgn : Bool`:
`sgn = true` gives eigenvalue `+t |f_k|` (relative sign `-e^{iθ_k}` on lines) and `sgn = false`
gives eigenvalue `-t |f_k|` (relative sign `+e^{iθ_k}` on lines). -/
noncomputable def kantorBlochState (k : Fin 10) (sgn : Bool) : KantorPoint ⊕ KantorLine → ℂ :=
  ((1 / Real.sqrt 20 : ℝ) : ℂ) •
    kantorBlochAnsatz k 1 ((if sgn then (-1 : ℂ) else 1) * kantorUnitPhase k)

lemma kantorBlochState_def (k : Fin 10) (sgn : Bool) :
    kantorBlochState k sgn =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) •
        kantorBlochAnsatz k 1 ((if sgn then (-1 : ℂ) else 1) * kantorUnitPhase k) := by rfl

@[simp]
lemma kantorBlochState_inl (k : Fin 10) (sgn : Bool) (n : KantorPoint) :
    kantorBlochState k sgn (Sum.inl n) = ((1 / Real.sqrt 20 : ℝ) : ℂ) * kantorPlaneWave k n := by
  simp [kantorBlochState_def]

@[simp]
lemma kantorBlochState_inr (k : Fin 10) (sgn : Bool) (l : KantorLine) :
    kantorBlochState k sgn (Sum.inr l) =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) *
        ((if sgn then (-1 : ℂ) else 1) * kantorUnitPhase k * kantorPlaneWave k l.shift) := by
  simp [kantorBlochState_def]

/-- Exact eigenvalue equation for the upper Bloch band (`sgn = true`, `E_k^+ = +t |f_k|`). -/
theorem tightBindingOp_kantorBlochState_true (t : ℝ) (k : Fin 10) :
    tightBindingOp KantorPoint KantorLine (t : ℂ) (kantorBlochState k true) =
      ((t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) • kantorBlochState k true := by
  rw [kantorBlochState_def, map_smul, smul_comm]; congr 1; ext u
  cases u with
  | inl n =>
    rw [tightBindingOp_kantorBlochAnsatz_inl]
    simp only [↓reduceIte, neg_mul, one_mul, Pi.smul_apply, smul_eq_mul, kantorBlochAnsatz_inl,
      Complex.ofReal_mul]
    linear_combination (t : ℂ) * kantorPlaneWave k n * star_kantorStructureFactor_mul_unitPhase k
  | inr l =>
    rw [tightBindingOp_kantorBlochAnsatz_inr]
    simp only [↓reduceIte, neg_mul, one_mul, Pi.smul_apply, smul_eq_mul, kantorBlochAnsatz_inr,
      Complex.ofReal_mul]
    linear_combination
      -(t : ℂ) * kantorPlaneWave k l.shift * kantorStructureFactor_eq_norm_mul_unitPhase k

/-- Exact eigenvalue equation for the lower Bloch band (`sgn = false`, `E_k^- = -t |f_k|`). -/
theorem tightBindingOp_kantorBlochState_false (t : ℝ) (k : Fin 10) :
    tightBindingOp KantorPoint KantorLine (t : ℂ) (kantorBlochState k false) =
      (-(t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) • kantorBlochState k false := by
  rw [kantorBlochState_def, map_smul, smul_comm]; congr 1; ext u
  cases u with
  | inl n =>
    rw [tightBindingOp_kantorBlochAnsatz_inl]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul,
      kantorBlochAnsatz_inl, Complex.ofReal_mul]
    linear_combination -(t : ℂ) * kantorPlaneWave k n * star_kantorStructureFactor_mul_unitPhase k
  | inr l =>
    rw [tightBindingOp_kantorBlochAnsatz_inr]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul,
      kantorBlochAnsatz_inr, Complex.ofReal_mul]
    linear_combination
      -(t : ℂ) * kantorPlaneWave k l.shift * kantorStructureFactor_eq_norm_mul_unitPhase k

/-- Unified Bloch energy eigenvalue `E(t, k, sgn) = ±t |f_k|`. -/
noncomputable def kantorBlochEnergy (t : ℝ) (k : Fin 10) (sgn : Bool) : ℝ :=
  if sgn then t * ‖kantorStructureFactor k‖ else -(t * ‖kantorStructureFactor k‖)

lemma kantorBlochEnergy_def (t : ℝ) (k : Fin 10) (sgn : Bool) :
    kantorBlochEnergy t k sgn =
      if sgn then t * ‖kantorStructureFactor k‖ else -(t * ‖kantorStructureFactor k‖) := by rfl

theorem tightBindingOp_kantorBlochState (t : ℝ) (k : Fin 10) (sgn : Bool) :
    tightBindingOp KantorPoint KantorLine (t : ℂ) (kantorBlochState k sgn) =
      ((kantorBlochEnergy t k sgn : ℝ) : ℂ) • kantorBlochState k sgn := by
  cases sgn
  · simpa [kantorBlochEnergy_def] using tightBindingOp_kantorBlochState_false t k
  · simpa [kantorBlochEnergy_def] using tightBindingOp_kantorBlochState_true t k

private lemma sum_star_mul_kantorPlaneWave (k₁ k₂ : Fin 10) :
    (∑ n : ZMod 10, star (kantorPlaneWave k₁ n) * kantorPlaneWave k₂ n) =
      if k₁ = k₂ then (10 : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have hterm : ∀ n : ZMod 10, star (kantorPlaneWave k₁ n) * kantorPlaneWave k₁ n = 1 := by
      intro n
      have hc := Complex.conj_mul' (kantorPlaneWave k₁ n)
      rw [norm_kantorPlaneWave] at hc
      simpa [RCLike.star_def] using hc
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
    simp
  · set r : ℂ := star (kantorRoot k₁) * kantorRoot k₂
    have hr10 : r ^ 10 = 1 := by
      simp only [r, mul_pow, ← star_pow, kantorRoot_pow_ten, star_one, one_mul]
    have hr_ne : r ≠ 1 := by
      intro hr1
      have hroot : kantorRoot k₂ = kantorRoot k₁ := by
        have hc : kantorRoot k₁ * star (kantorRoot k₁) = 1 := by
          have h' := Complex.mul_conj' (kantorRoot k₁)
          rw [norm_kantorRoot] at h'
          simpa [RCLike.star_def] using h'
        calc
          kantorRoot k₂ = (kantorRoot k₁ * star (kantorRoot k₁)) * kantorRoot k₂ := by
            rw [hc, one_mul]
          _ = kantorRoot k₁ * r := by ring
          _ = kantorRoot k₁ := by rw [hr1, mul_one]
      have hdiv : kantorRoot k₂ / kantorRoot k₁ = 1 := by
        rw [hroot, div_self]
        intro h0; have := norm_kantorRoot k₁; rw [h0, norm_zero] at this; norm_num at this
      have hexp : Complex.exp (((((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℂ) / 10) *
          (2 * Real.pi * Complex.I)) = 1 := by
        rw [kantorRoot_def, kantorRoot_def, ← Complex.exp_sub] at hdiv
        convert hdiv using 2; push_cast; ring
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨m, hm⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hq : ((((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℂ) / 10) = (m : ℂ) :=
        mul_right_cancel₀ h2piI hm
      have hintC : (((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℂ) = ((10 * m : ℤ) : ℂ) := by
        push_cast at hq ⊢; linear_combination 10 * hq
      have hint : (k₂.val : ℤ) - (k₁.val : ℤ) = 10 * m := by exact_mod_cast hintC
      have hk1 : (k₁.val : ℤ) < 10 := Int.ofNat_lt.mpr k₁.isLt
      have hk2 : (k₂.val : ℤ) < 10 := Int.ofNat_lt.mpr k₂.isLt
      exact h (Fin.ext (by omega))
    have hsum : (∑ n : ZMod 10, star (kantorPlaneWave k₁ n) * kantorPlaneWave k₂ n) =
        ∑ j ∈ Finset.range 10, r ^ j := by
      have heq : (∑ n : ZMod 10, star (kantorPlaneWave k₁ n) * kantorPlaneWave k₂ n) =
          ∑ j : Fin 10, r ^ j.val := by
        refine Finset.sum_equiv (ZMod.finEquiv 10).symm (fun _ ↦ by simp) fun j _ ↦ ?_
        rw [kantorPlaneWave_eq_root_pow, kantorPlaneWave_eq_root_pow, star_pow, ← mul_pow]; rfl
      rw [heq, ← Fin.sum_univ_eq_sum_range (fun j ↦ r ^ j) 10]
    rw [hsum]
    have hgeom : (r - 1) * (∑ j ∈ Finset.range 10, r ^ j) = 0 := by
      rw [mul_comm, geom_sum_mul, hr10, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hr_ne)

/-- Exact orthonormality of the 20 normalized Bloch eigenstates under `innerProd`. -/
theorem innerProd_kantorBlochState (k₁ k₂ : Fin 10) (s₁ s₂ : Bool) :
    innerProd (kantorBlochState k₁ s₁) (kantorBlochState k₂ s₂) =
      if k₁ = k₂ ∧ s₁ = s₂ then 1 else 0 := by
  rw [innerProd_def, Fintype.sum_sum_type]
  have hline :
      (∑ l : KantorLine,
        star (kantorBlochState k₁ s₁ (Sum.inr l)) * kantorBlochState k₂ s₂ (Sum.inr l)) =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) ^ 2 *
        (star ((if s₁ then (-1 : ℂ) else 1) * kantorUnitPhase k₁) *
          ((if s₂ then (-1 : ℂ) else 1) * kantorUnitPhase k₂)) *
        (∑ n : ZMod 10, star (kantorPlaneWave k₁ n) * kantorPlaneWave k₂ n) := by
    have heq :
        (∑ l : KantorLine,
          star (kantorBlochState k₁ s₁ (Sum.inr l)) * kantorBlochState k₂ s₂ (Sum.inr l)) =
        ∑ n : ZMod 10,
          star (kantorBlochState k₁ s₁ (Sum.inr ⟨n⟩)) * kantorBlochState k₂ s₂ (Sum.inr ⟨n⟩) :=
      Fintype.sum_equiv (Configuration.CyclicLine.equiv 10 kantorDiffSet) _ _ (fun _ ↦ rfl)
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [kantorBlochState_inr, map_mul, RCLike.star_def, Complex.conj_ofReal]; ring
  have hpt :
      (∑ n : KantorPoint,
        star (kantorBlochState k₁ s₁ (Sum.inl n)) * kantorBlochState k₂ s₂ (Sum.inl n)) =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) ^ 2 *
        (∑ n : ZMod 10, star (kantorPlaneWave k₁ n) * kantorPlaneWave k₂ n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [kantorBlochState_inl, map_mul, RCLike.star_def, Complex.conj_ofReal]; ring
  rw [hpt, hline, sum_star_mul_kantorPlaneWave]
  have hsq : ((1 / Real.sqrt 20 : ℝ) : ℂ) ^ 2 = (1 / 20 : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  rw [hsq]
  by_cases hk : k₁ = k₂
  · subst hk
    have hu : (starRingEnd ℂ) (kantorUnitPhase k₁) * kantorUnitPhase k₁ = 1 := by
      simpa [norm_kantorUnitPhase] using Complex.conj_mul' (kantorUnitPhase k₁)
    cases s₁ <;> cases s₂ <;> simp [hu] <;> norm_num
  · simp [hk]

/-- The 20 Bloch eigenstates are linearly independent over `ℂ`. -/
theorem linearIndependent_kantorBlochState :
    LinearIndependent ℂ (fun p : Fin 10 × Bool ↦ kantorBlochState p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have h0 : innerProd (kantorBlochState q.1 q.2)
      (∑ p : Fin 10 × Bool, c p • kantorBlochState p.1 p.2) = 0 := by
    rw [hc]; simp [innerProd_def]
  have hlin : innerProd (kantorBlochState q.1 q.2)
      (∑ p : Fin 10 × Bool, c p • kantorBlochState p.1 p.2) =
      ∑ p : Fin 10 × Bool, c p * innerProd (kantorBlochState q.1 q.2)
        (kantorBlochState p.1 p.2) := by
    simp only [innerProd_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hlin] at h0
  have hpick : (∑ p : Fin 10 × Bool,
      c p * innerProd (kantorBlochState q.1 q.2) (kantorBlochState p.1 p.2)) = c q := by
    rw [Finset.sum_eq_single q]
    · simp [innerProd_kantorBlochState]
    · intro p _ hp
      have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
      simp [innerProd_kantorBlochState, hne]
    · intro hmem; exact absurd (Finset.mem_univ q) hmem
  rwa [hpick] at h0

/-- The 20 Bloch eigenstates span `KantorPoint ⊕ KantorLine → ℂ`. -/
theorem span_kantorBlochState_eq_top :
    Submodule.span ℂ (Set.range fun p : Fin 10 × Bool ↦ kantorBlochState p.1 p.2) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card linearIndependent_kantorBlochState,
    Module.finrank_fintype_fun_eq_card, kantor_card_levi]
  simp

/-- Complete spectral characterization of Kantor's cyclic $10_3$ tight-binding Hamiltonian:
for any real hopping `t`, the eigenvalues of `tightBindingOp KantorPoint KantorLine (t : ℂ)`
are precisely `±t |f_k|` (`k ∈ {0, ..., 9}`). -/
theorem kantor_hasEigenvalue_iff (t : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (tightBindingOp KantorPoint KantorLine (t : ℂ)) E ↔
      ∃ k : Fin 10,
        E = ((t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) ∨
        E = (-(t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) := by
  constructor
  · intro hE
    rw [Module.End.hasEigenvalue_iff] at hE
    obtain ⟨ψ, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
    rw [Module.End.mem_eigenspace_iff] at hψ_mem
    have hex : ∃ p : Fin 10 × Bool, innerProd (kantorBlochState p.1 p.2) ψ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_left : ∀ φ ∈ Submodule.span ℂ
          (Set.range fun p : Fin 10 × Bool ↦ kantorBlochState p.1 p.2), innerProd φ ψ = 0 := by
        intro φ hφ
        induction hφ using Submodule.span_induction with
        | mem x hx => rcases hx with ⟨p, rfl⟩; exact hall p
        | zero => simp [innerProd_def]
        | add x y _ _ hx hy =>
          have : innerProd (x + y) ψ = innerProd x ψ + innerProd y ψ := by
            simp only [innerProd_def, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
          rw [this, hx, hy, add_zero]
        | smul a x _ hx =>
          have : innerProd (a • x) ψ = star a * innerProd x ψ := by
            simp only [innerProd_def, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
          rw [this, hx, mul_zero]
      have hself : innerProd ψ ψ = 0 := hzero_left ψ (by rw [span_kantorBlochState_eq_top]; trivial)
      rw [innerProd_self_eq_sqNorm, Complex.ofReal_eq_zero, sqNorm_def] at hself
      have hzero : ∀ v, ‖ψ v‖ ^ 2 = 0 := fun v ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg _).mp hself v (Finset.mem_univ v)
      exact hψ_ne (funext fun v ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero v)))
    rcases hex with ⟨⟨k, sgn⟩, hinner⟩
    have hsa := innerProd_tightBindingOp_selfAdjoint t (kantorBlochState k sgn) ψ
    rw [hψ_mem, tightBindingOp_kantorBlochState] at hsa
    have hL : innerProd (kantorBlochState k sgn) (E • ψ) =
        E * innerProd (kantorBlochState k sgn) ψ := by
      simp only [innerProd_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hR : innerProd (((kantorBlochEnergy t k sgn : ℝ) : ℂ) • kantorBlochState k sgn) ψ =
        ((kantorBlochEnergy t k sgn : ℝ) : ℂ) * innerProd (kantorBlochState k sgn) ψ := by
      simp only [innerProd_def, Pi.smul_apply, smul_eq_mul, map_mul, RCLike.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hL, hR] at hsa
    have hEq : E = ((kantorBlochEnergy t k sgn : ℝ) : ℂ) := mul_right_cancel₀ hinner hsa
    refine ⟨k, ?_⟩
    cases sgn
    · right; simpa [kantorBlochEnergy_def] using hEq
    · left; simpa [kantorBlochEnergy_def] using hEq
  · rintro ⟨k, rfl | rfl⟩
    · rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have hmem : kantorBlochState k true ∈
          Module.End.eigenspace (tightBindingOp KantorPoint KantorLine (t : ℂ))
            ((t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]; exact tightBindingOp_kantorBlochState_true t k
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 := innerProd_kantorBlochState k k true true
      rw [hmem] at h1; simp [innerProd_def] at h1
    · rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have hmem : kantorBlochState k false ∈
          Module.End.eigenspace (tightBindingOp KantorPoint KantorLine (t : ℂ))
            (-(t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]; exact tightBindingOp_kantorBlochState_false t k
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 := innerProd_kantorBlochState k k false false
      rw [hmem] at h1; simp [innerProd_def] at h1

end BlochWaves

section BlochSignErratum

/-- The literal `+` Bloch state written with `+ e^{i θ_k}` on the line sublattice:
`|\psi_k^+\rangle_{\mathrm{lit}} = (1 / \sqrt{20}) \sum_n e^{i 2\pi k n / 10} (|p_n\rangle +
e^{i\theta_k} |l_n\rangle)`. -/
noncomputable def kantorBlochStateLiteralPlus (k : Fin 10) : KantorPoint ⊕ KantorLine → ℂ :=
  kantorBlochState k false

lemma kantorBlochStateLiteralPlus_def (k : Fin 10) :
    kantorBlochStateLiteralPlus k = kantorBlochState k false := by rfl

/-- Erratum for the sign in the final Bloch eigenstate formula: for any `t > 0` and any
quasimomentum `k : Fin 10`, the literal `+e^{iθ_k}` state is an exact eigenstate with eigenvalue
`-t |f_k|`, and is NOT an eigenstate with eigenvalue `+t |f_k|`. -/
theorem kantor_bloch_literal_sign_erratum {t : ℝ} (ht : 0 < t) (k : Fin 10) :
    tightBindingOp KantorPoint KantorLine (t : ℂ) (kantorBlochStateLiteralPlus k) =
        (-(t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) • kantorBlochStateLiteralPlus k ∧
      tightBindingOp KantorPoint KantorLine (t : ℂ) (kantorBlochStateLiteralPlus k) ≠
        ((t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) • kantorBlochStateLiteralPlus k := by
  rw [kantorBlochStateLiteralPlus_def]
  refine ⟨tightBindingOp_kantorBlochState_false t k, ?_⟩
  rw [tightBindingOp_kantorBlochState_false t k]
  intro heq
  have hval := congrFun heq (Sum.inl 0)
  simp only [Pi.smul_apply, smul_eq_mul, kantorBlochState_inl, kantorPlaneWave_zero,
    mul_one] at hval
  have hpos : (0 : ℝ) < t * ‖kantorStructureFactor k‖ :=
    mul_pos ht (kantorStructureFactor_norm_pos k)
  have hsqrt : ((1 / Real.sqrt 20 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hreal : -(t * ‖kantorStructureFactor k‖) = t * ‖kantorStructureFactor k‖ := by
    exact_mod_cast mul_right_cancel₀ hsqrt hval
  linarith

end BlochSignErratum

section ProjectiveRealizability

private def kantorRealPtInt : KantorPoint → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![0, -6, 1]
  | 5 => ![1, 1, 1]
  | 6 => ![40, -2, 7]
  | 7 => ![8, -10, 11]
  | 8 => ![88, -10, 11]
  | 9 => ![8, 0, 1]

private def kantorRealLineInt (l : KantorLine) : Fin 3 → ℤ :=
  match l.shift with
  | 0 => ![0, 0, 1]
  | 1 => ![1, 0, 0]
  | 2 => ![1, -1, 0]
  | 3 => ![1, -1, -6]
  | 4 => ![7, -1, -6]
  | 5 => ![3, 11, -14]
  | 6 => ![1, -8, -8]
  | 7 => ![0, 11, 10]
  | 8 => ![1, 0, -8]
  | 9 => ![0, 1, 0]

private def vecIntToReal (v : Fin 3 → ℤ) : Fin 3 → ℝ := fun i ↦ (v i : ℝ)

private lemma vecIntToReal_ne_zero {v : Fin 3 → ℤ} (hv : v ≠ 0) : vecIntToReal v ≠ 0 := by
  intro h; apply hv; ext i
  have hi : (v i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

private lemma kantorRealPtInt_ne_zero : ∀ p : KantorPoint, kantorRealPtInt p ≠ 0 := by decide

private lemma kantorRealLineInt_ne_zero : ∀ l : KantorLine, kantorRealLineInt l ≠ 0 := by
  rintro ⟨s⟩; revert s; decide

/-- Explicit realization of the 10 points of Kantor's cyclic $10_3$ configuration in
`ℙ ℝ (Fin 3 → ℝ)`. -/
noncomputable def kantorRealPt (p : KantorPoint) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (vecIntToReal (kantorRealPtInt p))
    (vecIntToReal_ne_zero (kantorRealPtInt_ne_zero p))

/-- Explicit realization of the 10 straight lines of Kantor's cyclic $10_3$ configuration in
`ℙ ℝ (Fin 3 → ℝ)`. -/
noncomputable def kantorRealLine (l : KantorLine) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (vecIntToReal (kantorRealLineInt l))
    (vecIntToReal_ne_zero (kantorRealLineInt_ne_zero l))

private lemma kantorRealPt_eq_mk (p : KantorPoint) :
    kantorRealPt p = Projectivization.mk ℝ (vecIntToReal (kantorRealPtInt p))
      (vecIntToReal_ne_zero (kantorRealPtInt_ne_zero p)) := by rfl

private lemma kantorRealLine_eq_mk (l : KantorLine) :
    kantorRealLine l = Projectivization.mk ℝ (vecIntToReal (kantorRealLineInt l))
      (vecIntToReal_ne_zero (kantorRealLineInt_ne_zero l)) := by rfl

private lemma projectivization_mk_vecIntToReal_ne {u v : Fin 3 → ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hcross : u 0 * v 1 ≠ u 1 * v 0 ∨ u 0 * v 2 ≠ u 2 * v 0 ∨ u 1 * v 2 ≠ u 2 * v 1) :
    Projectivization.mk ℝ (vecIntToReal u) (vecIntToReal_ne_zero hu) ≠
      Projectivization.mk ℝ (vecIntToReal v) (vecIntToReal_ne_zero hv) := by
  rw [ne_eq, Projectivization.mk_eq_mk_iff']
  rintro ⟨c, hc⟩
  have h0 : c * (v 0 : ℝ) = (u 0 : ℝ) := congrFun hc 0
  have h1 : c * (v 1 : ℝ) = (u 1 : ℝ) := congrFun hc 1
  have h2 : c * (v 2 : ℝ) = (u 2 : ℝ) := congrFun hc 2
  rcases hcross with h01 | h02 | h12
  · exact h01 (by exact_mod_cast (show (u 0 : ℝ) * (v 1 : ℝ) = (u 1 : ℝ) * (v 0 : ℝ) by
      rw [← h0, ← h1]; ring))
  · exact h02 (by exact_mod_cast (show (u 0 : ℝ) * (v 2 : ℝ) = (u 2 : ℝ) * (v 0 : ℝ) by
      rw [← h0, ← h2]; ring))
  · exact h12 (by exact_mod_cast (show (u 1 : ℝ) * (v 2 : ℝ) = (u 2 : ℝ) * (v 1 : ℝ) by
      rw [← h1, ← h2]; ring))

private lemma kantorRealPtInt_cross_ne :
    ∀ p q : KantorPoint, p ≠ q →
      kantorRealPtInt p 0 * kantorRealPtInt q 1 ≠ kantorRealPtInt p 1 * kantorRealPtInt q 0 ∨
      kantorRealPtInt p 0 * kantorRealPtInt q 2 ≠ kantorRealPtInt p 2 * kantorRealPtInt q 0 ∨
      kantorRealPtInt p 1 * kantorRealPtInt q 2 ≠ kantorRealPtInt p 2 * kantorRealPtInt q 1 := by
  decide

private lemma kantorRealLineInt_cross_ne :
    ∀ s₁ s₂ : ZMod 10, s₁ ≠ s₂ →
      kantorRealLineInt ⟨s₁⟩ 0 * kantorRealLineInt ⟨s₂⟩ 1 ≠
        kantorRealLineInt ⟨s₁⟩ 1 * kantorRealLineInt ⟨s₂⟩ 0 ∨
      kantorRealLineInt ⟨s₁⟩ 0 * kantorRealLineInt ⟨s₂⟩ 2 ≠
        kantorRealLineInt ⟨s₁⟩ 2 * kantorRealLineInt ⟨s₂⟩ 0 ∨
      kantorRealLineInt ⟨s₁⟩ 1 * kantorRealLineInt ⟨s₂⟩ 2 ≠
        kantorRealLineInt ⟨s₁⟩ 2 * kantorRealLineInt ⟨s₂⟩ 1 := by
  decide

/-- The 10 realized points of Kantor's configuration in `ℙ ℝ (Fin 3 → ℝ)` are pairwise distinct. -/
theorem kantorRealPt_injective : Function.Injective kantorRealPt := by
  intro p q h
  by_contra hne
  exact projectivization_mk_vecIntToReal_ne
    (kantorRealPtInt_ne_zero p) (kantorRealPtInt_ne_zero q)
    (kantorRealPtInt_cross_ne p q hne) h

/-- The 10 realized lines of Kantor's configuration in `ℙ ℝ (Fin 3 → ℝ)` are pairwise distinct. -/
theorem kantorRealLine_injective : Function.Injective kantorRealLine := by
  intro l₁ l₂ h
  by_contra hne
  have hs : l₁.shift ≠ l₂.shift := fun hs ↦ hne (Configuration.CyclicLine.ext hs)
  exact projectivization_mk_vecIntToReal_ne
    (kantorRealLineInt_ne_zero l₁) (kantorRealLineInt_ne_zero l₂)
    (kantorRealLineInt_cross_ne l₁.shift l₂.shift hs) h

private lemma kantorRealInt_dot_iff :
    ∀ (p : KantorPoint) (s : ZMod 10),
      kantorRealPtInt p 0 * kantorRealLineInt ⟨s⟩ 0 +
      kantorRealPtInt p 1 * kantorRealLineInt ⟨s⟩ 1 +
      kantorRealPtInt p 2 * kantorRealLineInt ⟨s⟩ 2 = 0 ↔
      p - s ∈ kantorDiffSet := by
  decide

/-- Exact incidence faithfulness: `kantorRealPt p ∈ kantorRealLine l ↔ p ∈ l` in the real
projective plane `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem kantorReal_mem_iff (p : KantorPoint) (l : KantorLine) :
    kantorRealPt p ∈ kantorRealLine l ↔ p ∈ l := by
  rcases l with ⟨s⟩
  rw [kantorRealPt_eq_mk, kantorRealLine_eq_mk, Configuration.ofField.mem_iff,
    Projectivization.orthogonal_mk]
  have hdot :
      vecIntToReal (kantorRealPtInt p) ⬝ᵥ vecIntToReal (kantorRealLineInt ⟨s⟩) =
        ((kantorRealPtInt p 0 * kantorRealLineInt ⟨s⟩ 0 +
          kantorRealPtInt p 1 * kantorRealLineInt ⟨s⟩ 1 +
          kantorRealPtInt p 2 * kantorRealLineInt ⟨s⟩ 2 : ℤ) : ℝ) := by
    simp [dotProduct, Fin.sum_univ_three, vecIntToReal, add_assoc]
  rw [hdot, Int.cast_eq_zero]
  exact kantorRealInt_dot_iff p s

private def det3Int (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

private lemma kantorRealPtInt_det_eq_zero_imp :
    ∀ p q r : KantorPoint, p ≠ q → p ≠ r → q ≠ r →
      det3Int (kantorRealPtInt p) (kantorRealPtInt q) (kantorRealPtInt r) = 0 →
      ∃ s : ZMod 10, p - s ∈ kantorDiffSet ∧ q - s ∈ kantorDiffSet ∧ r - s ∈ kantorDiffSet := by
  decide

/-- Zero accidental collinearities: any three distinct Kantor points whose images in
`ℙ ℝ (Fin 3 → ℝ)` are collinear already lie on one of the 10 lines of Kantor's configuration. -/
theorem kantorReal_no_extra_collinear {p q r : KantorPoint}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcol : Configuration.CollinearTriple (ℙ ℝ (Fin 3 → ℝ))
      (kantorRealPt p) (kantorRealPt q) (kantorRealPt r)) :
    ∃ l : KantorLine, p ∈ l ∧ q ∈ l ∧ r ∈ l := by
  rw [kantorRealPt_eq_mk, kantorRealPt_eq_mk, kantorRealPt_eq_mk,
    Configuration.ofField.collinearTriple_mk_iff_det_eq_zero] at hcol
  have hdet :
      Matrix.det (Matrix.of ![vecIntToReal (kantorRealPtInt p),
        vecIntToReal (kantorRealPtInt q), vecIntToReal (kantorRealPtInt r)]) =
      ((det3Int (kantorRealPtInt p) (kantorRealPtInt q) (kantorRealPtInt r) : ℤ) : ℝ) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vecIntToReal, det3Int]
    push_cast; ring
  rw [hdet, Int.cast_eq_zero] at hcol
  rcases kantorRealPtInt_det_eq_zero_imp p q r hpq hpr hqr hcol with ⟨s, hp, hq, hr⟩
  exact ⟨⟨s⟩, hp, hq, hr⟩

/-- Formal disproof of the claim that Kantor's cyclic $10_3$ configuration cannot be realized by
straight lines in $\mathbb{R}\mathbb{P}^2$: there exists an injective, incidence-faithful
embedding into `ℙ ℝ (Fin 3 → ℝ)` with zero accidental collinearities. -/
theorem kantor_realizable_in_RP2 :
    ∃ (fP : KantorPoint → ℙ ℝ (Fin 3 → ℝ)) (fL : KantorLine → ℙ ℝ (Fin 3 → ℝ)),
      Function.Injective fP ∧ Function.Injective fL ∧
      (∀ p l, fP p ∈ fL l ↔ p ∈ l) ∧
      (∀ p q r, p ≠ q → p ≠ r → q ≠ r →
        Configuration.CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) (fP p) (fP q) (fP r) →
        ∃ l : KantorLine, p ∈ l ∧ q ∈ l ∧ r ∈ l) :=
  ⟨kantorRealPt, kantorRealLine, kantorRealPt_injective, kantorRealLine_injective,
    kantorReal_mem_iff, fun _ _ _ hpq hpr hqr hcol ↦
      kantorReal_no_extra_collinear hpq hpr hqr hcol⟩

private lemma norm_eq_one_of_pow_ten_eq_one {z : ℂ} (hz : z ^ 10 = 1) : ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ 10 = 1 := by rw [← norm_pow, hz, norm_one]
  have hge : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith [pow_two_nonneg (‖z‖ - 1),
    show ‖z‖ ^ 10 - 1 = (‖z‖ - 1) * (1 + ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 + ‖z‖ ^ 4 +
      ‖z‖ ^ 5 + ‖z‖ ^ 6 + ‖z‖ ^ 7 + ‖z‖ ^ 8 + ‖z‖ ^ 9) by ring,
    pow_nonneg hge 2, pow_nonneg hge 3, pow_nonneg hge 4, pow_nonneg hge 5,
    pow_nonneg hge 6, pow_nonneg hge 7, pow_nonneg hge 8, pow_nonneg hge 9]

private lemma no_three_tenth_roots_sum_zero {r₀ r₁ r₂ : ℂ}
    (h0 : r₀ ^ 10 = 1) (h1 : r₁ ^ 10 = 1) (h2 : r₂ ^ 10 = 1)
    (hsum : r₀ + r₁ + r₂ = 0) : False := by
  have hr0 : r₀ ≠ 0 := by
    intro hz; rw [hz, zero_pow (by norm_num)] at h0; exact zero_ne_one h0
  set u : ℂ := r₁ / r₀
  set v : ℂ := r₂ / r₀
  have hu10 : u ^ 10 = 1 := by simp [u, div_pow, h0, h1]
  have hv10 : v ^ 10 = 1 := by simp [v, div_pow, h0, h2]
  have huv : 1 + u + v = 0 := by
    have : (r₀ + r₁ + r₂) / r₀ = 0 := by rw [hsum, zero_div]
    rwa [add_div, add_div, div_self hr0] at this
  have h1u_conj : (1 + u) * star (1 + u) = 1 := by
    have h := Complex.mul_conj' v
    rw [norm_eq_one_of_pow_ten_eq_one hv10, show v = -(1 + u) by linear_combination huv,
      map_neg, neg_mul_neg] at h
    simpa [RCLike.star_def] using h
  have hu_conj : u * star u = 1 := by
    have h := Complex.mul_conj' u
    rw [norm_eq_one_of_pow_ten_eq_one hu10] at h
    simpa [RCLike.star_def] using h
  have hquad : u ^ 2 + u + 1 = 0 := by
    rw [star_add, star_one] at h1u_conj
    linear_combination u * h1u_conj - (1 + u) * hu_conj
  have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hquad
  have hu1 : u = 1 := by
    have : u ^ 10 = u * (u ^ 3) ^ 3 := by ring
    rw [hu10, hu3, one_pow, mul_one] at this; exact this.symm
  rw [hu1] at hquad; norm_num at hquad

private lemma kantor_no_cyclic_matrix_one {T : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : T ^ 10 = 1) (v₀ : Fin 3 → ℂ)
    (h012 : Matrix.det (Matrix.of ![v₀, T *ᵥ v₀, (T ^ 2) *ᵥ v₀]) ≠ 0) :
    Matrix.det (Matrix.of ![v₀, T *ᵥ v₀, (T ^ 3) *ᵥ v₀]) ≠ 0 := by
  intro h013
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![v₀, T *ᵥ v₀, (T ^ 2) *ᵥ v₀]
  let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![v₀, T *ᵥ v₀, (T ^ 3) *ᵥ v₀]
  have hlinM : ∀ a : Fin 3 → ℂ, a ᵥ* M = 0 → a = 0 := by
    intro a ha
    have hmul : a ᵥ* (M * M⁻¹) = 0 := by rw [← Matrix.vecMul_vecMul, ha, Matrix.zero_vecMul]
    rwa [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h012), Matrix.vecMul_one] at hmul
  have hexN : ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ a ᵥ* N = 0 := by
    have hdetT : Nᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h013
    obtain ⟨a, ha_ne, haT⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Nᵀ)).mpr hdetT
    exact ⟨a, ha_ne, by rwa [Matrix.mulVec_transpose] at haT⟩
  rcases hexN with ⟨a, ha_ne, haN⟩
  have ha2_ne : a 2 ≠ 0 := by
    intro ha2
    have haM : a ᵥ* M = 0 := by
      ext j
      have hj := congrFun haN j
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M, N, ha2] using hj
    exact ha_ne (hlinM a haM)
  set c₀ : ℂ := -(a 0 / a 2)
  set c₁ : ℂ := -(a 1 / a 2)
  have hT3 : (T ^ 3) *ᵥ v₀ = c₀ • v₀ + c₁ • (T *ᵥ v₀) := by
    ext j
    have hj := congrFun haN j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, N, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, c₁]
    field_simp [ha2_ne]
    linear_combination hj
  let P : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C c₁ * Polynomial.X - Polynomial.C c₀
  have hdegCX : (Polynomial.C c₁ * Polynomial.X : Polynomial ℂ).degree <
      (Polynomial.X ^ 3 : Polynomial ℂ).degree := by
    calc
      (Polynomial.C c₁ * Polynomial.X : Polynomial ℂ).degree ≤
          (Polynomial.C c₁).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
      _ < (Polynomial.X ^ 3 : Polynomial ℂ).degree := by rw [Polynomial.degree_X_pow]; norm_num
  have hdeg_sub :
      (Polynomial.X ^ 3 - Polynomial.C c₁ * Polynomial.X : Polynomial ℂ).degree = 3 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdegCX, Polynomial.degree_X_pow]; rfl
  have hP_monic : P.Monic :=
    ((Polynomial.monic_X_pow 3).sub_of_left hdegCX).sub_of_left
      (lt_of_le_of_lt Polynomial.degree_C_le (by rw [hdeg_sub]; norm_num))
  have hP_deg : P.natDegree = 3 := by
    have hd : P.degree = 3 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt
        (lt_of_le_of_lt Polynomial.degree_C_le (by rw [hdeg_sub]; norm_num)), hdeg_sub]
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hP_v0 : (Polynomial.aeval T P) *ᵥ v₀ = 0 := by
    simp only [P, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, hT3]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  let Q : Polynomial ℂ := (Polynomial.X ^ 10 - 1) /ₘ P
  let R : Polynomial ℂ := (Polynomial.X ^ 10 - 1) %ₘ P
  have hdiv : R + P * Q = Polynomial.X ^ 10 - 1 :=
    Polynomial.modByMonic_add_div (Polynomial.X ^ 10 - 1) P
  have hR_deg : R.degree < (3 : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ 10 - 1) hP_monic
    rwa [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg] at hlt
  have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X +
      Polynomial.C (R.coeff 2) * Polynomial.X ^ 2 := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_X_pow]
    | 2 => simp [Polynomial.coeff_X_pow]
    | n + 3 =>
      have hgt : R.degree < ((n + 3 : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hR_deg (by exact_mod_cast Nat.le_add_left 3 n)
      rw [Polynomial.coeff_eq_zero_of_degree_lt hgt]
      simp
  have hR_v0 : (Polynomial.aeval T R) *ᵥ v₀ = 0 := by
    have h10 : (Polynomial.aeval T (Polynomial.X ^ 10 - (1 : Polynomial ℂ))) *ᵥ v₀ = 0 := by
      simp [map_sub, map_pow, hT]
    have hPQ : (Polynomial.aeval T (P * Q)) *ᵥ v₀ = 0 := by
      rw [mul_comm P Q, map_mul, ← Matrix.mulVec_mulVec, hP_v0, Matrix.mulVec_zero]
    rw [← hdiv, map_add, Matrix.add_mulVec, hPQ, add_zero] at h10
    exact h10
  have hR_zero : R = 0 := by
    have haM : (![R.coeff 0, R.coeff 1, R.coeff 2] : Fin 3 → ℂ) ᵥ* M = 0 := by
      ext j
      have hj := congrFun hR_v0 j
      rw [hR_eq] at hj
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hj
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.zero_apply]
      linear_combination hj
    have hc := hlinM _ haM
    rw [hR_eq, show R.coeff 0 = 0 from congrFun hc 0, show R.coeff 1 = 0 from congrFun hc 1,
      show R.coeff 2 = 0 from congrFun hc 2]
    simp
  have hdvd : P * Q = Polynomial.X ^ 10 - 1 := by rwa [hR_zero, zero_add] at hdiv
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 3 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hP_deg]
  obtain ⟨r₀, r₁, r₂, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hP_prod : P = (Polynomial.X - Polynomial.C r₀) *
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have hprod := hsplits.eq_prod_roots_of_monic hP_monic
    rw [hroots] at hprod; simpa [mul_assoc] using hprod
  have hroot10 : ∀ z : ℂ, Polynomial.eval z P = 0 → z ^ 10 = 1 := by
    intro z hz
    have h := congrArg (Polynomial.eval z) hdvd
    simp only [Polynomial.eval_mul, hz, zero_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at h
    exact sub_eq_zero.mp h.symm
  have hcoeff2 : P.coeff 2 = -(r₀ + r₁ + r₂) := by
    rw [hP_prod, show (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) =
        Polynomial.X ^ 3 - Polynomial.C (r₀ + r₁ + r₂) * Polynomial.X ^ 2 +
          Polynomial.C (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) * Polynomial.X -
          Polynomial.C (r₀ * r₁ * r₂) by simp only [map_add, map_mul]; ring]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hcoeff2_zero : P.coeff 2 = 0 := by simp [P, Polynomial.coeff_X_pow]
  exact no_three_tenth_roots_sum_zero
    (hroot10 r₀ (by rw [hP_prod]; simp))
    (hroot10 r₁ (by rw [hP_prod]; simp))
    (hroot10 r₂ (by rw [hP_prod]; simp))
    (by linear_combination hcoeff2 - hcoeff2_zero)

/-- Sharp repair for projective $\mathbb{Z}_{10}$ symmetry breaking: no projective collineation
`[T] ∈ PGL(3, ℂ)` of order dividing `10` (`T^10 = c • 1`, `c ≠ 0`) can generate a Kantor orbit
`v_n = T^n v₀` in which `v₀, v₁, v₂` are non-collinear while `v₀, v₁, v₃` are collinear. -/
theorem kantor_no_cyclic_projective_realization (T : Matrix (Fin 3) (Fin 3) ℂ)
    {c : ℂ} (hc : c ≠ 0) (hT : T ^ 10 = c • 1) (v₀ : Fin 3 → ℂ)
    (h012 : Matrix.det (Matrix.of ![v₀, T *ᵥ v₀, (T ^ 2) *ᵥ v₀]) ≠ 0) :
    Matrix.det (Matrix.of ![v₀, T *ᵥ v₀, (T ^ 3) *ᵥ v₀]) ≠ 0 := by
  set α : ℂ := Complex.exp (Complex.log c / 10)
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hα10 : α ^ 10 = c := by
    rw [show α = Complex.exp (Complex.log c / 10) from rfl, ← Complex.exp_nat_mul]
    rw [show (10 : ℕ) * (Complex.log c / 10) = Complex.log c by push_cast; ring]
    exact Complex.exp_log hc
  set T' : Matrix (Fin 3) (Fin 3) ℂ := α⁻¹ • T
  have hT'10 : T' ^ 10 = 1 := by
    rw [show T' = α⁻¹ • T from rfl, smul_pow, hT, smul_smul, inv_pow, hα10, inv_mul_cancel₀ hc,
      one_smul]
  have hdet_scale : ∀ (k : ℕ),
      Matrix.det (Matrix.of ![v₀, T' *ᵥ v₀, (T' ^ k) *ᵥ v₀]) =
        (α⁻¹) ^ (1 + k) * Matrix.det (Matrix.of ![v₀, T *ᵥ v₀, (T ^ k) *ᵥ v₀]) := by
    intro k
    have h1 : T' *ᵥ v₀ = α⁻¹ • (T *ᵥ v₀) := by simp [T', Matrix.smul_mulVec]
    have hk : (T' ^ k) *ᵥ v₀ = (α⁻¹) ^ k • ((T ^ k) *ᵥ v₀) := by
      simp [T', smul_pow, Matrix.smul_mulVec]
    rw [h1, hk]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
      pow_add, pow_one]
    ring
  have h012' : Matrix.det (Matrix.of ![v₀, T' *ᵥ v₀, (T' ^ 2) *ᵥ v₀]) ≠ 0 := by
    rw [hdet_scale 2]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hα_ne)) h012
  have h013' := kantor_no_cyclic_matrix_one hT'10 v₀ h012'
  rw [hdet_scale 3] at h013'
  exact right_ne_zero_of_mul h013'

/-- Projective-plane formulation of $\mathbb{Z}_{10}$ symmetry breaking in `ℙ ℂ (Fin 3 → ℂ)`:
for any projective collineation `collineationOfMatrix A` of order dividing `10` (`A^10 = c • 1`),
if `p₀, A · p₀, A² · p₀` form a triangle then `p₀, A · p₀, A³ · p₀` cannot be collinear. -/
theorem kantor_no_cyclic_collineation_realization
    (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) {c : ℂ} (hc : c ≠ 0) (hA : A.val ^ 10 = c • 1)
    (p₀ : ℙ ℂ (Fin 3 → ℂ))
    (htri : Configuration.IsTriangle (ℙ ℂ (Fin 3 → ℂ)) p₀
      ((Configuration.ofField.collineationOfMatrix A).pointEquiv p₀)
      (((Configuration.ofField.collineationOfMatrix A) ^ 2).pointEquiv p₀)) :
    ¬ Configuration.CollinearTriple (ℙ ℂ (Fin 3 → ℂ)) p₀
      ((Configuration.ofField.collineationOfMatrix A).pointEquiv p₀)
      (((Configuration.ofField.collineationOfMatrix A) ^ 3).pointEquiv p₀) := by
  have hv0 : p₀.rep ≠ 0 := Projectivization.rep_ne_zero p₀
  have hinvA : A⁻¹.val * A.val = 1 := congrArg Units.val (inv_mul_cancel A)
  have hmulA : A.val * A⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel A)
  have hcommA : Commute A⁻¹.val A.val := by rw [Commute, SemiconjBy, hinvA, hmulA]
  have hv_pow : ∀ k : ℕ, (A.val ^ k) *ᵥ p₀.rep ≠ 0 := by
    intro k h
    have := congrArg ((A⁻¹.val ^ k) *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, ← hcommA.mul_pow, hinvA, one_pow, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact hv0 this
  have hv1 : A.val *ᵥ p₀.rep ≠ 0 := by simpa using hv_pow 1
  have hp0 : p₀ = Projectivization.mk ℂ p₀.rep hv0 := (Projectivization.mk_rep p₀).symm
  have hp1 : (Configuration.ofField.collineationOfMatrix A).pointEquiv p₀ =
      Projectivization.mk ℂ (A.val *ᵥ p₀.rep) hv1 := by
    conv_lhs => rw [hp0]
    exact Configuration.ofField.collineationOfMatrix_pointEquiv_mk A hv0
  have hp2 : ((Configuration.ofField.collineationOfMatrix A) ^ 2).pointEquiv p₀ =
      Projectivization.mk ℂ ((A.val ^ 2) *ᵥ p₀.rep) (hv_pow 2) := by
    rw [sq, Configuration.Collineation.mul_pointEquiv, Equiv.Perm.mul_apply, hp1,
      Configuration.ofField.collineationOfMatrix_pointEquiv_mk A hv1]
    congr 1; rw [Matrix.mulVec_mulVec, sq]
  have hp3 : ((Configuration.ofField.collineationOfMatrix A) ^ 3).pointEquiv p₀ =
      Projectivization.mk ℂ ((A.val ^ 3) *ᵥ p₀.rep) (hv_pow 3) := by
    rw [pow_succ', Configuration.Collineation.mul_pointEquiv, Equiv.Perm.mul_apply, hp2,
      Configuration.ofField.collineationOfMatrix_pointEquiv_mk A (hv_pow 2)]
    congr 1; rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [hp1, hp2] at htri
  nth_rw 1 [hp0] at htri
  rw [Configuration.ofField.isTriangle_mk_iff_det_ne_zero] at htri
  rw [hp1, hp3]
  nth_rw 1 [hp0]
  rw [Configuration.ofField.collinearTriple_mk_iff_det_eq_zero]
  exact kantor_no_cyclic_projective_realization A.val hc hA p₀.rep htri

end ProjectiveRealizability

section ComplexGaugeEquivalence

/-- Tight-binding Hamiltonian matrix on Kantor's cyclic $10_3$ Levi graph decorated by complex
Peierls / synthetic gauge phases `φ : KantorPoint → KantorLine → ℝ`:
`H_{p, l} = -t e^{i φ(p, l)}` and `H_{l, p} = -t e^{-i φ(p, l)}` for incident `p ∈ l`. -/
noncomputable def kantorGaugeMatrix (t : ℝ) (φ : KantorPoint → KantorLine → ℝ) :
    Matrix (KantorPoint ⊕ KantorLine) (KantorPoint ⊕ KantorLine) ℂ :=
  Matrix.of fun u v ↦
    match u, v with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 0
    | Sum.inl p, Sum.inr l =>
        if p ∈ l then -(t : ℂ) * Complex.exp (Complex.I * (φ p l : ℂ)) else 0
    | Sum.inr l, Sum.inl p =>
        if p ∈ l then -(t : ℂ) * Complex.exp (-(Complex.I * (φ p l : ℂ))) else 0

lemma kantorGaugeMatrix_def (t : ℝ) (φ : KantorPoint → KantorLine → ℝ) :
    kantorGaugeMatrix t φ =
      Matrix.of fun u v ↦
        match u, v with
        | Sum.inl _, Sum.inl _ => 0
        | Sum.inr _, Sum.inr _ => 0
        | Sum.inl p, Sum.inr l =>
            if p ∈ l then -(t : ℂ) * Complex.exp (Complex.I * (φ p l : ℂ)) else 0
        | Sum.inr l, Sum.inl p =>
            if p ∈ l then -(t : ℂ) * Complex.exp (-(Complex.I * (φ p l : ℂ))) else 0 := by rfl

/-- The complex-phase tight-binding matrix is Hermitian for every real hopping `t` and real
phase assignment `φ`. -/
theorem kantorGaugeMatrix_isHermitian (t : ℝ) (φ : KantorPoint → KantorLine → ℝ) :
    (kantorGaugeMatrix t φ).IsHermitian := by
  ext u v
  cases u with
  | inl p =>
    cases v with
    | inl p' => simp [kantorGaugeMatrix_def, Matrix.conjTranspose_apply]
    | inr l =>
      simp only [kantorGaugeMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply]
      split_ifs
      · simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I, neg_mul, neg_neg]
      · simp
  | inr l =>
    cases v with
    | inl p =>
      simp only [kantorGaugeMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply]
      split_ifs
      · simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I, neg_mul]
      · simp
    | inr l' => simp [kantorGaugeMatrix_def, Matrix.conjTranspose_apply]

/-- Linear operator `H_ℂ(t, φ)` on `KantorPoint ⊕ KantorLine → ℂ`. -/
noncomputable def kantorGaugeOp (t : ℝ) (φ : KantorPoint → KantorLine → ℝ) :
    Module.End ℂ (KantorPoint ⊕ KantorLine → ℂ) :=
  Matrix.toLin' (kantorGaugeMatrix t φ)

lemma kantorGaugeOp_def (t : ℝ) (φ : KantorPoint → KantorLine → ℝ) :
    kantorGaugeOp t φ = Matrix.toLin' (kantorGaugeMatrix t φ) := by rfl

@[simp]
lemma kantorGaugeOp_apply_inl (t : ℝ) (φ : KantorPoint → KantorLine → ℝ)
    (ψ : KantorPoint ⊕ KantorLine → ℂ) (p : KantorPoint) :
    kantorGaugeOp t φ ψ (Sum.inl p) =
      -(t : ℂ) * ∑ l : KantorLine,
        if p ∈ l then Complex.exp (Complex.I * (φ p l : ℂ)) * ψ (Sum.inr l) else 0 := by
  simp only [kantorGaugeOp_def, kantorGaugeMatrix_def, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp [mul_assoc]

@[simp]
lemma kantorGaugeOp_apply_inr (t : ℝ) (φ : KantorPoint → KantorLine → ℝ)
    (ψ : KantorPoint ⊕ KantorLine → ℂ) (l : KantorLine) :
    kantorGaugeOp t φ ψ (Sum.inr l) =
      -(t : ℂ) * ∑ p : KantorPoint,
        if p ∈ l then Complex.exp (-(Complex.I * (φ p l : ℂ))) * ψ (Sum.inl p) else 0 := by
  simp only [kantorGaugeOp_def, kantorGaugeMatrix_def, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp [mul_assoc]

/-- Diagonal unitary gauge transformation `U = diag(e^{i α(p)}, e^{i β(l)})` on
`KantorPoint ⊕ KantorLine → ℂ`. -/
noncomputable def kantorGaugeEquiv (α : KantorPoint → ℝ) (β : KantorLine → ℝ) :
    (KantorPoint ⊕ KantorLine → ℂ) ≃ₗ[ℂ] (KantorPoint ⊕ KantorLine → ℂ) where
  toFun ψ := Sum.elim
    (fun p ↦ Complex.exp (Complex.I * (α p : ℂ)) * ψ (Sum.inl p))
    (fun l ↦ Complex.exp (Complex.I * (β l : ℂ)) * ψ (Sum.inr l))
  map_add' ψ₁ ψ₂ := by ext u; cases u <;> simp [mul_add]
  map_smul' c ψ := by ext u; cases u <;> simp [mul_left_comm]
  invFun ψ := Sum.elim
    (fun p ↦ Complex.exp (-(Complex.I * (α p : ℂ))) * ψ (Sum.inl p))
    (fun l ↦ Complex.exp (-(Complex.I * (β l : ℂ))) * ψ (Sum.inr l))
  left_inv ψ := by
    ext u; cases u <;>
      simp [← mul_assoc, ← Complex.exp_add]
  right_inv ψ := by
    ext u; cases u <;>
      simp [← mul_assoc, ← Complex.exp_add]

@[simp]
lemma kantorGaugeEquiv_apply_inl (α : KantorPoint → ℝ) (β : KantorLine → ℝ)
    (ψ : KantorPoint ⊕ KantorLine → ℂ) (p : KantorPoint) :
    kantorGaugeEquiv α β ψ (Sum.inl p) =
      Complex.exp (Complex.I * (α p : ℂ)) * ψ (Sum.inl p) := by rfl

@[simp]
lemma kantorGaugeEquiv_apply_inr (α : KantorPoint → ℝ) (β : KantorLine → ℝ)
    (ψ : KantorPoint ⊕ KantorLine → ℂ) (l : KantorLine) :
    kantorGaugeEquiv α β ψ (Sum.inr l) =
      Complex.exp (Complex.I * (β l : ℂ)) * ψ (Sum.inr l) := by rfl

private lemma star_mul_exp_I_real (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  have hc := Complex.conj_mul' (Complex.exp (Complex.I * (θ : ℂ)))
  have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [hn] at hc
  simpa [RCLike.star_def] using hc

/-- `kantorGaugeEquiv α β` is unitary with respect to `innerProd`. -/
theorem innerProd_kantorGaugeEquiv (α : KantorPoint → ℝ) (β : KantorLine → ℝ)
    (ψ₁ ψ₂ : KantorPoint ⊕ KantorLine → ℂ) :
    innerProd (kantorGaugeEquiv α β ψ₁) (kantorGaugeEquiv α β ψ₂) = innerProd ψ₁ ψ₂ := by
  simp only [innerProd_def, Fintype.sum_sum_type, kantorGaugeEquiv_apply_inl,
    kantorGaugeEquiv_apply_inr]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_mul']
    linear_combination (star (ψ₁ (Sum.inl p)) * ψ₂ (Sum.inl p)) * star_mul_exp_I_real (α p)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul']
    linear_combination (star (ψ₁ (Sum.inr l)) * ψ₂ (Sum.inr l)) * star_mul_exp_I_real (β l)

/-- Pure-gauge unitary conjugation: for any `φ p l = α p - β l`, the diagonal unitary
`kantorGaugeEquiv α β` intertwines `tightBindingOp` with `kantorGaugeOp t φ`. -/
theorem kantorGaugeOp_pureGauge_conj (t : ℝ) (α : KantorPoint → ℝ) (β : KantorLine → ℝ)
    (ψ : KantorPoint ⊕ KantorLine → ℂ) :
    kantorGaugeOp t (fun p l ↦ α p - β l) (kantorGaugeEquiv α β ψ) =
      kantorGaugeEquiv α β (tightBindingOp KantorPoint KantorLine (t : ℂ) ψ) := by
  ext u
  cases u with
  | inl p =>
    simp only [kantorGaugeOp_apply_inl, kantorGaugeEquiv_apply_inr, kantorGaugeEquiv_apply_inl,
      tightBindingOp_apply_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · have hexp : Complex.exp (Complex.I * ((α p - β l : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (β l : ℂ)) = Complex.exp (Complex.I * (α p : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -(t : ℂ) * ψ (Sum.inr l) * hexp
    · simp
  | inr l =>
    simp only [kantorGaugeOp_apply_inr, kantorGaugeEquiv_apply_inl, kantorGaugeEquiv_apply_inr,
      tightBindingOp_apply_inr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · have hexp : Complex.exp (-(Complex.I * ((α p - β l : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (α p : ℂ)) = Complex.exp (Complex.I * (β l : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -(t : ℂ) * ψ (Sum.inl p) * hexp
    · simp

/-- Pure-gauge complex phases restore the exact Kantor Bloch spectrum `±t |f_k|`. -/
theorem kantorGaugeOp_pureGauge_hasEigenvalue_iff (t : ℝ)
    (α : KantorPoint → ℝ) (β : KantorLine → ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (kantorGaugeOp t (fun p l ↦ α p - β l)) E ↔
      ∃ k : Fin 10,
        E = ((t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) ∨
        E = (-(t * ‖kantorStructureFactor k‖ : ℝ) : ℂ) := by
  rw [← kantor_hasEigenvalue_iff t E]
  simp only [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨ψ, hψ, hne⟩
    refine ⟨(kantorGaugeEquiv α β).symm ψ, ?_, by simpa using hne⟩
    apply (kantorGaugeEquiv α β).injective
    rw [← kantorGaugeOp_pureGauge_conj, LinearEquiv.apply_symm_apply, hψ, map_smul,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨ψ, hψ, hne⟩
    refine ⟨kantorGaugeEquiv α β ψ, ?_, by simpa using hne⟩
    rw [kantorGaugeOp_pureGauge_conj, hψ, map_smul]

end ComplexGaugeEquivalence

end

end Papers.arxiv_2606_08753
