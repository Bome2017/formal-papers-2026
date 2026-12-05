module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Perplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bicomplex Algebra, Hyperbolic Cones, Strict Order, and Euclidean Disk Geometry

Formalizes the bicomplex ($\mathbb{BC}$) and hyperbolic ($\mathbb{D}$) foundations of Section 3
of `arXiv:2602.23764v1` on `Multicomplex ℝ 2` and `Multicomplex.multiperplex ℝ 2` under standard
Lean axioms: units and orthogonal idempotents (`e₁`, `e₂`), complex-pair and four-coordinate real
decompositions, singular cone $\mathbb{O}_2$, hyperbolic cones and strict order $<_h$, hyperbolic
norm $|Z|_h$, hyperbolic balls, Euclidean $\mathbb{R}^4$ norm and completeness, and the disk
geometry of Figures 1–2.

## Source correspondence
- `main.tex`: Section 3 (`\label{sec3}`, lines 305–385) and
  Figures 1–2.
-/

public section

open Complex Real Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764
/-! ### Canonical Bicomplex and Hyperbolic Algebra -/

/-- The bicomplex number algebra $\mathbb{BC}$, canonically realized as `Multicomplex ℝ 2`. -/
abbrev Bicomplex : Type := Multicomplex ℝ 2
/-- The hyperbolic subalgebra $\mathbb{D}$, realized as `Multicomplex.multiperplex ℝ 2`. -/
abbrev Hyperbolic : Type := Multicomplex.multiperplex ℝ 2
/-- First imaginary unit $i$ of $\mathbb{BC}$. -/
noncomputable abbrev bicomplexI : Bicomplex := Multicomplex.unit ℝ 2 0
/-- Second imaginary unit $j$ of $\mathbb{BC}$. -/
noncomputable abbrev bicomplexJ : Bicomplex := Multicomplex.unit ℝ 2 1
/-- Hyperbolic unit $k = i j$ of $\mathbb{BC}$ satisfying $(i j)^2 = 1$. -/
noncomputable def bicomplexIJ : Bicomplex := bicomplexI * bicomplexJ
/-- First canonical orthogonal idempotent $e_1 = \frac{1 + i j}{2}$ in $\mathbb{BC}$. -/
noncomputable abbrev bicomplexE1 : Bicomplex := Multicomplex.canonIdem ℝ 1 0
/-- Second canonical orthogonal idempotent $e_2 = \frac{1 - i j}{2}$ in $\mathbb{BC}$. -/
noncomputable abbrev bicomplexE2 : Bicomplex := Multicomplex.canonIdem ℝ 1 1
/-- Canonical `ℂ`-algebra projection onto idempotent component `p`. -/
noncomputable abbrev bicomplexProj (p : Fin 2) : Bicomplex →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 p
/-- Canonical `ℝ`-algebra projection onto idempotent component `p`. -/
noncomputable abbrev hyperbolicProj (p : Fin 2) : Hyperbolic →ₐ[ℝ] ℝ :=
  Multicomplex.projPerplex ℝ 1 p
/-- Hyperbolic conjugation $Z^\dagger = \overline{z_1} e_1 + \overline{z_2} e_2$. -/
noncomputable abbrev bicomplexConj : Bicomplex ≃ₐ[ℝ] Bicomplex := Multicomplex.totalConj ℝ 2
/-- Construction of $z_1 e_1 + z_2 e_2 \in \mathbb{BC}$ from its idempotent components. -/
noncomputable def ofIdem (z₁ z₂ : ℂ) : Bicomplex := z₁ • bicomplexE1 + z₂ • bicomplexE2
/-- Construction of $r_1 e_1 + r_2 e_2 \in \mathbb{D}$ from its idempotent components. -/
noncomputable def hyperbolicOfIdem (r₁ r₂ : ℝ) : Hyperbolic :=
  (Multicomplex.multiperplexEquivPi ℝ 1).symm ![r₁, r₂]
theorem bicomplexIJ_def : bicomplexIJ = bicomplexI * bicomplexJ := by rfl
theorem ofIdem_def (z₁ z₂ : ℂ) : ofIdem z₁ z₂ = z₁ • bicomplexE1 + z₂ • bicomplexE2 := by rfl
theorem hyperbolicOfIdem_def (r₁ r₂ : ℝ) :
    hyperbolicOfIdem r₁ r₂ = (Multicomplex.multiperplexEquivPi ℝ 1).symm ![r₁, r₂] := by rfl
/-- Algebraic identities $i^2 = -1$, $j^2 = -1$, $i j = j i$, and $(i j)^2 = 1$. -/
theorem bicomplex_units_identities :
    bicomplexI ^ 2 = -1 ∧ bicomplexJ ^ 2 = -1 ∧
      bicomplexI * bicomplexJ = bicomplexJ * bicomplexI ∧ bicomplexIJ ^ 2 = 1 := by
  refine ⟨Multicomplex.unit_sq 2 0, Multicomplex.unit_sq 2 1, mul_comm _ _, ?_⟩
  rw [bicomplexIJ_def, mul_pow, Multicomplex.unit_sq 2 0, Multicomplex.unit_sq 2 1]; ring
/-- Explicit formula $e_1 = \frac{1}{2}(1 + i j)$ in $\mathbb{BC}$. -/
theorem bicomplexE1_eq_half_one_add_ij :
    bicomplexE1 = (2 : ℝ)⁻¹ • (1 + bicomplexI * bicomplexJ) := by
  have h0 : (0 : Fin 2) = Multicomplex.finTwoPowEquiv 0 (Sum.inl 0) :=
    (Multicomplex.finTwoPowEquiv_inl_zero 0).symm
  change Multicomplex.canonIdem ℝ 1 0 = _
  rw [h0, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_zero, map_one, one_mul,
    Multicomplex.stdGamma_def]; rfl
/-- Explicit formula $e_2 = \frac{1}{2}(1 - i j)$ in $\mathbb{BC}$. -/
theorem bicomplexE2_eq_half_one_sub_ij :
    bicomplexE2 = (2 : ℝ)⁻¹ • (1 - bicomplexI * bicomplexJ) := by
  have h1 : (1 : Fin 2) = Multicomplex.finTwoPowEquiv 0 (Sum.inr 0) := by decide
  change Multicomplex.canonIdem ℝ 1 1 = _
  rw [h1, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_zero, map_one, one_mul,
    Multicomplex.stdGammaConj_def]; rfl
/-- Identities $e_1 + e_2 = 1$, $e_1 - e_2 = i j$, $e_p^2 = e_p$, and $e_1 e_2 = 0$. -/
theorem bicomplex_idem_identities :
    bicomplexE1 + bicomplexE2 = 1 ∧ bicomplexE1 - bicomplexE2 = bicomplexIJ ∧
      bicomplexE1 ^ 2 = bicomplexE1 ∧ bicomplexE2 ^ 2 = bicomplexE2 ∧
      bicomplexE1 * bicomplexE2 = 0 := by
  refine ⟨by simpa [Fin.sum_univ_two] using Multicomplex.sum_canonIdem (R := ℝ) 1, ?_,
    by rw [sq]; exact Multicomplex.canonIdem_mul_self 1 0,
    by rw [sq]; exact Multicomplex.canonIdem_mul_self 1 1,
    Multicomplex.canonIdem_mul_of_ne 1 (by decide)⟩
  rw [bicomplexE1_eq_half_one_add_ij, bicomplexE2_eq_half_one_sub_ij, bicomplexIJ_def,
    ← smul_sub]
  have hsub : (1 : Bicomplex) + bicomplexI * bicomplexJ - (1 - bicomplexI * bicomplexJ) =
      (2 : ℝ) • (bicomplexI * bicomplexJ) := by rw [two_smul]; ring
  rw [hsub, smul_smul]; norm_num
@[simp] theorem bicomplexProj_zero_ofIdem (z₁ z₂ : ℂ) : bicomplexProj 0 (ofIdem z₁ z₂) = z₁ := by
  simp [ofIdem_def, Multicomplex.projℂ_canonIdem]
@[simp] theorem bicomplexProj_one_ofIdem (z₁ z₂ : ℂ) : bicomplexProj 1 (ofIdem z₁ z₂) = z₂ := by
  simp [ofIdem_def, Multicomplex.projℂ_canonIdem]
@[simp] theorem ofIdem_bicomplexProj (Z : Bicomplex) :
    ofIdem (bicomplexProj 0 Z) (bicomplexProj 1 Z) = Z := by
  simpa [ofIdem_def, Fin.sum_univ_two] using (Multicomplex.canonIdem_repr 1 Z).symm
/-- Two bicomplex numbers are equal iff both idempotent projections coincide. -/
theorem bicomplex_ext {Z W : Bicomplex} (h0 : bicomplexProj 0 Z = bicomplexProj 0 W)
    (h1 : bicomplexProj 1 Z = bicomplexProj 1 W) : Z = W := by
  rw [← ofIdem_bicomplexProj Z, ← ofIdem_bicomplexProj W, h0, h1]
@[simp] theorem hyperbolicProj_zero_ofIdem (r₁ r₂ : ℝ) :
    hyperbolicProj 0 (hyperbolicOfIdem r₁ r₂) = r₁ := by
  simp [hyperbolicOfIdem_def, Multicomplex.projPerplex_apply]
@[simp] theorem hyperbolicProj_one_ofIdem (r₁ r₂ : ℝ) :
    hyperbolicProj 1 (hyperbolicOfIdem r₁ r₂) = r₂ := by
  simp [hyperbolicOfIdem_def, Multicomplex.projPerplex_apply]
@[simp] theorem hyperbolicOfIdem_proj (X : Hyperbolic) :
    hyperbolicOfIdem (hyperbolicProj 0 X) (hyperbolicProj 1 X) = X := by
  apply (Multicomplex.multiperplexEquivPi ℝ 1).injective
  ext p; fin_cases p <;> simp [hyperbolicOfIdem_def, Multicomplex.projPerplex_apply]
/-- Two hyperbolic numbers are equal iff both idempotent projections coincide. -/
theorem hyperbolic_ext {X Y : Hyperbolic} (h0 : hyperbolicProj 0 X = hyperbolicProj 0 Y)
    (h1 : hyperbolicProj 1 X = hyperbolicProj 1 Y) : X = Y := by
  rw [← hyperbolicOfIdem_proj X, ← hyperbolicOfIdem_proj Y, h0, h1]
@[simp] theorem coe_hyperbolicOfIdem (r₁ r₂ : ℝ) :
    ((hyperbolicOfIdem r₁ r₂ : Hyperbolic) : Bicomplex) = ofIdem (r₁ : ℂ) (r₂ : ℂ) := by
  apply bicomplex_ext <;> simp [← Multicomplex.projPerplex_real_coe]
/-- First complex coordinate $a \in \mathbb{C}$ in $Z = a + j b$. -/
noncomputable def bicomplexComplexRe (Z : Bicomplex) : ℂ := Multicomplex.equivComplex Z.reSucc
/-- Second complex coordinate $b \in \mathbb{C}$ in $Z = a + j b$. -/
noncomputable def bicomplexComplexIm (Z : Bicomplex) : ℂ := Multicomplex.equivComplex Z.imSucc
/-- Construction of $a + j b \in \mathbb{BC}$ from $a, b \in \mathbb{C}$. -/
noncomputable def bicomplexOfComplexPair (a b : ℂ) : Bicomplex :=
  a • (1 : Bicomplex) + b • bicomplexJ
theorem bicomplexComplexRe_def (Z : Bicomplex) :
    bicomplexComplexRe Z = Multicomplex.equivComplex Z.reSucc := by rfl
theorem bicomplexComplexIm_def (Z : Bicomplex) :
    bicomplexComplexIm Z = Multicomplex.equivComplex Z.imSucc := by rfl
theorem bicomplexOfComplexPair_def (a b : ℂ) :
    bicomplexOfComplexPair a b = a • (1 : Bicomplex) + b • bicomplexJ := by rfl
/-- First idempotent projection of $Z = a + j b$ is $a - i b$. -/
theorem bicomplexProj_zero_eq_complexRe_sub (Z : Bicomplex) :
    bicomplexProj 0 Z = bicomplexComplexRe Z - Complex.I * bicomplexComplexIm Z := by
  have h0 : (0 : Fin 2) = Multicomplex.finTwoPowEquiv 0 (Sum.inl 0) :=
    (Multicomplex.finTwoPowEquiv_inl_zero 0).symm
  change Multicomplex.equivComplex (Multicomplex.canonAlgEquiv ℝ 1 Z 0) = _
  rw [h0, Multicomplex.canonAlgEquiv_succ_inl, Multicomplex.canonAlgEquiv_zero_apply,
    Multicomplex.stdEquivProd_apply]
  simp [bicomplexComplexRe_def, bicomplexComplexIm_def]
/-- Second idempotent projection of $Z = a + j b$ is $a + i b$. -/
theorem bicomplexProj_one_eq_complexRe_add (Z : Bicomplex) :
    bicomplexProj 1 Z = bicomplexComplexRe Z + Complex.I * bicomplexComplexIm Z := by
  have h1 : (1 : Fin 2) = Multicomplex.finTwoPowEquiv 0 (Sum.inr 0) := by decide
  change Multicomplex.equivComplex (Multicomplex.canonAlgEquiv ℝ 1 Z 1) = _
  rw [h1, Multicomplex.canonAlgEquiv_succ_inr, Multicomplex.canonAlgEquiv_zero_apply,
    Multicomplex.stdEquivProd_apply]
  simp [bicomplexComplexRe_def, bicomplexComplexIm_def]
/-- First projection of `bicomplexJ` is `-Complex.I`. -/
@[scoped simp] theorem bicomplexProj_zero_J : bicomplexProj 0 bicomplexJ = -Complex.I := by
  rw [bicomplexProj_zero_eq_complexRe_sub]
  change Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (Fin.last 1)).reSucc - Complex.I *
    Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (Fin.last 1)).imSucc = -Complex.I
  rw [Multicomplex.unit_last]; simp
/-- Second projection of `bicomplexJ` is `Complex.I`. -/
@[scoped simp] theorem bicomplexProj_one_J : bicomplexProj 1 bicomplexJ = Complex.I := by
  rw [bicomplexProj_one_eq_complexRe_add]
  change Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (Fin.last 1)).reSucc + Complex.I *
    Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (Fin.last 1)).imSucc = Complex.I
  rw [Multicomplex.unit_last]; simp
private lemma bicomplexProj_ofComplexPair (a b : ℂ) :
    bicomplexProj 0 (bicomplexOfComplexPair a b) = a - Complex.I * b ∧
      bicomplexProj 1 (bicomplexOfComplexPair a b) = a + Complex.I * b := by
  simp only [bicomplexOfComplexPair_def, map_add, map_smul, map_one, smul_eq_mul,
    bicomplexProj_zero_J, bicomplexProj_one_J]; exact ⟨by ring, by ring⟩
/-- Every bicomplex number admits $Z = a + j b = (a - i b) e_1 + (a + i b) e_2$. -/
theorem bicomplex_idem_decomp_complexPair (Z : Bicomplex) :
    bicomplexOfComplexPair (bicomplexComplexRe Z) (bicomplexComplexIm Z) = Z ∧
      Z = (bicomplexComplexRe Z - Complex.I * bicomplexComplexIm Z) • bicomplexE1 +
        (bicomplexComplexRe Z + Complex.I * bicomplexComplexIm Z) • bicomplexE2 := by
  refine ⟨bicomplex_ext ((bicomplexProj_ofComplexPair _ _).1.trans
    (bicomplexProj_zero_eq_complexRe_sub Z).symm) ((bicomplexProj_ofComplexPair _ _).2.trans
    (bicomplexProj_one_eq_complexRe_add Z).symm), ?_⟩
  conv_lhs => rw [← ofIdem_bicomplexProj Z]
  rw [ofIdem_def, bicomplexProj_zero_eq_complexRe_sub, bicomplexProj_one_eq_complexRe_add]
@[simp] theorem bicomplexComplexRe_ofComplexPair (a b : ℂ) :
    bicomplexComplexRe (bicomplexOfComplexPair a b) = a := by
  obtain ⟨h0, h1⟩ := bicomplexProj_ofComplexPair a b
  rw [bicomplexProj_zero_eq_complexRe_sub] at h0; rw [bicomplexProj_one_eq_complexRe_add] at h1
  linear_combination (h0 + h1) / 2
@[simp] theorem bicomplexComplexIm_ofComplexPair (a b : ℂ) :
    bicomplexComplexIm (bicomplexOfComplexPair a b) = b := by
  obtain ⟨h0, h1⟩ := bicomplexProj_ofComplexPair a b
  rw [bicomplexProj_zero_eq_complexRe_sub] at h0; rw [bicomplexProj_one_eq_complexRe_add] at h1
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) Complex.I_ne_zero)
    (by linear_combination h0 - h1)
/-- Four-coordinate real expansion $Z = x_1 + i x_2 + j x_3 + i j x_4$ in $\mathbb{BC}$. -/
theorem bicomplex_four_real_decomp (Z : Bicomplex) :
    Z = (bicomplexComplexRe Z).re • (1 : Bicomplex) + (bicomplexComplexRe Z).im • bicomplexI +
      (bicomplexComplexIm Z).re • bicomplexJ + (bicomplexComplexIm Z).im • bicomplexIJ := by
  have hi : bicomplexI = Complex.I • (1 : Bicomplex) := by
    change Multicomplex.unit ℝ 2 0 = Multicomplex.complexToMulticomplex 1 Complex.I * 1; simp
  apply bicomplex_ext
  · rw [bicomplexProj_zero_eq_complexRe_sub, bicomplexIJ_def, hi]
    simp only [map_add, ← Multicomplex.coe_smul, map_smul, map_one, smul_eq_mul, mul_one,
      bicomplexProj_zero_J, map_mul]
    refine Complex.ext ?_ ?_ <;> simp [sub_eq_add_neg]
  · rw [bicomplexProj_one_eq_complexRe_add, bicomplexIJ_def, hi]
    simp only [map_add, ← Multicomplex.coe_smul, map_smul, map_one, smul_eq_mul, mul_one,
      bicomplexProj_one_J, map_mul]
    apply Complex.ext <;> simp

/-! ### Singular Cone, Hyperbolic Cones, Order, and Hyperbolic Balls -/

/-- The singular cone $\mathbb{O}_2 \subseteq \mathbb{BC}$ of zero divisors (including $0$). -/
def bicomplexSingular : Set Bicomplex := {Z | bicomplexProj 0 Z = 0 ∨ bicomplexProj 1 Z = 0}
theorem bicomplexSingular_def :
    bicomplexSingular = {Z | bicomplexProj 0 Z = 0 ∨ bicomplexProj 1 Z = 0} := by rfl
@[simp] theorem mem_bicomplexSingular_iff (Z : Bicomplex) :
    Z ∈ bicomplexSingular ↔ bicomplexProj 0 Z = 0 ∨ bicomplexProj 1 Z = 0 := by rfl
/-- Equivalence of idempotent, quadratic, zero-divisor, and non-unit criteria. -/
theorem bicomplexSingular_iff_sq_add_sq_eq_zero (Z : Bicomplex) :
    (Z ∈ bicomplexSingular ↔ (bicomplexComplexRe Z) ^ 2 + (bicomplexComplexIm Z) ^ 2 = 0) ∧
      (Z ∈ bicomplexSingular ↔ ∃ W : Bicomplex, W ≠ 0 ∧ Z * W = 0) ∧
      (Z ∈ bicomplexSingular ↔ ¬ IsUnit Z) := by
  have hprod : (bicomplexComplexRe Z) ^ 2 + (bicomplexComplexIm Z) ^ 2 =
      bicomplexProj 0 Z * bicomplexProj 1 Z := by
    rw [bicomplexProj_zero_eq_complexRe_sub, bicomplexProj_one_eq_complexRe_add]
    linear_combination (bicomplexComplexIm Z) ^ 2 * Complex.I_sq
  have hexists : (∃ p : Fin (2 ^ 1), Multicomplex.projℂ 1 p Z = 0) ↔ Z ∈ bicomplexSingular := by
    change (∃ p : Fin 2, bicomplexProj p Z = 0) ↔ Z ∈ bicomplexSingular
    simp [Fin.exists_fin_two]
  have hforall : (∀ p : Fin (2 ^ 1), Multicomplex.projℂ 1 p Z ≠ 0) ↔
      bicomplexProj 0 Z ≠ 0 ∧ bicomplexProj 1 Z ≠ 0 := Fin.forall_fin_two
  refine ⟨by rw [mem_bicomplexSingular_iff, hprod, mul_eq_zero],
    by rw [← hexists, Multicomplex.isZeroDivisor_iff_exists_projℂ_eq_zero 1 Z], ?_⟩
  rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 Z, hforall, mem_bicomplexSingular_iff]; tauto
/-- Idempotent projections of the hyperbolic unit `bicomplexIJ` are `1` and `-1`. -/
theorem bicomplexProj_IJ :
    bicomplexProj 0 bicomplexIJ = 1 ∧ bicomplexProj 1 bicomplexIJ = -1 := by
  rw [← bicomplex_idem_identities.2.1]
  exact ⟨by simp [Multicomplex.projℂ_canonIdem], by simp [Multicomplex.projℂ_canonIdem]⟩
/-- Characterization of $\mathbb{D} = \{x_1 + i j x_4 : x_1, x_4 \in \mathbb{R}\}$. -/
theorem mem_hyperbolic_iff_exists_real (Z : Bicomplex) :
    Z ∈ Multicomplex.multiperplex ℝ 2 ↔
      ∃ x₁ x₄ : ℝ, Z = x₁ • (1 : Bicomplex) + x₄ • bicomplexIJ := by
  rw [Multicomplex.mem_multiperplex_real_iff 1 Z]
  change (∀ p : Fin 2, (bicomplexProj p Z).im = 0) ↔ _; rw [Fin.forall_fin_two]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨(bicomplexComplexRe Z).re, (bicomplexComplexIm Z).im, ?_⟩, ?_⟩
  · have hz0 : (bicomplexProj 0 Z).im =
        (bicomplexComplexRe Z).im - (bicomplexComplexIm Z).re := by
      rw [bicomplexProj_zero_eq_complexRe_sub]; simp
    have hz1 : (bicomplexProj 1 Z).im =
        (bicomplexComplexRe Z).im + (bicomplexComplexIm Z).re := by
      rw [bicomplexProj_one_eq_complexRe_add]; simp
    conv_lhs => rw [bicomplex_four_real_decomp Z]
    simp [show (bicomplexComplexRe Z).im = 0 by linarith,
      show (bicomplexComplexIm Z).re = 0 by linarith]
  · rintro ⟨x₁, x₄, rfl⟩
    rw [map_add, map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower,
      AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, map_one, map_one, bicomplexProj_IJ.1,
      bicomplexProj_IJ.2]; simp
/-- The nonpositive hyperbolic cone $\mathbb{D}^- \subseteq \mathbb{D}$. -/
def hyperbolicNonpos : Set Hyperbolic := {X | X ≤ 0}
theorem hyperbolicNonpos_def : hyperbolicNonpos = {X : Hyperbolic | X ≤ 0} := by rfl
@[simp] theorem mem_hyperbolicNonpos_iff (X : Hyperbolic) : X ∈ hyperbolicNonpos ↔ X ≤ 0 := by rfl
/-- Strictly positive non-singular cone $X \in \mathbb{D}^+ \setminus \mathbb{O}_2$. -/
def IsPosHyperbolic (X : Hyperbolic) : Prop := ∀ p : Fin 2, 0 < hyperbolicProj p X
/-- Strict hyperbolic order $X <_h Y$ ($Y - X \in \mathbb{D}^+ \setminus \mathbb{O}_2$). -/
def HyperbolicStrictLt (X Y : Hyperbolic) : Prop :=
  ∀ p : Fin 2, hyperbolicProj p X < hyperbolicProj p Y
/-- Scoped notation `X <_h Y` for strict hyperbolic inequality. -/
scoped infix:50 " <_h " => HyperbolicStrictLt
/-- Scoped notation `X >_h Y` for reverse strict hyperbolic inequality. -/
scoped infix:50 " >_h " => fun X Y ↦ HyperbolicStrictLt Y X
@[simp] theorem isPosHyperbolic_iff (X : Hyperbolic) :
    IsPosHyperbolic X ↔ 0 < hyperbolicProj 0 X ∧ 0 < hyperbolicProj 1 X := by
  rw [IsPosHyperbolic, Fin.forall_fin_two]
theorem isPosHyperbolic_def_iff (X : Hyperbolic) :
    IsPosHyperbolic X ↔ ∀ p : Fin 2, 0 < hyperbolicProj p X := by rfl
theorem IsPosHyperbolic.proj {X : Hyperbolic} (hX : IsPosHyperbolic X) (p : Fin 2) :
    0 < hyperbolicProj p X :=
  (isPosHyperbolic_def_iff X).mp hX p
@[simp] theorem hyperbolicStrictLt_iff (X Y : Hyperbolic) :
    (X <_h Y) ↔ hyperbolicProj 0 X < hyperbolicProj 0 Y ∧
      hyperbolicProj 1 X < hyperbolicProj 1 Y := by
  rw [HyperbolicStrictLt, Fin.forall_fin_two]
theorem hyperbolic_le_iff_two (X Y : Hyperbolic) :
    X ≤ Y ↔ hyperbolicProj 0 X ≤ hyperbolicProj 0 Y ∧ hyperbolicProj 1 X ≤ hyperbolicProj 1 Y :=
  (Multicomplex.le_iff_forall_projPerplex_le).trans Fin.forall_fin_two
/-- Quadratic cone criteria for nonnegativity, nonpositivity, and strict positivity. -/
theorem hyperbolic_cones_iff_quad (x₁ x₄ : ℝ) (X : Hyperbolic)
    (hX : (X : Bicomplex) = x₁ • (1 : Bicomplex) + x₄ • bicomplexIJ) :
    (0 ≤ X ↔ 0 ≤ x₁ ^ 2 - x₄ ^ 2 ∧ 0 ≤ x₁) ∧
      (X ∈ hyperbolicNonpos ↔ 0 ≤ x₁ ^ 2 - x₄ ^ 2 ∧ x₁ ≤ 0) ∧
      (IsPosHyperbolic X ↔ 0 ≤ X ∧ (X : Bicomplex) ∉ bicomplexSingular) ∧
      (IsPosHyperbolic X ↔ 0 < x₁ ^ 2 - x₄ ^ 2 ∧ 0 < x₁) := by
  have hp0 : hyperbolicProj 0 X = x₁ + x₄ := Complex.ofReal_injective <| by
    rw [Multicomplex.projPerplex_real_coe, hX]; change bicomplexProj 0 _ = _
    simp [AlgHom.map_smul_of_tower, bicomplexProj_IJ.1]
  have hp1 : hyperbolicProj 1 X = x₁ - x₄ := Complex.ofReal_injective <| by
    rw [Multicomplex.projPerplex_real_coe, hX]; change bicomplexProj 1 _ = _
    simp [AlgHom.map_smul_of_tower, bicomplexProj_IJ.2, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hyperbolic_le_iff_two, map_zero, map_zero, hp0, hp1]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by nlinarith, by linarith⟩, fun ⟨hsq, hx1⟩ ↦ ?_⟩
    have hb := abs_le.mp
      ((sq_le_sq.mp (by linarith : x₄ ^ 2 ≤ x₁ ^ 2)).trans_eq (abs_of_nonneg hx1))
    exact ⟨by linarith, by linarith⟩
  · rw [mem_hyperbolicNonpos_iff, hyperbolic_le_iff_two, map_zero, map_zero, hp0, hp1]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by nlinarith, by linarith⟩, fun ⟨hsq, hx1⟩ ↦ ?_⟩
    have hb := abs_le.mp ((sq_le_sq.mp (by linarith : x₄ ^ 2 ≤ (-x₁) ^ 2)).trans_eq
      (abs_of_nonneg (by linarith : 0 ≤ -x₁)))
    exact ⟨by linarith, by linarith⟩
  · rw [isPosHyperbolic_iff, hyperbolic_le_iff_two, map_zero, map_zero,
      mem_bicomplexSingular_iff]
    change _ ↔ _ ∧ ¬ (Multicomplex.projℂ 1 0 X.1 = 0 ∨ Multicomplex.projℂ 1 1 X.1 = 0)
    rw [← Multicomplex.projPerplex_real_coe, ← Multicomplex.projPerplex_real_coe]
    simp only [Complex.ofReal_eq_zero, not_or]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1.le⟩, h0.ne', h1.ne'⟩, fun ⟨⟨h0, h1⟩, hne0, hne1⟩ ↦
      ⟨lt_of_le_of_ne h0 (Ne.symm hne0), lt_of_le_of_ne h1 (Ne.symm hne1)⟩⟩
  · rw [isPosHyperbolic_iff, hp0, hp1]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by nlinarith, by linarith⟩, fun ⟨hsq, hx1⟩ ↦ ?_⟩
    have hb := abs_lt.mp ((sq_lt_sq.mp (by linarith : x₄ ^ 2 < x₁ ^ 2)).trans_eq (abs_of_pos hx1))
    exact ⟨by linarith, by linarith⟩
/-- Equivalence of $X <_h Y$ with $Y - X \in \mathbb{D}^+ \setminus \mathbb{O}_2$ and cones. -/
theorem hyperbolicStrictLt_sub_iff (X Y : Hyperbolic) :
    ((X <_h Y) ↔ IsPosHyperbolic (Y - X)) ∧
      ((X <_h Y) → 0 ≤ Y - X ∧ X - Y ∈ hyperbolicNonpos) := by
  refine ⟨by simp [sub_pos], fun h ↦ ?_⟩; rw [hyperbolicStrictLt_iff] at h
  refine ⟨by rw [hyperbolic_le_iff_two]; simp [h.1.le, h.2.le], ?_⟩
  rw [mem_hyperbolicNonpos_iff, hyperbolic_le_iff_two]; simp only [map_sub, map_zero]
  exact ⟨by linarith, by linarith⟩
/-- Hyperbolic norm $|Z|_h$ of $Z \in \mathbb{BC}$ via `Multicomplex.mplexNorm 1 Z`. -/
noncomputable abbrev hyperbolicNorm (Z : Bicomplex) : Hyperbolic := Multicomplex.mplexNorm 1 Z
/-- Idempotent representation $|Z|_h = |z_1| e_1 + |z_2| e_2$ of the hyperbolic norm. -/
theorem hyperbolicNorm_eq_ofIdem (Z : Bicomplex) :
    (hyperbolicNorm Z : Bicomplex) = ofIdem (‖bicomplexProj 0 Z‖ : ℂ) (‖bicomplexProj 1 Z‖ : ℂ) :=
  by simpa [ofIdem_def, Fin.sum_univ_two] using Multicomplex.mplexNorm_eq_sum 1 Z
/-- Componentwise conjugation and norm identity $|Z^\dagger Z|_h = |Z|_h^2$. -/
theorem bicomplexProj_conj_and_norm_sq (p : Fin 2) (Z : Bicomplex) :
    bicomplexProj p (bicomplexConj Z) = star (bicomplexProj p Z) ∧
      hyperbolicNorm (bicomplexConj Z * Z) = hyperbolicNorm Z ^ 2 :=
  ⟨Multicomplex.projℂ_totalConj 1 p Z, Multicomplex.mplexNorm_totalConj_mul_self 1 Z⟩
/-- On $M \in \mathbb{D}^+$, $|(M : \mathbb{BC})|_h = M$. -/
@[scoped simp] theorem hyperbolicNorm_coe_of_nonneg {M : Hyperbolic} (hM : 0 ≤ M) :
    hyperbolicNorm (M : Bicomplex) = M := by
  rw [Multicomplex.nonneg_iff_forall_projPerplex_nonneg] at hM
  apply hyperbolic_ext <;>
    simp [Multicomplex.projPerplex_mplexNorm, ← Multicomplex.projPerplex_real_coe,
      abs_of_nonneg (hM _)]
/-- Open hyperbolic ball $B_h(c, R) = \{Z \in \mathbb{BC} : |Z - c|_h <_h R\}$. -/
def hyperbolicBall (c : Bicomplex) (R : Hyperbolic) : Set Bicomplex :=
  {Z | hyperbolicNorm (Z - c) <_h R}
/-- Closed hyperbolic ball $\overline{B_h}(c, R) = \{Z \in \mathbb{BC} : |Z - c|_h \le R\}$. -/
def hyperbolicClosedBall (c : Bicomplex) (R : Hyperbolic) : Set Bicomplex :=
  {Z | hyperbolicNorm (Z - c) ≤ R}
/-- Distinguished hyperbolic sphere $\{Z \in \mathbb{BC} : |Z - c|_h = R\}$. -/
def hyperbolicDistinguishedSphere (c : Bicomplex) (R : Hyperbolic) : Set Bicomplex :=
  {Z | hyperbolicNorm (Z - c) = R}
@[simp] theorem mem_hyperbolicBall_iff (c : Bicomplex) (R : Hyperbolic) (Z : Bicomplex) :
    Z ∈ hyperbolicBall c R ↔
      ‖bicomplexProj 0 (Z - c)‖ < hyperbolicProj 0 R ∧
        ‖bicomplexProj 1 (Z - c)‖ < hyperbolicProj 1 R := by
  simp [hyperbolicBall, Multicomplex.projPerplex_mplexNorm]
@[simp] theorem mem_hyperbolicClosedBall_iff (c : Bicomplex) (R : Hyperbolic) (Z : Bicomplex) :
    Z ∈ hyperbolicClosedBall c R ↔
      ‖bicomplexProj 0 (Z - c)‖ ≤ hyperbolicProj 0 R ∧
        ‖bicomplexProj 1 (Z - c)‖ ≤ hyperbolicProj 1 R := by
  change hyperbolicNorm (Z - c) ≤ R ↔ _
  rw [hyperbolic_le_iff_two]; simp [Multicomplex.projPerplex_mplexNorm]
@[simp] theorem mem_hyperbolicDistinguishedSphere_iff (c : Bicomplex) (R : Hyperbolic)
    (Z : Bicomplex) :
    Z ∈ hyperbolicDistinguishedSphere c R ↔
      ‖bicomplexProj 0 (Z - c)‖ = hyperbolicProj 0 R ∧
        ‖bicomplexProj 1 (Z - c)‖ = hyperbolicProj 1 R := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ hyperbolic_ext ?_ ?_⟩
  · simpa [Multicomplex.projPerplex_mplexNorm] using congrArg (hyperbolicProj 0) h
  · simpa [Multicomplex.projPerplex_mplexNorm] using congrArg (hyperbolicProj 1) h
  · rw [Multicomplex.projPerplex_mplexNorm]; exact h0
  · rw [Multicomplex.projPerplex_mplexNorm]; exact h1

/-! ### Euclidean $\mathbb{R}^4$ Norm, Topology, and Disk Geometry -/

/-- Scaled `ℂ`-linear isomorphism $\mathbb{BC} \simeq \mathbb{C}^2$ for Euclidean norm. -/
noncomputable def bicomplexEuclideanEquiv : Bicomplex ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2)
    where
  toFun Z := WithLp.toLp 2 fun p : Fin 2 ↦ ((Real.sqrt 2 : ℂ)⁻¹) * bicomplexProj p Z
  map_add' Z W := by ext p; simp [mul_add]
  map_smul' c Z := by ext p; simp [mul_left_comm]
  invFun v := ofIdem ((Real.sqrt 2 : ℂ) * v.ofLp 0) ((Real.sqrt 2 : ℂ) * v.ofLp 1)
  left_inv Z := by
    apply bicomplex_ext <;>
      · simp only [bicomplexProj_zero_ofIdem, bicomplexProj_one_ofIdem]
        rw [← mul_assoc, mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]
  right_inv v := by
    ext p; fin_cases p <;>
      · simp only [Fin.zero_eta, Fin.mk_one, bicomplexProj_zero_ofIdem, bicomplexProj_one_ofIdem]
        rw [← mul_assoc, inv_mul_cancel₀
          (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]
@[simp] theorem bicomplexEuclideanEquiv_apply (Z : Bicomplex) (p : Fin 2) :
    (bicomplexEuclideanEquiv Z).ofLp p = ((Real.sqrt 2 : ℂ)⁻¹) * bicomplexProj p Z := by rfl
/-- Scoped Euclidean `Norm` on `Bicomplex`. -/
noncomputable scoped instance instNormBicomplex : Norm Bicomplex where
  norm Z := ‖bicomplexEuclideanEquiv Z‖
/-- `NormedSpace.Core` witness equipping `Bicomplex` with its Euclidean norm over `ℂ`. -/
theorem bicomplexNormedSpaceCore : NormedSpace.Core ℂ Bicomplex where
  norm_nonneg Z := norm_nonneg (bicomplexEuclideanEquiv Z)
  norm_smul c Z := by
    change ‖bicomplexEuclideanEquiv (c • Z)‖ = ‖c‖ * ‖bicomplexEuclideanEquiv Z‖
    rw [map_smul, norm_smul]
  norm_triangle Z W := by
    change ‖bicomplexEuclideanEquiv (Z + W)‖ ≤
      ‖bicomplexEuclideanEquiv Z‖ + ‖bicomplexEuclideanEquiv W‖
    rw [map_add]; exact norm_add_le _ _
  norm_eq_zero_iff Z := by
    change ‖bicomplexEuclideanEquiv Z‖ = 0 ↔ Z = 0; rw [norm_eq_zero]
    exact ⟨fun h ↦ bicomplexEuclideanEquiv.injective (h.trans (map_zero _).symm),
      fun h ↦ by rw [h, map_zero]⟩
/-- Scoped Euclidean `NormedAddCommGroup` structure on `Bicomplex`. -/
noncomputable scoped instance instNormedAddCommGroupBicomplex : NormedAddCommGroup Bicomplex :=
  NormedAddCommGroup.ofCore bicomplexNormedSpaceCore
/-- Scoped `NormedSpace ℂ` structure on `Bicomplex`. -/
noncomputable scoped instance instNormedSpaceComplexBicomplex : NormedSpace ℂ Bicomplex :=
  NormedSpace.ofCore bicomplexNormedSpaceCore
/-- Scoped `NormedSpace ℝ` structure on `Bicomplex`. -/
noncomputable scoped instance instNormedSpaceRealBicomplex : NormedSpace ℝ Bicomplex :=
  NormedSpace.restrictScalars ℝ ℂ Bicomplex
/-- `ℂ`-linear isometric equivalence between `Bicomplex` and `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def bicomplexEuclideanLinearIsometryEquiv :
    Bicomplex ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  { bicomplexEuclideanEquiv with norm_map' := fun _ ↦ rfl }
@[simp] theorem bicomplexEuclideanLinearIsometryEquiv_apply (Z : Bicomplex) :
    (bicomplexEuclideanLinearIsometryEquiv Z : EuclideanSpace ℂ (Fin 2)) =
      bicomplexEuclideanEquiv Z := by rfl
/-- `Bicomplex` is complete under its Euclidean norm. -/
scoped instance instCompleteSpaceBicomplex : CompleteSpace Bicomplex :=
  bicomplexEuclideanLinearIsometryEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance
/-- Squared Euclidean norm identities in idempotent, complex-pair, and real coordinates. -/
theorem bicomplex_norm_sq_eq (Z : Bicomplex) :
    ‖Z‖ ^ 2 = (‖bicomplexProj 0 Z‖ ^ 2 + ‖bicomplexProj 1 Z‖ ^ 2) / 2 ∧
      ‖Z‖ ^ 2 = ‖bicomplexComplexRe Z‖ ^ 2 + ‖bicomplexComplexIm Z‖ ^ 2 ∧
      ‖Z‖ ^ 2 = (bicomplexComplexRe Z).re ^ 2 + (bicomplexComplexRe Z).im ^ 2 +
        (bicomplexComplexIm Z).re ^ 2 + (bicomplexComplexIm Z).im ^ 2 := by
  have hsq : ‖Z‖ ^ 2 = (‖bicomplexProj 0 Z‖ ^ 2 + ‖bicomplexProj 1 Z‖ ^ 2) / 2 := by
    change ‖bicomplexEuclideanEquiv Z‖ ^ 2 = _; rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, bicomplexEuclideanEquiv_apply, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  have hab : (‖bicomplexProj 0 Z‖ ^ 2 + ‖bicomplexProj 1 Z‖ ^ 2) / 2 =
      ‖bicomplexComplexRe Z‖ ^ 2 + ‖bicomplexComplexIm Z‖ ^ 2 := by
    simp only [bicomplexProj_zero_eq_complexRe_sub, bicomplexProj_one_eq_complexRe_add,
      Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      I_re, I_im]; ring
  have hreal : ‖bicomplexComplexRe Z‖ ^ 2 + ‖bicomplexComplexIm Z‖ ^ 2 =
      (bicomplexComplexRe Z).re ^ 2 + (bicomplexComplexRe Z).im ^ 2 +
        (bicomplexComplexIm Z).re ^ 2 + (bicomplexComplexIm Z).im ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; ring
  exact ⟨hsq, hsq.trans hab, (hsq.trans hab).trans hreal⟩
/-- Euclidean norm formula $\|Z\| = \sqrt{(|z_1|^2 + |z_2|^2) / 2}$. -/
theorem bicomplex_norm_eq (Z : Bicomplex) :
    ‖Z‖ = Real.sqrt ((‖bicomplexProj 0 Z‖ ^ 2 + ‖bicomplexProj 1 Z‖ ^ 2) / 2) := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg Z)]
  rw [(bicomplex_norm_sq_eq Z).1]
/-- Scaling law $\|z_1 e_1\| = |z_1| / \sqrt{2}$ along $\mathbb{BC}_{e_1}$. -/
@[simp] theorem norm_smul_bicomplexE1 (z₁ : ℂ) : ‖z₁ • bicomplexE1‖ = ‖z₁‖ / Real.sqrt 2 := by
  rw [show z₁ • bicomplexE1 = ofIdem z₁ 0 by simp [ofIdem_def], bicomplex_norm_eq]
  simp [Real.sqrt_div (sq_nonneg ‖z₁‖)]
/-- Scaling law $\|z_2 e_2\| = |z_2| / \sqrt{2}$ along $\mathbb{BC}_{e_2}$. -/
@[simp] theorem norm_smul_bicomplexE2 (z₂ : ℂ) : ‖z₂ • bicomplexE2‖ = ‖z₂‖ / Real.sqrt 2 := by
  rw [show z₂ • bicomplexE2 = ofIdem 0 z₂ by simp [ofIdem_def], bicomplex_norm_eq]
  simp [Real.sqrt_div (sq_nonneg ‖z₂‖)]
/-- Continuity of `bicomplexProj p` with respect to the Euclidean norm on `Bicomplex`. -/
theorem continuous_bicomplexProj (p : Fin 2) : Continuous (bicomplexProj p) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have heq : (bicomplexProj p : Bicomplex → ℂ) =
      fun Z ↦ (Real.sqrt 2 : ℂ) * (bicomplexEuclideanLinearIsometryEquiv Z).ofLp p :=
    funext fun Z ↦ by
      rw [bicomplexEuclideanLinearIsometryEquiv_apply, bicomplexEuclideanEquiv_apply,
        ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  rw [heq]
  exact continuous_const.mul ((PiLp.continuous_ofLp 2 _).comp
    bicomplexEuclideanLinearIsometryEquiv.continuous |> (continuous_apply p).comp)
/-- Continuity of `ofIdem` from `ℂ × ℂ` to `Bicomplex`. -/
theorem continuous_ofIdem : Continuous fun z : ℂ × ℂ ↦ ofIdem z.1 z.2 := by
  rw [show (fun z : ℂ × ℂ ↦ ofIdem z.1 z.2) = fun z ↦ z.1 • bicomplexE1 + z.2 • bicomplexE2 from
    funext fun z ↦ ofIdem_def z.1 z.2]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
/-- The first idempotent plane $\mathbb{BC}_{e_1} = \{z_1 e_1 : z_1 \in \mathbb{C}\}$. -/
def bicomplexIdemPlane1 : Set Bicomplex := {Z | bicomplexProj 1 Z = 0}
/-- The second idempotent plane $\mathbb{BC}_{e_2} = \{z_2 e_2 : z_2 \in \mathbb{C}\}$. -/
def bicomplexIdemPlane2 : Set Bicomplex := {Z | bicomplexProj 0 Z = 0}
/-- Euclidean open disk $D_{e_1}(0, r)$ of radius $r$ in $\mathbb{BC}_{e_1}$. -/
def bicomplexIdemDisk1 (r : ℝ) : Set Bicomplex := {Z ∈ bicomplexIdemPlane1 | ‖Z‖ < r}
/-- Euclidean open disk $D_{e_2}(0, r)$ of radius $r$ in $\mathbb{BC}_{e_2}$. -/
def bicomplexIdemDisk2 (r : ℝ) : Set Bicomplex := {Z ∈ bicomplexIdemPlane2 | ‖Z‖ < r}
theorem bicomplexIdemPlane1_def : bicomplexIdemPlane1 = {Z : Bicomplex | bicomplexProj 1 Z = 0} :=
  by rfl
theorem bicomplexIdemPlane2_def : bicomplexIdemPlane2 = {Z : Bicomplex | bicomplexProj 0 Z = 0} :=
  by rfl
theorem bicomplexIdemDisk1_def (r : ℝ) :
    bicomplexIdemDisk1 r = {Z ∈ bicomplexIdemPlane1 | ‖Z‖ < r} := by rfl
theorem bicomplexIdemDisk2_def (r : ℝ) :
    bicomplexIdemDisk2 r = {Z ∈ bicomplexIdemPlane2 | ‖Z‖ < r} := by rfl
@[simp] theorem mem_bicomplexIdemPlane1_iff (Z : Bicomplex) :
    Z ∈ bicomplexIdemPlane1 ↔ bicomplexProj 1 Z = 0 := by rfl
@[simp] theorem mem_bicomplexIdemPlane2_iff (Z : Bicomplex) :
    Z ∈ bicomplexIdemPlane2 ↔ bicomplexProj 0 Z = 0 := by rfl
@[simp] theorem mem_bicomplexIdemDisk1_iff (r : ℝ) (Z : Bicomplex) :
    Z ∈ bicomplexIdemDisk1 r ↔ bicomplexProj 1 Z = 0 ∧ ‖Z‖ < r := by rfl
@[simp] theorem mem_bicomplexIdemDisk2_iff (r : ℝ) (Z : Bicomplex) :
    Z ∈ bicomplexIdemDisk2 r ↔ bicomplexProj 0 Z = 0 ∧ ‖Z‖ < r := by rfl
/-- Identification of $\{z_1 e_1 : |z_1| < R_1\}$ with $D_{e_1}(0, R_1 / \sqrt{2})$. -/
theorem bicomplexIdemDisk1_eq (R₁ : ℝ) :
    {Z : Bicomplex | ‖bicomplexProj 0 Z‖ < R₁ ∧ bicomplexProj 1 Z = 0} =
      bicomplexIdemDisk1 (R₁ / Real.sqrt 2) := by
  ext Z; simp only [mem_bicomplexIdemDisk1_iff, Set.mem_ofPred]
  rw [and_comm (a := ‖bicomplexProj 0 Z‖ < R₁)]; refine and_congr_right fun h1 ↦ ?_
  rw [bicomplex_norm_eq, h1, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr zero_lt_two)]
/-- Identification of $\{z_2 e_2 : |z_2| < R_2\}$ with $D_{e_2}(0, R_2 / \sqrt{2})$. -/
theorem bicomplexIdemDisk2_eq (R₂ : ℝ) :
    {Z : Bicomplex | bicomplexProj 0 Z = 0 ∧ ‖bicomplexProj 1 Z‖ < R₂} =
      bicomplexIdemDisk2 (R₂ / Real.sqrt 2) := by
  ext Z; simp only [mem_bicomplexIdemDisk2_iff, Set.mem_ofPred]
  refine and_congr_right fun h0 ↦ ?_
  rw [bicomplex_norm_eq, h0, norm_zero, sq, mul_zero, zero_add, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr zero_lt_two)]
/-- Product disk decomposition of $B_h(0, R)$ via $D_{e_p}(0, R_p / \sqrt{2})$. -/
theorem hyperbolicBall_zero_eq_prod_idemDisks (R : Hyperbolic) (Z : Bicomplex) :
    (Z ∈ hyperbolicBall 0 R ↔
      (bicomplexProj 0 Z) • bicomplexE1 ∈ bicomplexIdemDisk1 (hyperbolicProj 0 R / Real.sqrt 2) ∧
        (bicomplexProj 1 Z) • bicomplexE2 ∈
          bicomplexIdemDisk2 (hyperbolicProj 1 R / Real.sqrt 2)) ∧
      ‖Z‖ ^ 2 = ‖(bicomplexProj 0 Z) • bicomplexE1‖ ^ 2 +
        ‖(bicomplexProj 1 Z) • bicomplexE2‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [mem_hyperbolicBall_iff, sub_zero, ← bicomplexIdemDisk1_eq, ← bicomplexIdemDisk2_eq]
    simp [bicomplexProj, bicomplexE1, bicomplexE2, Multicomplex.projℂ_canonIdem]
  · rw [(bicomplex_norm_sq_eq Z).1, norm_smul_bicomplexE1, norm_smul_bicomplexE2, div_pow,
      div_pow, Real.sq_sqrt zero_le_two]; ring

end Papers.arxiv_2602_23764
